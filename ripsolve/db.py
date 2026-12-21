"""The question database: promises, invariants and per-op preservation questions, with status and cached answers."""
import hashlib, json, os, re, time
import z3
from .lang import LangError, Program, show, subst, names
from .vc import Goals, T, predicate
from .solver import Z, ask, shrink, solver, types_of, value, RLIMIT
from .reach import Reach
from .templates import templates

ENGINE = '3'
PROVED, FALSE, UNDECIDED = 'PROVED', 'FALSE', 'UNDECIDED'


class DB:
    def __init__(self, name, root, search_secs=6.0, fresh=False):
        self.name, self.root = name, root
        self.dir = os.path.join(root, '.state')
        os.makedirs(self.dir, exist_ok=True)
        self.store = os.path.join(self.dir, name + '.json')
        self.d = {'accepted': {}, 'cache': {}, 'feeds': []}
        if os.path.exists(self.store) and not fresh:
            self.d = json.load(open(self.store))
        self.search_secs = search_secs
        self.load()

    def load(self):
        rd = lambda e: open(os.path.join(self.root, 'programs', f'{self.name}.{e}')).read()
        src = (rd('lp'), rd('spec'))
        if src == getattr(self, 'src', None):
            return
        self.src = src
        self.p = Program(*src)
        self.g = Goals(self.p)
        self.r = Reach(self.g)
        self.rules = hashlib.sha256(repr([f.items for f in self.g.flats.values()] + [self.r.init_ir]).encode()).hexdigest()
        self.pool = None                                  # reachable samples, made on first feed

    def save(self):
        json.dump(self.d, open(self.store + '.tmp', 'w'))
        os.replace(self.store + '.tmp', self.store)

    def invs(self):
        return {n: self.p.spec_expr(s) for n, s in self.d['accepted'].items()}

    def cached(self, kind, key, f):
        h = hashlib.sha256(f'{ENGINE}|{RLIMIT}|{kind}|{key}'.encode()).hexdigest()
        if h not in self.d['cache']:
            t = time.time()
            r = f()
            self.d['cache'][h] = [r, round(time.time() - t, 4)]
            self.miss += 1
        else:
            self.hit += 1
        return self.d['cache'][h][0]

    # ------------------------------------------------------------ nodes
    def nodes(self):
        """name -> dict(status, needs, vc, ...). An `always` promise is proved if the accepted invariants imply it;
        otherwise its open children are the per-op questions "is it preserved by op?"."""
        self.hit = self.miss = 0
        invs, out = self.invs(), {}
        for n, vc in self.g.goals(invs=invs, asserts=[]).items():
            if '.inv.' in n:
                continue                                  # accepted invariants were proved together when fed
            st, info = self.cached('ask', vc.key(), lambda: ask(vc, self.p.bv))
            node = dict(status=PROVED if st == 'proved' else UNDECIDED, vc=vc, kids=[], state=None, core=[], trace=None)
            if st == 'proved':
                node['core'] = info
            else:
                node['state'] = info
                node['why'] = 'a state is not ruled out' if info else 'solver could not decide' if st == 'unknown' \
                    else 'solver cannot rule it out from the mulDiv facts, and found no exact state either'
                ir, op = vc.goal, vc.op
                kind = f'reach{self.search_secs}'
                goal = ('op', op, ir) if op else ('state', ir)
                tr = self.cached(kind, self.rules + repr(goal), lambda: self.r.search(
                    op_goal=(op, ir) if op else None, state_goal=None if op else ir, secs=self.search_secs))
                if tr:
                    node.update(status=FALSE, trace=tr)
                elif n.startswith('always.'):
                    node['kids'] = [f'{n}@{o}' for o in ('init', *self.p.ops)]
            out[n] = node
            for k in node['kids']:
                o, e = k.split('@')[1], self.p.promises[('always', n.split('.')[2])]
                plus = {**invs, n.split('.')[2]: e}
                kv = self.g.init_vc(k, e) if o == 'init' else self.g.mk(k, o, plus, self.g.inv_post(o, e))
                st, info = self.cached('ask', kv.key(), lambda: ask(kv, self.p.bv))
                out[k] = dict(status=PROVED if st == 'proved' else UNDECIDED, vc=kv, kids=[], trace=None,
                              state=None if st == 'proved' else info, core=info if st == 'proved' else [],
                              why='' if st == 'proved' else 'a state is not ruled out' if info else 'solver could not decide')
        self.save()
        return out

    @staticmethod
    def size(vc):
        """Facts in the cone of the goal: how much one has to look at."""
        return len(cone(vc)[0])

    # ------------------------------------------------------------ feed
    def feed(self, texts, source='user', minimal=True):
        """Houdini: keep the largest subset of the batch (plus accepted invariants) that is inductive together."""
        t0 = time.time()
        self.miss = self.hit = 0
        verdict, cand = {}, {}
        proms = {n: e for (o, n), e in self.p.promises.items() if o == 'always'}
        for i, s in enumerate(texts):
            m = re.match(r'\s*(?:invariant\s+)?([A-Za-z_]\w*)\s*:\s*(.+)', s)
            n, src = (m[1], m[2]) if m else (f'c{i + 1}', s)
            while n in cand or n in proms or n in self.d['accepted']:
                n += '_'
            try:
                e = self.p.spec_expr(src)
                if 'old' in repr(e): raise LangError('old() is not allowed: an invariant speaks about one state')
                from .lang import typeof
                if typeof(e, {**self.p.fields}) != 'bool': raise LangError('not a true/false statement')
                cand[n] = (src, e)
            except (LangError, SyntaxError, TypeError, AttributeError) as x:
                verdict[n] = dict(text=src, verdict='REJECTED', why=str(x))
        acc = self.invs()
        full = {**{n: e for n, e in proms.items()}, **{n: e for n, (_, e) in cand.items()}}
        # new sums may appear in candidates: rebuild the goal tables with them
        self.p.invariants = {**acc, **full}
        self.g = Goals(self.p)
        self.r = Reach(self.g)
        t1 = time.time()
        # 1. initial state
        for n in list(full):
            vc = self.g.init_vc(n, full[n])
            st, info = ask(vc, self.p.bv)
            if st != 'proved':
                verdict[n] = dict(verdict=FALSE if info else UNDECIDED, why='false in an initial state' if info else
                                  'solver could not decide it for the initial state', trace=[['initial state', None, {}, info]] if info else None)
                del full[n]
        t2 = time.time()
        # 2. reachable samples
        if self.pool is None:
            self.pool = self.r.samples()
        z = self.g.sum_lets(self.g.pre_map())
        fns = {n: predicate(subst(e, self.g.pre_map())) for n, e in full.items()}
        states = []
        lets = [(it[1], predicate(it[2])) for it in z]
        for S, tr in self.pool:
            for flip in ((False, True) if self.p.many else (False,)):
                F = {**({self.r.swap(f): v for f, v in S.items()} if flip else S), **{f'rest{k}': 0 for k in range(self.r.nsum)}}
                for nm, f in lets: F[nm] = f(F)
                states.append((F, tr))
        for n, f in fns.items():
            for F, tr in states:
                if not f(F):
                    verdict[n] = dict(verdict=FALSE, why=f'false after {len(tr) - 1} transaction(s)', trace=tr)
                    del full[n]
                    break
        t3 = time.time()
        # 3. preservation, all survivors together
        self.houdini(acc, full, verdict)
        for n in full:
            verdict[n] = dict(verdict='INVARIANT', why='true at the start and preserved by every op, together with the others kept')
        for n, (src, _) in cand.items():
            verdict[n]['text'] = src
        for n in proms:
            if n in verdict: verdict[n]['text'] = f'(promise) {n}'
        t4 = time.time()
        # 4. what does it buy? keep only what some promise needs, unless told otherwise
        src = {n: (cand[n][0] if n in cand else self.promise_text(n)) for n in full}
        before = dict(self.d['accepted'])
        self.d['accepted'] = {**before, **src}
        needed = self.needed(acc, full)
        if minimal:
            self.d['accepted'] = {**before, **{n: s for n, s in src.items() if n in needed}}
        self.p.invariants = self.invs()
        self.g = Goals(self.p)
        self.r = Reach(self.g)
        nodes = self.nodes()
        rec = dict(source=source, n=len(texts), candidates=texts if len(texts) <= 60 else f'{len(texts)} templates',
                   seconds=dict(total=round(time.time() - t0, 3), init=round(t2 - t1, 3), samples=round(t3 - t2, 3),
                                houdini=round(t4 - t3, 3), nodes=round(time.time() - t4, 3)),
                   kept=sorted(full), needed=sorted(needed), counts=count(verdict),
                   verdicts={n: v['verdict'] for n, v in verdict.items()} if len(texts) <= 60 else None,
                   open=[n for n, x in nodes.items() if x['status'] == UNDECIDED and '@' not in n],
                   false=[n for n, x in nodes.items() if x['status'] == FALSE], at=time.strftime('%F %T'))
        self.d['feeds'].append(rec)
        self.d['last'] = {n: {k: v for k, v in x.items()} for n, x in list(verdict.items())}
        self.save()
        return verdict, rec, nodes

    def promise_text(self, n):
        m = re.search(rf'^promise always {n}:(.*)$', self.src[1], re.M)
        return re.sub(r'\s+#.*', '', m[1]).strip()

    def houdini(self, acc, full, verdict):
        """One solver per op; a satisfying model removes every candidate it breaks."""
        alive, g, bv = dict(full), self.g, self.p.bv
        ctx = {}
        pre = g.pre_map()
        for op in self.p.ops:
            vc = g.mk(op, op, acc, T)
            z = Z(types_of(vc), bv)
            s = solver()
            s.add(*[z.t(b) for _, b in vc.bounds()])
            s.add(*[z.t(('==', ('v', it[1]), it[2]) if it[0] == 'let' else it[2]) for it in vc.items])
            post = {}
            for n, e in alive.items():
                lit = z3.Bool(f'?{n}')
                for a in g.inv_asms({n: e}): s.add(z3.Implies(lit, z.t(a[2])))
                post[n] = z.t(g.inv_post(op, e))
            s.add(*z.facts())
            ctx[op] = (s, z, post, vc)
        changed = True
        while changed and alive:
            changed = False
            for op, (s, z, post, vc) in ctx.items():
                while alive:
                    s.push()
                    s.add(z3.Or(*[z3.Not(post[n]) for n in alive]))
                    s.add(*[z3.Bool(f'?{n}') for n in alive])
                    r = s.check()
                    if r == z3.unsat:
                        s.pop()
                        break
                    changed = True
                    if r == z3.sat:
                        m = s.model()
                        dead = [n for n in alive if not z3.is_true(m.eval(post[n], model_completion=True))]
                        base = {v: value(m, z.t(('v', v))) for v in vc.base}
                    s.pop()
                    if r != z3.sat:                      # too hard as a block: ask one by one
                        dead, base = [], None
                        for n in list(alive):
                            s.push()
                            s.add(z3.Not(post[n]), *[z3.Bool(f'?{k}') for k in alive])
                            if s.check() != z3.unsat: dead.append(n)
                            s.pop()
                        if not dead: break
                    for n in dead:
                        verdict[n] = dict(verdict=UNDECIDED, op=op, state=base, why=f'not shown to be preserved by {op}'
                                          + (' from the state shown (that state may be unreachable)' if base else ' (solver could not decide)'))
                    for n in dead: del alive[n]
        for n in list(full):
            if n not in alive: del full[n]

    def needed(self, acc, full):
        """Invariants reached from the promises through unsat cores."""
        invs = {**acc, **full}
        want, todo = set(), []
        def uses(core): return {re.sub(r' \(another account\)$', '', l[1])[10:] for l in core if l[1].startswith('invariant ')}
        for n, vc in self.g.goals(invs=invs, asserts=[]).items():
            if '.inv.' in n: continue
            st, info = ask(vc, self.p.bv)
            if st == 'proved': todo += uses(info)
        while todo:
            n = todo.pop()
            if n in want: continue
            want.add(n)
            for op in self.p.ops:
                st, info = ask(self.g.mk(n, op, invs, self.g.inv_post(op, invs[n])), self.p.bv)
                if st == 'proved': todo += uses(info)
        return want


def count(verdict):
    c = {}
    for v in verdict.values(): c[v['verdict']] = c.get(v['verdict'], 0) + 1
    return c


def cone(vc):
    """Items whose variables feed the goal, following computed values backwards; then checks that touch them."""
    seen, items = set(names(vc.goal)), []
    for it in reversed(vc.items):
        if it[0] == 'let' and it[1] in seen:
            seen |= names(it[2])
            items.append(it)
    asm = [it for it in vc.items if it[0] == 'asm' and names(it[2]) & seen]
    return asm + items[::-1], seen
