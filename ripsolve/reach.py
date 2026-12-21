"""Forward search from the initial state. Everything returned is a concrete, replayed sequence of transactions."""
import random, time
import z3
from .lang import subst, history_init
from .vc import compile_fn, py, predicate, conj
from .solver import Z, value

ACTORS = ('r', 'o')


class Reach:
    def __init__(self, goals):
        self.g, self.p, self.bv = goals, goals.p, goals.p.bv
        self.fields = [f for f in goals.base() if not f.startswith('rest')]
        self.actors = ACTORS if self.p.many else ('r',)
        self.nsum = len(goals.sumlist)
        self.run = {op: self.compile(op) for op in self.p.ops}
        init = conj([it[2] if it[0] == 'asm' else ('t', True) for it in goals.init_vc('i', ('t', True)).items])
        self.init_ir = init
        self.init_ok = predicate(init)
        self.enc = {}
        self.base = {f: t for f, t in goals.base().items() if not f.startswith('rest')}

    def swap(self, f):
        return f.replace(self.p.many + '.', 'other.', 1) if f.startswith(self.p.many + '.') else \
            f.replace('other.', self.p.many + '.', 1) if f.startswith('other.') else f

    def compile(self, op):
        """E (pre state + args) -> index of the failing check, or -1; fills in every computed value."""
        ls = []
        for i, it in enumerate(self.g.prefix(op, {}) + self.g.body(op) + self.g.sum_lets(self.g.post_map(op), "'")):
            ls.append(f"E[{it[1]!r}] = {py(it[2])}" if it[0] == 'let' else f"if not {py(it[2])}: return {i}")
        return compile_fn(ls + ["return -1"])

    def step(self, S, op, actor, args):
        """Concrete step. -> (E, next state) or None if the transaction fails."""
        E = {**(S if actor == 'r' else {self.swap(f): v for f, v in S.items()}), **args}
        E.update({f'rest{k}': 0 for k in range(self.nsum)})
        if self.run[op](E) != -1:
            return None
        cur = self.g.flats[op].cur
        N = dict(S if actor == 'r' else {self.swap(f): v for f, v in S.items()})
        for f in self.p.fields:
            e = cur[f]
            N[f] = E[e[1]] if e[0] == 'v' else e[1]
        return E, (N if actor == 'r' else {self.swap(f): v for f, v in N.items()})

    # -- symbolic unrolling
    def z(self, i, op, actor):
        args = self.g.flats[op].args if op else {}
        def ren(n):
            if n.startswith('rest'): return n
            if n in self.base: return f"s{i}:{n if actor == 'r' else self.swap(n)}"
            return f"{i}:{n}"
        z = Z({**(self.g.flats[op].types if op else {}), **self.base, **args}, self.bv, ren)
        return z

    def search(self, op_goal=None, state_goal=None, depth=5, secs=6.0, exact=True):
        """Shortest sequence whose final state breaks state_goal (IR over pre names), or whose last op breaks
        op_goal = (op, IR over SSA names). -> list of steps, or None."""
        self.base = {f: t for f, t in self.g.base().items() if not f.startswith('rest')}
        end = time.time() + (secs * 2 if self.bv else secs)
        s = z3.Solver()
        s.set('timeout', 3000)
        z0 = self.z(0, None, 'r')
        z0b = self.bounds(z0, self.base)
        s.add(z0.t(self.init_ir), *z0b, *[z3.Int(f'rest{k}') == 0 for k in range(self.nsum)])
        self.searched = 0
        env = [(self.p.env, 'r')] if self.p.env else []
        real = [(op, a) for op in self.p.ops if op != self.p.env for a in self.actors]
        frontier = [[]]                               # sequences of real ops; env may act before each and at the end
        for d in range(0, depth + 1):
            nxt = []
            for core in frontier:
                if time.time() > end:
                    return None
                seq = [x for o in core for x in (*env, o)] + (env if state_goal is not None else [])
                if op_goal and (not core or core[-1][0] != op_goal[0]):
                    nxt += [core + [o] for o in real]
                    continue
                s.push()
                zs = [self.assert_step(s, i, op, a, exact) for i, (op, a) in enumerate(seq)]
                self.searched += 1
                n = len(seq)
                hit = self.sat_and_replay(s, seq, zs, [(n, None, state_goal) if op_goal is None else (n - 1, seq[-1], op_goal[1])])
                s.pop()
                if hit:
                    return [h for k, h in enumerate(hit) if k == 0 or h[0] != self.p.env or h[3] != hit[k - 1][3]]
                nxt += [core + [o] for o in real]
            frontier = nxt
        return None

    def bounds(self, z, vars_):
        from .vc import VC
        return [z.t(b) for _, b in VC('', vars_, [], ('t', True), {}).bounds()]

    def assert_step(self, s, i, op, actor, exact):
        """Add the facts of step i. Encodings are cached: only the first use of (i, op, actor) pays for translation."""
        key = (i, op, actor, exact)
        if key not in self.enc:
            z, g, out = self.z(i, op, actor), self.g, []
            out += self.bounds(z, g.flats[op].args)
            for it in g.prefix(op, {}) + g.body(op) + g.sum_lets(g.post_map(op), "'"):
                out.append(z.t(('==', ('v', it[1]), it[2]) if it[0] == 'let' else it[2]))
            zn = self.z(i + 1, None, actor)
            for f in self.fields:
                out.append(zn.var(f) == (z.t(g.flats[op].cur[f]) if f in self.p.fields else z.var(f)))
            out += z.facts()
            if exact: out += z.exact()
            self.enc[key] = z, out
        z, out = self.enc[key]
        s.add(*out)
        return z

    def sat_and_replay(self, s, seq, zs, goal):
        i, last, ir = goal[0]
        z = zs[-1] if last else self.z(i, None, 'r')
        s.push()
        if not last:
            pre = self.g.pre_map()
            for it in self.g.sum_lets(pre):
                s.add(z.var(it[1]) == z.t(it[2]))
        s.add(z3.Not(z.t(ir)))
        ok = None
        if s.check() == z3.sat:
            m = s.model()
            z0 = self.z(0, None, 'r')
            S = {f: value(m, z0.var(f)) for f in self.fields}
            steps = [(op, a, {x: value(m, zs[k].var(x)) for x in self.g.flats[op].args}) for k, (op, a) in enumerate(seq)]
            ok = self.replay(S, steps, last, ir)
        s.pop()
        return ok

    def replay(self, S, steps, last, ir):
        E0 = dict(S)
        if not self.init_ok(dict(E0)):
            return None
        out, E = [('initial state', None, {}, S)], None
        for op, a, args in steps:
            r = self.step(S, op, a, args)
            if r is None:
                return None
            E, S = r
            out.append((op, a, args, S))
        if last:
            return None if predicate(ir)(E) else out
        F = {**S, **{f'rest{k}': 0 for k in range(self.nsum)}}
        for it in self.g.sum_lets(self.g.pre_map()):
            F[it[1]] = predicate(it[2])(F)
        return None if predicate(ir)(F) else out

    # -- reachable samples for cheap filtering
    def samples(self, n=300, secs=3.0, seed=1):
        """Random walks; when random arguments keep failing, the solver is asked for arguments that work."""
        self.base = {f: t for f, t in self.g.base().items() if not f.startswith('rest')}
        rnd, end, out = random.Random(seed), time.time() + secs, []
        solvers, inits, z0 = {}, {}, self.z(0, None, 'r')
        while len(out) < n and time.time() < end:
            op = rnd.choice([o for o in self.p.ops if o != self.p.env])     # an initial state from which op works after env
            if op not in inits:
                si = inits[op] = z3.Solver()
                si.set('timeout', 500)
                si.add(z0.t(self.init_ir), *self.bounds(z0, self.base))
                si.push()
                self.assert_step(si, 0, self.p.env, 'r', True)
                self.assert_step(si, 1, op, 'r', True)
                if si.check() != z3.sat: si.pop()
            si, lvl = inits[op], inits[op].num_scopes()
            si.push()
            for f in rnd.sample(self.fields, min(12, len(self.fields))):     # diverse initial states
                t = self.base[f]
                if t == 'bool' or rnd.random() < .3: continue
                v = rnd.choice([0, 1, 2, 3]) if t == 'key' else rnd.choice([0, 0, 1, 2, 5, 10, 1500, 10**6, rnd.randrange(10**4)])
                si.push()
                si.add(z0.var(f) == z0.num(v))
                if si.check() != z3.sat: si.pop()
            if si.check() != z3.sat:
                si.pop(si.num_scopes() - lvl)
                continue
            m = si.model()
            S = {f: value(m, z0.var(f)) for f in self.fields}
            si.pop(si.num_scopes() - lvl)
            trace = [('initial state', None, {}, S)]
            out.append((S, trace))
            for _ in range(12):
                op, a = rnd.choice(list(self.p.ops)), rnd.choice(self.actors)
                args = self.find_args(solvers, S, op, a, rnd)
                r = args and self.step(S, op, a, args)
                if not r: continue
                S = r[1]
                trace = trace + [(op, a, args, S)]
                out.append((S, trace))
        return out

    def find_args(self, solvers, S, op, actor, rnd):
        A = self.g.flats[op].args
        if (op, actor) not in solvers:
            s = z3.Solver()
            s.set('timeout', 300)
            z = self.assert_step(s, 0, op, actor, True)
            s.add(*[z3.Int(f'rest{k}') == 0 for k in range(self.nsum)])
            solvers[(op, actor)] = (s, z, self.z(0, None, 'r'))
        s, z, z0 = solvers[(op, actor)]
        s.push()
        for f, v in S.items():
            s.add(z0.var(f) == (z3.BoolVal(v) if self.base[f] == 'bool' else z0.num(v)))
        res = None
        if s.check() == z3.sat:
            m = s.model()
            nums = [v for f, v in S.items() if self.base[f] not in ('bool', 'key')]
            for x, t in A.items():
                if t == 'bool': cand = True
                else:
                    keep = [S[f] for f in S if f.split('.')[1] == x]
                    cand = rnd.choice(keep) if keep and rnd.random() < .9 else rnd.choice([rnd.choice(nums), rnd.choice(nums) + 1, rnd.randrange(3000), 9, 17])
                s.push()
                s.add(z.var(x) == (z3.BoolVal(cand) if t == 'bool' else z.num(cand)))
                if s.check() == z3.sat: m = s.model()
                else: s.pop()
            res = {x: value(m, z.var(x)) for x in A}
        while s.num_scopes(): s.pop()
        return res
