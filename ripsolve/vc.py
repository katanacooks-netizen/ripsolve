"""Proof goals as straight-line verification conditions, and the concrete (exact arithmetic) evaluator."""
from .lang import U64, MAXV, Flat, LangError, history_init, names, show, subst, typeof

T = ('t', True)


def conj(xs):
    out = None
    for x in xs:
        out = x if out is None else ('and', out, x)
    return out or T


def split_and(e):
    return split_and(e[1]) + split_and(e[2]) if e[0] == 'and' else [e]


# ---------------------------------------------------------------- concrete evaluation
def py(e):
    t = e[0]
    if t in ('n', 't'): return repr(e[1])
    if t == 'v': return f"E[{e[1]!r}]"
    if t == 'not': return f"(not {py(e[1])})"
    if t == 'ite': return f"({py(e[2])} if {py(e[1])} else {py(e[3])})"
    if t == '=>': return f"(not {py(e[1])} or {py(e[2])})"
    if t == 'mdf': return f"mdf({', '.join(map(py, e[1:]))})"
    if t == 'ext': return f"({py(e[1])} >> {e[2]} & {2**e[3] - 1})"
    if t == 'bnot': return f"({py(e[1])} ^ {U64})"
    if t in PYFN: return f"{t}({', '.join(map(py, e[1:]))})"
    if BV[0] and t in ('+', '-', '*'): return f"(({py(e[1])} {t} {py(e[2])}) & {U64})"
    t = {'band': '&', 'bor': '|', 'shr': '>>'}.get(t, t)
    if t == 'mdc': return f"mdc({', '.join(map(py, e[1:]))})"
    return f"({py(e[1])} {t} {py(e[2])})"


BV = [False]       # set once per process: wrapping 64-bit arithmetic (rules copied from DSL handlers) or exact integers
_ok = lambda q: 0 <= q <= U64
PYFN = {'shl': lambda a, b: (a << b % 64) & U64, 'udiv': lambda a, b: a // b if b else 0,
        'addok': lambda a, b: a + b <= U64, 'mulok': lambda a, b: a * b <= U64,
        'mdok': lambda a, b, d: d != 0 and _ok(a * b // d), 'mcok': lambda a, b, d: d != 0 and _ok(-(-a * b // d))}
ENV = {**PYFN, 'mdf': lambda a, b, d: a * b // d if d else 0, 'mdc': lambda a, b, d: -(-a * b // d) if d else 0}


def compile_fn(lines):
    src = "def f(E):\n" + ''.join(f"  {l}\n" for l in lines)
    ns = dict(ENV)
    exec(src, ns)
    return ns['f']


def predicate(e):
    return compile_fn([f"return {py(e)}"])


class VC:
    """base: name->type of the free variables; items: ('let',name,e) | ('asm',label,e); goal: e."""

    def __init__(self, name, base, items, goal, types, view=None, op=None, end=True):
        self.name, self.base, self.items, self.goal = name, base, items, goal
        self.types, self.view, self.op, self.end = types, view or {}, op, end
        self._run = None

    def key(self):
        return repr((sorted(self.base.items()), self.items, self.goal))

    def bounds(self):
        for v, t in self.base.items():
            if t in ('bool', 'ghost'):
                continue
            yield v, ('<=', ('n', 0), ('v', v))
            if MAXV.get(t):
                yield v, ('<=', ('v', v), ('n', MAXV[t]))

    def violates(self, base):
        """True iff `base` satisfies every assumption and the goal is false. Fills in the lets."""
        if self._run is None:
            ls = [f"if not {py(b)}: return False" for _, b in self.bounds()]
            for it in self.items:
                ls.append(f"E[{it[1]!r}] = {py(it[2])}" if it[0] == 'let' else f"if not {py(it[2])}: return False")
            self._run = compile_fn(ls + [f"return not {py(self.goal)}"])
        return self._run(base)


# ---------------------------------------------------------------- goals of a program
class Goals:
    def __init__(self, prog):
        self.p = prog
        BV[0] = prog.bv
        self.flats = {op: Flat(prog, op) for op in prog.ops}
        self.sumlist = prog.sums()
        assigned = {it[1].split('#')[0] for f in self.flats.values() for it in f.items if it[0] == 'let'}
        for s in self.sumlist:
            for n in names(s):
                if not prog.is_many(n) and n in assigned:
                    raise LangError(f"sum body reads {n}, which an op changes: the delta rule would be unsound")
        self.check_types()

    def check_types(self):
        for (op, n), e in self.p.promises.items():
            if op != 'always':
                self.scope(op, e)
        for op, n, e in self.p.asserts:
            self.scope(op, e)

    # -- naming
    def other(self, f):
        return 'other.' + f.split('.', 1)[1]

    def pre_map(self, other=False):
        m = {f: ('v', self.other(f) if other and self.p.is_many(f) else f) for f in self.p.fields}
        for k, s in enumerate(self.sumlist):
            m[s] = ('v', f'sum{k}')
        return m

    def post_map(self, op, other=False):
        fl = self.flats[op]
        m = {f: ('v', self.other(f)) if other and self.p.is_many(f) else fl.cur[f] for f in self.p.fields}
        for k, s in enumerate(self.sumlist):
            m[s] = ('v', f"sum{k}'")
        return m

    def scope(self, op, e):
        """Statement about op -> IR over SSA names; type-checked."""
        fl = self.flats[op]
        args = {a: ('v', a) for a in fl.args}
        cur = {**{n: v for n, v in fl.cur.items()}, **self.post_map(op), **args}
        r = subst(e, cur, {**self.pre_map(), **args})
        ty = dict(fl.types, **{f'sum{k}{q}': 'ghost' for k in range(len(self.sumlist)) for q in ("", "'")})
        if typeof(r, ty) != 'bool':
            raise LangError("a statement must be true or false")
        return r

    def contrib(self, k, m):
        return subst(self.sumlist[k][1], m)

    def base(self, op=None):
        b = dict(self.p.fields)
        b.update({self.other(f): t for f, t in self.p.fields.items() if self.p.is_many(f)})
        b.update({f'rest{k}': 'nat' for k in range(len(self.sumlist))})
        if op:
            b.update(self.flats[op].args)
        return b

    def sum_lets(self, m, q=''):
        o = self.pre_map(other=True)
        return [('let', f'sum{k}{q}', ('+', ('+', self.contrib(k, m), self.contrib(k, o)), ('v', f'rest{k}')))
                for k in range(len(self.sumlist))]

    def inv_asms(self, invs):
        out = []
        for n, e in invs.items():
            out.append(('asm', f'invariant {n}', subst(e, self.pre_map())))
            if any(self.p.is_many(f) for f in self.direct(e)):
                out.append(('asm', f'invariant {n} (another account)', subst(e, self.pre_map(other=True))))
        return out

    def direct(self, e):
        """Fields read outside of sums."""
        if e[0] == 'sum': return set()
        if e[0] == 'v': return {e[1]}
        return set().union(*[self.direct(x) for x in e[1:] if isinstance(x, tuple)] or [set()])

    def prefix(self, op, invs):
        return self.sum_lets(self.pre_map()) + self.inv_asms(invs)

    def body(self, op, upto=None):
        out = []
        for i, it in enumerate(self.flats[op].items[:upto]):
            if it[0] == 'let': out.append(it)
            elif it[0] == 'req': out.append(('asm', f'line {it[2]}: require', it[1]))
            else: out.append(('asm', f'line {it[2]}: no wrap {it[3]}', it[1]))
        return out

    def inv_post(self, op, e):
        g = subst(e, self.post_map(op))
        if any(self.p.is_many(f) for f in self.direct(e)):
            g = ('and', g, subst(e, self.post_map(op, other=True)))
        return g

    def assert_pos(self, op, ir):
        """Index in the op just after everything the statement mentions has been computed."""
        need = names(ir)
        if any(n.endswith("'") for n in need):
            return None
        pos = 0
        for i, it in enumerate(self.flats[op].items):
            if it[0] == 'let' and it[1] in need:
                pos = i + 1
        return pos

    def mk(self, name, op, invs, goal, asserts=(), upto=None):
        items = self.prefix(op, invs) + self.body(op, upto)
        if upto is None:
            items += self.sum_lets(self.post_map(op), "'")
        items += [('asm', f'assert {n}', e) for n, e in asserts]
        fl = self.flats[op]
        return VC(name, self.base(op), items, goal, fl.types, fl.cur, op, upto is None)

    def static(self, name, invs, goal):
        return VC(name, self.base(), self.prefix(None, invs), goal, self.p.fields)

    def init_vc(self, name, e):
        """Every account satisfies the init predicates, so every sum is zero (a separate goal per sum)."""
        pre, oth = self.pre_map(), self.pre_map(other=True)
        items = [('asm', 'init', subst(i, m)) for i in self.p.init for m in (pre, oth)]
        items += [('asm', f'ghost {g} starts at {v}', ('==', ('v', g), ('n', v))) for g, v in self.p.ghosts.items()]
        items += [('asm', f'history {h}', ('==', ('v', h), history_init(x, pre))) for h, x in self.p.history.items()]
        items += [('let', f'sum{k}', ('n', 0)) for k in range(len(self.sumlist))]
        return VC(name, self.base(), items, subst(e, pre), self.p.fields)

    def goals(self, invs=None, asserts=None, only=None):
        """name -> VC for every goal. early: names of asserts already proved from the facts before their position."""
        p = self.p
        invs = p.invariants if invs is None else invs
        asserts = p.asserts if asserts is None else asserts
        out = {}
        want = lambda n: only is None or n == only
        for k, s in enumerate(self.sumlist):
            if want(f'init.sum{k}'):
                z = subst(s[1], self.pre_map())
                out[f'init.sum{k}'] = self.init_vc(f'init.sum{k}', T)
                out[f'init.sum{k}'].goal = ('==', z, ('n', 0))
        for n, e in invs.items():
            if want(f'init.inv.{n}'):
                out[f'init.inv.{n}'] = self.init_vc(f'init.inv.{n}', e)
        for (op, n), e in p.promises.items():
            if op == 'always' and want(f'always.promise.{n}'):
                out[f'always.promise.{n}'] = self.static(f'always.promise.{n}', invs, subst(e, self.pre_map()))
        for op, fl in self.flats.items():
            mine = [(n, self.scope(op, e)) for o, n, e in asserts if o == op]
            seen = {}
            for i, it in enumerate(fl.items):
                if it[0] == 'ob':
                    nm = f'{op}.nowrap.L{it[2]}'
                    seen[nm] = seen.get(nm, 0) + 1
                    nm += '' if seen[nm] == 1 else f'.{seen[nm]}'
                    if want(nm):
                        early = [(n, e) for n, e in mine if (q := self.assert_pos(op, e)) is not None and q <= i]
                        out[nm] = self.mk(nm, op, invs, it[1], early, i)
            for k, (n, e) in enumerate(mine):
                if want(f'{op}.assert.{n}'):
                    out[f'{op}.assert.{n}'] = self.mk(f'{op}.assert.{n}', op, invs, e, mine[:k])
                pos = self.assert_pos(op, e)
                obs_after = [i for i, it in enumerate(fl.items) if it[0] == 'ob' and pos is not None and i >= pos]
                if obs_after and want(f'{op}.assert.{n}.early'):
                    ear = [(m, f) for m, f in mine[:k] if (q := self.assert_pos(op, f)) is not None and q <= pos]
                    out[f'{op}.assert.{n}.early'] = self.mk(f'{op}.assert.{n}.early', op, invs, e, ear, pos)
            for n, e in invs.items():
                if want(f'{op}.inv.{n}'):
                    out[f'{op}.inv.{n}'] = self.mk(f'{op}.inv.{n}', op, invs, self.inv_post(op, e), mine)
            for (o, n), e in p.promises.items():
                if o == op and want(f'{op}.promise.{n}'):
                    out[f'{op}.promise.{n}'] = self.mk(f'{op}.promise.{n}', op, invs, self.scope(op, e), mine)
        return out
