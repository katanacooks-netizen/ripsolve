"""z3 back end. mulDiv is an uninterpreted function plus a FIXED set of lemma facts, instantiated per call.
Proofs are over that abstraction (sound). Models are only believed after exact replay (vc.VC.violates)."""
import itertools, time
import z3
from .lang import U64, MAXV

z3.set_param('smt.random_seed', 7)
B, I = z3.BoolSort(), z3.IntSort()


class Z:
    """IR -> z3 terms. ren renames variables (used to unroll steps)."""

    def __init__(self, types, bv, ren=lambda n: n):
        self.types, self.bv, self.ren, self.memo = types, bv, ren, {}
        self.S = z3.BitVecSort(64) if bv else I
        self.md = {}                                  # (kind, a, b, d) call sites -> value
        self.f = {k: z3.Function(k, self.S, self.S, self.S, self.S) for k in ('mdf', 'mdc')}
        self.g = {k: z3.Function(k, self.S, self.S, self.S, B) for k in ('mdok', 'mcok')}

    def num(self, n):
        return z3.BitVecVal(n, 64) if self.bv else z3.IntVal(n)

    def var(self, n):
        n2 = self.ren(n)
        return z3.Bool(n2) if self.types.get(n.split('#')[0].rstrip("'")) == 'bool' or self.types.get(n) == 'bool' \
            else z3.Const(n2, self.S)

    def le(self, a, b): return z3.ULE(a, b) if self.bv else a <= b
    def lt(self, a, b): return z3.ULT(a, b) if self.bv else a < b

    def t(self, e):
        r = self.memo.get(e)
        if r is None:
            r = self.memo[e] = self._t(e)
        return r

    def _t(self, e):
        k = e[0]
        if k == 'n': return self.num(e[1])
        if k == 't': return z3.BoolVal(e[1])
        if k == 'v': return self.var(e[1])
        if k == 'ext': return z3.ZeroExt(64 - e[3], z3.Extract(e[2] + e[3] - 1, e[2], self.t(e[1])))
        a = [self.t(x) for x in e[1:]]
        if k in ('mdf', 'mdc', 'mdok', 'mcok'):
            fk = {'mdok': 'mdf', 'mcok': 'mdc'}.get(k, k)
            self.md[(fk, *[x.get_id() for x in a])] = (fk, *a)
            return (self.f if k in self.f else self.g)[k](*a)
        if k == 'not': return z3.Not(a[0])
        if k == 'bnot': return ~a[0]
        if k == 'ite': return z3.If(*a)
        x, y = a
        if k == 'and': return z3.And(x, y)
        if k == 'or': return z3.Or(x, y)
        if k == '=>': return z3.Implies(x, y)
        if k == '==': return x == y
        if k == '<=': return self.le(x, y)
        if k == '<': return self.lt(x, y)
        if k == '+': return x + y
        if k == '-': return x - y
        if k == '*': return x * y
        if k == 'band': return x & y
        if k == 'bor': return x | y
        if k == 'shl': return x << (y & 63)
        if k == 'shr': return z3.LShR(x, y & 63)
        if k == 'udiv': return z3.If(y == 0, self.num(0), z3.UDiv(x, y))
        if k == 'addok': return z3.ULE(x, ~y)
        if k == 'mulok':
            for c, v in ((y, x), (x, y)):
                if z3.is_bv_value(z3.simplify(c)) and z3.simplify(c).as_long():
                    return z3.ULE(v, U64 // z3.simplify(c).as_long())
            return z3.Function('mulok', self.S, self.S, B)(x, y)
        raise ValueError(k)

    def facts(self):
        """The lemma facts. This list is the whole theory of mulDiv the tool knows."""
        out, sites = [], list(self.md.values())
        le, lt, n0 = self.le, self.lt, self.num(0)
        for k, a, b, d in sites:
            q, pos = self.f[k](a, b, d), lt(n0, d)
            ok = self.g['mdok' if k == 'mdf' else 'mcok'](a, b, d) if self.bv else z3.BoolVal(True)
            if self.bv:
                out += [z3.Implies(ok, d != 0), z3.Implies(z3.And(d != 0, z3.Or(le(a, d), le(b, d))), ok)]
            else:
                out += [q >= 0, z3.Implies(d == 0, q == 0)]
            out += [z3.Implies(z3.And(ok, z3.Or(a == n0, b == n0)), q == n0),
                    z3.Implies(z3.And(ok, pos, le(a, d)), le(q, b)), z3.Implies(z3.And(ok, pos, le(b, d)), le(q, a)),
                    z3.Implies(z3.And(ok, pos, a == d), q == b), z3.Implies(z3.And(ok, pos, b == d), q == a),
                    z3.Implies(z3.And(ok, pos, le(d, a)), le(b, q)), z3.Implies(z3.And(ok, pos, le(d, b)), le(a, q))]
        if not self.bv:
            for (k, a, b, d), (k2, a2, b2, d2) in itertools.permutations(sites, 2):
                q, q2 = self.f[k](a, b, d), self.f[k2](a2, b2, d2)
                if k == k2:
                    out.append(z3.Implies(z3.And(d == d2, 0 < d, a <= a2, b <= b2, 0 <= a, 0 <= b), q <= q2))
                elif k == 'mdf':
                    out.append(z3.Implies(z3.And(a == a2, b == b2, d == d2), z3.And(q <= q2, q2 <= q + 1)))
        return out

    def exact(self):
        """Extra constraints that pin mulDiv to its true value, used when hunting for a genuine state.
        Integers: the definition. Bit vectors: only look at calls where a fact already fixes the value."""
        if self.bv:
            return [z3.Or(a == 0, b == 0, a == d, b == d) for _, a, b, d in self.md.values()]
        out = []
        for k, a, b, d in self.md.values():
            q = self.f[k](a, b, d)
            out.append(z3.Implies(d > 0, z3.And(q * d <= a * b, a * b < q * d + d) if k == 'mdf'
                                  else z3.And(q * d >= a * b, a * b > q * d - d)))
        return out


RLIMIT = 4_000_000       # deterministic work bound, so a verdict does not depend on machine load
WALL_MS = 4000


def solver(ms=WALL_MS):
    s = z3.Solver()
    s.set('rlimit', RLIMIT)
    s.set('timeout', ms)
    return s


def value(m, t):
    v = m.eval(t, model_completion=True)
    return z3.is_true(v) if z3.is_bool(v) else v.as_long()


def types_of(vc):
    return {**vc.types, **vc.base}


def ask(vc, bv):
    """-> ('proved', labels used) | ('open', base state or None) | ('unknown', None).
    'open' carries a state that satisfies every assumption, breaks the goal, and survived exact replay."""
    z = Z(types_of(vc), bv)
    s = solver()
    track = {}
    for v, b in vc.bounds():
        s.add(z.t(b))
    for i, it in enumerate(vc.items):
        e = ('==', ('v', it[1]), it[2]) if it[0] == 'let' else it[2]
        p = z3.Bool(f'@{i}')
        track[str(p)] = (it[0], it[1])
        s.assert_and_track(z.t(e), p)
    s.add(z3.Not(z.t(vc.goal)))
    s.add(*z.facts())
    r = s.check()
    if r == z3.unsat:
        return 'proved', [track[str(c)] for c in s.unsat_core() if str(c) in track]
    def grab(sv, timeout=1500):
        sv.set('timeout', timeout)
        if sv.check() != z3.sat:
            return None
        m = sv.model()
        base = {n: value(m, z.t(('v', n))) for n in vc.base}
        return base if vc.violates(dict(base)) else None
    base = None
    if r == z3.sat:
        m = s.model()
        base = {n: value(m, z.t(('v', n))) for n in vc.base}
        base = base if vc.violates(dict(base)) else None
    if base is None:                                  # abstract model was not real: look for a small exact one
        rest0 = [z.t(('v', n)) == 0 for n, t in vc.base.items() if t == 'nat']
        for lim in (3000, None):
            s.push()
            s.add(*rest0)
            s.add(*z.exact())
            if lim: s.add(*[z.le(z.t(('v', n)), z.num(lim)) for n, t in vc.base.items() if t == 'u64'])
            base = grab(s)
            s.pop()
            if base: break
    if base:
        return 'open', shrink(vc, base)
    return ('open' if r == z3.sat else 'unknown'), None


def shrink(vc, base):
    """Greedy: smaller numbers while the state still satisfies all assumptions and breaks the goal."""
    best = dict(base)
    for _ in range(3):
        changed = False
        for n, v in list(best.items()):
            if isinstance(v, bool) or v == 0:
                continue
            for c in (0, 1, 2, 3, 5, 10, 17, 100, 1000, 1001, 2000, v // 2**32, v // 1000, v // 2, v & 0xFFFFFFFF, v - 1):
                if 0 <= c < v and vc.violates({**best, n: c}):
                    best[n], changed = c, True
                    break
        if not changed:
            break
    return best
