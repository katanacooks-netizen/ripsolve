"""Candidate invariants from fixed shapes over the declared fields. Nothing here knows any program.

Shapes, in this order:  a == const,  a != const,  a <= b,  a == b,  sum <= field,  sum == field,
a > 0 ==> b >= c  (c a constant or a field);  each plain and then under every guard  G ==> shape,
where G is a named true/false predicate, a history flag or a true/false field."""
import itertools
from .lang import typeof, U64


def templates(p, limit=None):
    named = [f for f, t in p.fields.items() if not (p.layouts and f.split('.')[0] in p.layouts)] + list(p.views)
    ty = lambda f: 'int' if f in p.views else p.fields[f]
    ints = [f for f in named if ty(f) not in ('bool', 'key')]
    keys = [f for f in named if ty(f) == 'key']
    guards = [f for f in named if ty(f) == 'bool']
    guards += [n for n, e in p.preds.items() if 'old' not in repr(e) and typeof_safe(e, p) == 'bool']
    consts = [c for c, v in p.consts.items() if v != U64]
    sums = [n for n, e in p.preds.items() if e[0] == 'sum']
    sums += [] if sums else [f'sum({f})' for f in ints if p.is_many(f)]
    base = [f'{a} == {c}' for a in ints for c in ['0', *consts]] + [f'{a} != {c}' for a in ints for c in ['0', *consts]]
    base += [f'{a} <= {b}' for a, b in itertools.permutations(ints, 2)]
    base += [f'{a} == {b}' for a, b in itertools.combinations(ints, 2)]
    base += [f'{a} == {b}' for a, b in itertools.combinations(keys, 2)]
    s = [f'{x} <= {f}' for x in sums for f in ints if not p.is_many(f)]
    s += [f'{x} == {f}' for x in sums for f in ints if not p.is_many(f)]
    imp = [f'{a} > 0 ==> {b} >= {c}' for a, b in itertools.permutations(ints, 2) for c in [*consts, *ints] if c not in (a, b)]
    out = s + base + [f'{g} ==> {b}' for g in guards for b in base] + imp
    return out if limit is None else spread(s, base, [f'{g} ==> {b}' for g in guards for b in base], imp, limit)


def typeof_safe(e, p):
    try:
        return typeof(e, p.fields)
    except Exception:
        return None


def spread(*groups, limit=20):
    """The first `limit` candidates, taken evenly through each group so a small batch still sees every shape."""
    *groups, limit = groups if len(groups) == 5 else (*groups, limit)
    n = [min(len(g), max(1, limit // len(groups))) for g in groups]
    for i in itertools.cycle(range(len(groups))):
        if sum(n) >= min(limit, sum(map(len, groups))): break
        if n[i] < len(groups[i]): n[i] += 1
    return [g[int(k * len(g) / m)] for g, m in zip(groups, n) for k in range(m)][:limit]
