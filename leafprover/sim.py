"""Random runs of the handler model from the initial state. Everything sampled here is genuinely reachable."""
import random
from .lang import U64, subst
from .vc import compile_fn, py, predicate


class Sim:
    def __init__(self, goals, seed=1, runs=60, steps=40, tries=40):
        self.g, self.p, self.rnd = goals, goals.p, random.Random(seed)
        self.F = [f for f in self.p.fields if not self.p.is_many(f)]
        self.R = [f for f in self.p.fields if self.p.is_many(f)]
        self.samples = {op: [] for op in self.p.ops}      # E dicts of successful calls, lets and sums included
        self.wraps = {}                                   # op -> item index -> E at a raw-arithmetic wrap
        self.states = []                                  # E dicts of reachable states (pre-state names)
        self.run_op = {op: self.compile(op) for op in self.p.ops}
        self.nums = {op: sorted({0, 1, 2, 1000, U64} | self.consts([i for i in fl.items])) for op, fl in goals.flats.items()}
        pre = goals.pre_map()
        self.contrib = [predicate(goals.contrib(k, pre)) for k in range(len(goals.sumlist))]
        self.init_ok = predicate(self.conj([subst(i, pre) for i in self.p.init]))
        for i in range(runs):
            self.run(steps, tries, big=i % 4 == 0)

    @staticmethod
    def conj(xs):
        out = ('t', True)
        for x in xs: out = ('and', out, x)
        return out

    def consts(self, e):
        out = set()
        for x in e:
            if isinstance(x, tuple):
                if x and x[0] == 'n': out |= {x[1], x[1] + 1, max(x[1] - 1, 0)}
                else: out |= self.consts(x)
        return {min(x, U64) for x in out}

    def compile(self, op):
        ls = []
        for i, it in enumerate(self.g.flats[op].items):
            if it[0] == 'let': ls.append(f"E[{it[1]!r}] = {py(it[2])}")
            elif it[0] == 'req': ls.append(f"if not {py(it[1])}: return {-i - 1}")
            else: ls.append(f"if not {py(it[1])}: return {i + 1}")
        return compile_fn(ls + ["return 0"])

    def value(self, t, pool, op, big):
        r = self.rnd
        if t == 'bool': return r.random() < .9
        if t == 'key': return r.choice(pool['key'])
        x = r.random()
        if t == 'u8': return r.choice([0, 0, 1, 2])
        if x < .45: v = r.choice(pool['num']) + r.choice([0, 0, 0, 1, -1])
        elif x < .65 and op: v = r.choice(self.nums[op])
        elif x < .9: v = r.randrange(0, 5000)
        else: v = r.getrandbits(r.randrange(1, 65 if big else 32))
        return min(max(v, 0), U64)

    def with_sums(self, E, G, recs, i, j):
        for k, c in enumerate(self.contrib):
            tot = 0
            for q, rec in enumerate(recs):
                v = c({**G, **rec})
                tot += v
                if q == i or q == j: tot -= 0
                if q not in (i, j): E[f'rest{k}'] = E.get(f'rest{k}', 0) + v
            E.setdefault(f'rest{k}', 0)
            E[f'sum{k}'] = tot

    def run(self, steps, tries, big):
        r, p, g = self.rnd, self.p, self.g
        pool = {'key': [1, 2, 3], 'num': [0, 1, 5000]}
        for _ in range(500):
            G = {f: self.value(p.fields[f], pool, None, big) if p.fields[f] != 'ghost' else p.ghosts[f] for f in self.F}
            recs = [{f: self.value(p.fields[f], pool, None, False) for f in self.R} for _ in range(3)]
            if 'receipt.magic' in recs[0]:
                for q in recs: q['receipt.magic'] = 0
            if all(self.init_ok({**G, **q}) for q in recs): break
        else:
            return
        ops = list(p.ops)
        for _ in range(steps):
            op = r.choice(ops)
            fl = g.flats[op]
            for _ in range(tries):
                i = r.randrange(3)
                j = (i + r.choice([1, 2])) % 3
                E = {**G, **recs[i], **{g.other(f): v for f, v in recs[j].items()}}
                pool = {'key': [v for f, v in E.items() if p.fields.get(f) == 'key'] + [1, 2, 3],
                        'num': [v for f, v in E.items() if p.fields.get(f) in ('u64', 'u32')]}
                E.update({a: self.value(t, pool, op, big) for a, t in fl.args.items()})
                self.with_sums(E, G, recs, i, j)
                rc = self.run_op[op](E)
                if rc > 0:
                    self.wraps.setdefault(op, {}).setdefault(rc - 1, E)
                    return
                if rc == 0:
                    ev = lambda f: E[fl.cur[f][1]] if fl.cur[f][0] == 'v' else fl.cur[f][1]
                    G = {f: ev(f) for f in self.F}
                    recs[i] = {f: ev(f) for f in self.R}
                    for k, c in enumerate(self.contrib):
                        E[f"sum{k}'"] = sum(c({**G, **q}) for q in recs)
                    self.samples[op].append(E)
                    S = {**G, **recs[i], **{g.other(f): v for f, v in recs[j].items()}}
                    self.with_sums(S, G, recs, i, j)
                    self.states.append(S)
                    break
