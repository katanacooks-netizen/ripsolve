#!/usr/bin/python3 -I
"""Reproduces the numbers in RESULTS.md:  nice bench/bench.py ablate | bugs | wrong | time [runs]
Works on copies of programs/ under .state/b, so the normal state is untouched."""
import json, os, re, subprocess, sys, statistics as st, time
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
W = R + '/.state/b'
os.makedirs(W + '/programs', exist_ok=True)
os.makedirs(W + '/.state', exist_ok=True)
if not os.path.lexists(W + '/.venv'): os.symlink(R + '/.venv', W + '/.venv')
LP = {n: open(f'{R}/programs/{n}.lp').read() for n in ('core', 'insurance')}
SP = {n: open(f'{R}/programs/{n}.spec').read() for n in ('core', 'insurance')}

def run(prog, *a):
    t = time.time()
    r = subprocess.run([R + '/target/release/ripsolve', prog, *a, '--json'], env={**os.environ, 'RIPSOLVE_ROOT': W}, capture_output=True, text=True, timeout=300)
    assert r.returncode == 0, r.stderr
    j = json.loads(r.stdout)
    j['wall'] = (time.time() - t) * 1000
    return j
def stop(p): subprocess.run([R + '/target/release/ripsolve', p, 'stop'], env={**os.environ, 'RIPSOLVE_ROOT': W}, capture_output=True)
def setup(name, lp, spec):
    stop(name)
    if os.path.exists(f'{W}/.state/{name}.json'): os.remove(f'{W}/.state/{name}.json')
    open(f'{W}/programs/{name}.lp', 'w').write(lp); open(f'{W}/programs/{name}.spec', 'w').write(spec)
def drop(s, rx):
    out = ''.join(l for l in s.splitlines(True) if not re.search(rx, l)); assert out != s, rx; return out
def sub(s, a, b, n=1):
    assert s.count(a) >= 1, a; return s.replace(a, b, n)
def inop(s, op, a, b):
    i = s.index(f'op {op}('); return s[:i] + sub(s[i:], a, b)

def ablate():
    I = SP['insurance']
    V = {'all': I, 'nocover': drop(I, r'^promise always (covered|deadLocked)'),
         'useronly': drop(drop(I, r'^promise always (covered|deadLocked)'), r'addUp|^pred shares')}
    known = ['covered: sum(receipt.shares if mine else 0) <= pool.total', 'dead: pool.total > 0 ==> pool.total - sum(receipt.shares if mine else 0) >= DEAD']
    for k, s in V.items():
        for how in ('nothing', 'infer', 'known'):
            setup('a', LP['insurance'], s)
            j = run('a', 'open')
            if how == 'infer': run('a', 'infer')
            if how == 'known': run('a', 'feed', *known)
            print(f'== {k} + {how}'); print(run('a', 'open')['text'])
    stop('a')

BUGS = [ # name, program, edit
 ('withdraw does not check the owner', 'insurance', lambda s: inop(s, 'withdraw', '    require(receipt.owner == owner)\n', '')),
 ('first deposit locks no dead shares', 'insurance', lambda s: sub(s, 'minted = amount - DEAD', 'minted = amount')),
 ('withdraw rounds the payout up', 'insurance', lambda s: inop(s, 'withdraw', 'live = mulDiv(', 'live = mulDivCeil(')),
 ('withdraw forgets to lower pool.total', 'insurance', lambda s: inop(s, 'withdraw', '    pool.total = pool.total - burn\n', '')),
 ('withdraw does not check burn <= shares', 'insurance', lambda s: inop(s, 'withdraw', '    require(burn <= receipt.shares)\n', '')),
 ('withdraw ignores the exit cap', 'insurance', lambda s: inop(s, 'withdraw', 'payout = min(live, cap)', 'payout = live')),
 ('withdraw ignores minPayout', 'insurance', lambda s: inop(s, 'withdraw', '    require(payout >= minPayout)\n', '')),
 ('close accepts a receipt with shares', 'insurance', lambda s: inop(s, 'close', '    require(receipt.shares == 0)\n', '')),
 ('deposit rounds minted shares up', 'insurance', lambda s: inop(s, 'deposit', 'minted = mulDiv(', 'minted = mulDivCeil(')),
 ('Op 14 accepts age == limit', 'core', lambda s: sub(s, 'require(age > limit', 'require(age >= limit')),
 ('Op 14 clears a neighbour byte', 'core', lambda s: sub(s, 'STATUS_CLEAR = 0xFFFFFF00FFFFFFFF', 'STATUS_CLEAR = 0xFFFF0000FFFFFFFF')),
 ('Op 4 runs on a market that is not ACTIVE', 'core', lambda s: inop(s, 'updateOracle', "    require(market.status == ACTIVE, 'invalidStatus')\n", '')),
]
def bugs():
    for name, prog, ed in BUGS:
        spec = drop(SP[prog], 'updatedNeverWinds') if prog == 'core' else SP[prog]
        setup('p', ed(LP[prog]), spec)
        j = run('p', 'open')
        f = [l for l in j['text'].splitlines() if l.startswith(('FALSE', 'UNDECIDED'))]
        print(f'== {name}: {j["wall"]:.0f} ms with cold start'); print('\n'.join('  ' + x for x in f) or '  NOT CAUGHT')
        if f:
            n = f[0].split()[1].rstrip(':'); print('\n'.join('    ' + x[:260] for x in run('p', 'why', n)['text'].splitlines()[2:7]))
    stop('p')

WRONG = {'insurance': ['pool.total >= DEAD', 'shares == pool.total', 'mine ==> receipt.pending <= receipt.shares', 'receipt.pending > 0 ==> receipt.exitCap > 0', 'market.insurance >= pool.total',
            'mine ==> receipt.minShares <= receipt.shares', 'pool.total == pool.total', 'mine ==> receipt.depositSlot <= clock.slot', 'receipt.shares * 2 <= pool.total', 'old(pool.total) <= pool.total', 'receipt.share <= 1'],
         'core': ['h.left ==> market.lastOracleSlot == 0', 'market.markPrice > 0', 'market.status == ACTIVE or market.status == RESOLVED', 'h.updated ==> market.lastOracleSlot > 0']}
def wrong():
    for p, cs in WRONG.items():
        setup('w', LP[p], SP[p]); run('w', 'open')
        for c in cs:
            setup('w', LP[p], SP[p]); run('w', 'open')
            j = run('w', 'feed', 'x: ' + c)
            print(f'{j["ms"]:8.1f} ms  ' + next(l.strip()[:230] for l in j['text'].splitlines() if re.match(r'\s+\w+ x: ', l)), '| needed' if any('x' == n for n in j['rec']['needed']) else '')
    stop('w')

def timing(runs):
    print(f'load average {os.getloadavg()[0]:.0f}; {runs} runs each, every run from an empty cache with a warm daemon; ms, median (max)')
    for p in ('insurance', 'core'):
        cold = []; rows = {}
        for r in range(runs):
            for n in (1, 20, 200, 2000):
                setup('t', LP[p], SP[p]); cold.append(run('t', 'open')['wall'])
                j = run('t', 'infer', str(n)); m = j['rec']['ms']
                rows.setdefault(n, []).append({'n': j['rec']['n'], 'client wall': j['wall'], 'total': m['total'], 'evaluator': m['states'] + m['transitions'], 'z3': m['in_solver'], 'other': m['total'] - m['states'] - m['transitions'] - m['in_solver'] , 'queries': j['rec']['solver_queries']})
        cached = [run('t', 'open')['wall'] for _ in range(20)]
        f = lambda x: f'{st.median(x):.1f} ({max(x):.1f})'
        print(p, 'cold start + open', f(cold), '| cached open incl. client', f(cached))
        for n, l in rows.items(): print(f'  asked {n}, got {l[0]["n"]}:', ', '.join(f'{k} {f([x[k] for x in l])}' for k in l[0] if k != 'n'))
    stop('t')

c = sys.argv[1]
{'ablate': ablate, 'bugs': bugs, 'wrong': wrong, 'time': lambda: timing(int(sys.argv[2]) if len(sys.argv) > 2 else 5)}[c]()
