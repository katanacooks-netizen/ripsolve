#!/usr/bin/env python3
"""Build the pull-request files from rows/ and lean/: Percolator module names, no Ripsolve import, only used
library lemmas, lines of at most 100 columns. Usage: pr/pack.py (writes pr/Percolator/...)."""
import re, os
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
A, P, O = 'Percolator/Audit/', 'Percolator/Core/Proofs/', 'Percolator/Oracles/Proofs/'
DECL = re.compile(r'^(?:@\[[^\]]*\] )?(?:private )?(?:theorem|def|abbrev|structure|inductive|macro|elab)\s+("?[^\s:({\["]+)')

TIGHT = set()
def body(path):
    """(imports, module doc, opens, blocks). A block is a top-level piece of text."""
    imps, blocks, cur = [], [], []
    text = open(path).read()
    text = re.sub(r'^#print axioms.*\n?', '', text, flags=re.M)
    lines = text.split('\n')
    i, com = 0, False
    for l in lines:
        if l.startswith('import '): imps.append(l[7:].strip()); continue
        starts = not com and l and not l[0].isspace() and l[0] not in ')}|⟨·]'
        prev = cur[-1] if cur else ''
        glued = cur and (all(x.startswith(('/--', 'open Lean Meta', 'set_option', '@[', 'variable')) or not x.strip() for x in cur)
                         or (re.match(r'/--|open .* in$|set_option .* in$', cur[0]) and not any(DECL.match(x) for x in cur)))
        if starts and not (glued and not cur[0].startswith('variable')):
            blocks.append('\n'.join(cur)); cur = []
        cur.append(l)
        if '/-' in l and '-/' not in l[l.index('/-'):]: com = True
        elif com and '-/' in l: com = False
    blocks.append('\n'.join(cur))
    gap = [False] + [b.endswith('\n') for b in blocks]     # was there a blank line before this block?
    for b, g in zip(blocks, gap):
        if b.strip() and not g: TIGHT.add(b.strip('\n'))
    return imps, [b.strip('\n') for b in blocks if b.strip()]

def name(b):
    for l in b.split('\n'):
        m = DECL.match(l)
        if m: return m[1].strip('"')

def closure(lib, users):
    """The blocks of `lib` that `users` need, directly or not."""
    need, todo = set(), [users]
    names = {name(b): b for b in lib if name(b) and name(b) != 'one'}     # `one` is also a local name
    while todo:
        t = re.sub(r'--.*', '', re.sub(r'(?s)/-.*?-/', '', todo.pop()))     # comments do not count
        for n, b in names.items():
            if n not in need and re.search(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", t): need.add(n); todo.append(b)
    return [b for b in lib if (name(b) in need) if name(b)]

# ---- wrapping -------------------------------------------------------------------------------------------------
W = 100
def scan(l):
    """For each space: (position, bracket depth, start of the innermost layout block opened in this line)."""
    out, stack, blocks, i = [], [], [], 0
    while i < len(l):
        c = l[i]
        if c == '"':
            j = i + 1
            while j < len(l) and l[j] != '"': j += 2 if l[j] == '\\' else 1
            i = j + 1; continue
        if l.startswith('--', i): break
        if c in '([{⟨':
            stack.append(c)        # `(tac ..)` is a layout block too
            if re.match(r'\((refine|exact|with_reducible|simp|rw|obtain|have|dsimp|apply|intro) ', l[i:]): blocks.append((i, len(stack)))
        elif c in ')]}⟩':
            if stack: stack.pop()
            blocks = [b for b in blocks if b[1] <= len(stack)]
        elif c == ' ' and i > len(l) - len(l.lstrip()): out.append((i, len(stack), [b[0] for b in blocks]))
        m = re.match(r'(?:by|do|calc|with_reducible|first|repeat|try) ', l[i:])
        if m and (i == 0 or not (l[i-1].isalnum() or l[i-1] in "_.'")): blocks.append((i + len(m[0]) - 1, len(stack)))
        m = re.match(r'with ', l[i:]) if '{' in stack else None
        if m: blocks.append((i + 4, len(stack)))
        m = re.match(r'=> ', l[i:])
        if m and re.match(r'\s*(\||case )', l): blocks.append((i + 2, len(stack)))
        i += 1
    return out

def wrap(l, top=True, ind=None):
    if len(l) <= W: return [l]
    if top:                        # `a; b` at the level of the line: two lines
        bul = l.lstrip().startswith('· ')
        for q, d, b in scan(l):
            if d == 0 and not b and l[q-1] == ';' and not re.match(r'\s*(\||theorem|have|by|macro|first|exact|refine|\()', l):
                return wrap(l[:q-1]) + wrap(' ' * (len(l) - len(l.lstrip()) + (2 if bul else 0)) + l[q+1:])
    base = len(l) - len(l.lstrip())
    if ind is None: ind = base + (6 if l.lstrip().startswith('· ') else 4)
    cs = [(p, d, b) for p, d, b in scan(l) if base < p <= W and p > base + 12]
    def score(c):
        p, d, b = c
        nxt, prv = l[p+1:p+3], l[:p]
        s = -3 * d + p / 9
        if b: s -= 1000            # a break inside a block that starts in this line moves its column
        if prv.endswith((':=', '=>', '→', '∧', '↔', '↦', ',', ' by', '<;>', ' =', '←')): s += 4
        if prv.endswith((';',)): s += 5
        if prv.endswith((' fun', ' ∃', ' ∀', ' let', ' have', ' rw', ' simp', ' at', ' with', '·', ' exact', ' refine', ' show', ' from', ' only', ' if', ' ¬', ' obtain', 'theorem', 'def', ' cases', ' intro', ' |')): s -= 25
        if re.match(r'(:=|=>|→|∧|↔|↦|,|by |at |with |=|<;>|\+|\*|-|/|≤|<|\||do |then|else)', l[p+1:]): s -= 8
        return s
    if not cs: return [l]
    best = max(cs, key=score)
    if best[2]: 
        q = best[2][0]             # break right after the keyword that opens the outermost block
        if q > base + 2: best = (q, 0, [])
    p = best[0]
    head, tail = l[:p + (l[p] != ' ')].rstrip(), l[p+1:].lstrip()
    r = wrap(' ' * ind + tail, False, ind)
    # a block opened at the end of `head` owns the following lines
    if re.search(r'\bby$', head) or l[p] != ' ': r = wrap(' ' * ind + tail, True)
    return ([head] if len(head) <= W else wrap(head, False, ind)) + r

def comment(b):
    """Reflow a comment that has a long line, paragraph by paragraph."""
    if all(len(l) <= W for l in b): return b
    paras = []
    for l in b:
        fresh = not paras or not l.strip() or not paras[-1][-1].strip() or re.match(r'\s*(\d+\.|-|#|/-)', l)
        if fresh: paras.append([l])
        else: paras[-1].append(l)
    out = []
    for p in paras:
        base = ' ' * (len(p[0]) - len(p[0].lstrip())); cur = base.rstrip(' ') if not base else base[:-1]
        cur = ''
        for w in ' '.join(x.strip() for x in p).split():
            if cur and len(cur) + len(w) + 1 > W: out.append(cur); cur = ''
            cur = cur + ' ' + w if cur else base + w
        out.append(cur)
    return out

def fold(text):
    out, com, buf = [], False, []
    for l in text.split('\n'):
        opens = l.lstrip().startswith(('/-', '--')) or com
        if '/-' in l and '-/' not in l: com = True
        elif '-/' in l: com = False
        if opens:
            buf.append(l)
            if not com: out += comment(buf); buf = []
        elif l.startswith('open ') and len(l) > W:
            cur = 'open'
            for w in l.split()[1:]:
                if len(cur) + len(w) + 1 > W: out.append(cur); cur = 'open'
                cur += ' ' + w
            out.append(cur)
        elif re.search(r'\s{2,}--', l) and len(l) > W:
            k = re.search(r'\s{2,}--', l).start(); ind = ' ' * (len(l) - len(l.lstrip()))
            out += comment([ind + l[k:].strip()]) + wrap(l[:k])
        else: out += wrap(l)
    return '\n'.join(out)

# ---- files ----------------------------------------------------------------------------------------------------
def module(path): return path[:-5].replace('/', '.')
ROW = {r: body(f'rows/{r}.lean') for r in 'OpOutcome OutcomeKit OracleCompute Instances Rows CpiEntry CpiRow AdapterCall CrankKit Cranks'.split()}
def split(r):
    imps, bs = ROW[r]
    ns = next(i for i, b in enumerate(bs) if b.startswith('namespace '))
    opens = [b for b in bs[ns+1:] if b.startswith('open ') and '\n' not in b and not DECL.search(b)]
    rest = [b for b in bs[ns+1:] if b not in opens and not re.match(r'end Percolator\.Core\.Audit$', b)]
    return [i for i in imps if i.startswith(('Percolator', 'LeanSVM', 'Lean.'))], opens, rest
def pull(bs, names):
    a = [b for b in bs if name(b) in names]; assert len(a) == len(names), (names, [name(b) for b in a])
    return a, [b for b in bs if name(b) not in names]

lib = [(p, body(p)) for p in ('lean/Ripsolve.lean', 'lean/RipsolveTx.lean', 'lean/RipsolveCompute.lean')]
S = {r: split(r) for r in ROW}
cpiS, S['CpiRow'] = pull(S['CpiRow'][2], ['OracleFundingAndSnapCpi']), S['CpiRow']
crS = pull(S['Cranks'][2], ['linkedHandler', 'CrankObeysOracleRules', 'AdapterCrankObeysRules', 'EwmaCrankObeysRules'])

def write(path, imports, doc, opens, blocks, ns='Percolator.Core.Audit'):
    ops, seen = [], []
    for o in opens:
        for w in o.split()[1:]:
            w = 'Percolator.Core.Proofs.OpOutcomeLib' if w == 'Ripsolve' else w
            if w not in seen and w != ns: seen.append(w)
    text = '\n'.join(f'import {i}' for i in dict.fromkeys(imports)) + f'\n\n/-!\n{doc}\n-/\nnamespace {ns}\n'
    text += 'open ' + ' '.join(seen) + '\n\n' + ''.join(('\n' if b in TIGHT and i else '\n\n' if i else '') + b for i, b in enumerate(blocks)) + f'\n\nend {ns}\n'
    text = fold(text.replace('Ripsolve.', 'OpOutcomeLib.').replace(' ok_cond_unit,', ''))
    os.makedirs(os.path.dirname('pr/' + path), exist_ok=True)
    open('pr/' + path, 'w').write(text)
    long = [i + 1 for i, l in enumerate(text.split('\n')) if len(l) > W]
    print(f'{path}: {text.count(chr(10))} lines' + (f', too long: {long}' if long else ''))

PN = 'Percolator.Core.Proofs'
stmt = A + 'OpOutcome.lean'
si, so, sb = S['OpOutcome']
write(stmt, si + ['LeanSVM.Verify.CpiSlotEffect', 'LeanSVM.Verify.CalleeLinkDepth', 'LeanSVM.Verify.CpiCommitAuto', 'LeanSVM.Verify.LinkedCpiAuto', 'Percolator.Oracles.Audit.EwmaOracle'],
      '# The exact outcome of a Core op\n\n`OpOutcome` is written once. Its Op 4 and Op 14 instances, and the Op 4 funding rules for a transaction,\nfor any caller through CPI, and for a successful crank of either oracle adapter.\nStatements only.',
      so + ['open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.LinkedCpiAuto', 'open Percolator.Oracles.Audit'],
      sb + cpiS[0] + crS[0])
users = '\n'.join(open(f'rows/{r}.lean').read() for r in ROW)
used = [closure([b for _, (_, bs) in lib for b in bs], users)][0]
comp = [b for b in used if b in lib[2][1][1] and name(b) != 'ok_cond_unit']     # no proof here uses it
byts = [b for b in used if b not in lib[2][1][1]]
LN = 'Percolator.Core.Proofs.OpOutcomeLib'
LO = ['open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent']
write(P + 'OpOutcomeWords.lean', ['LeanSVM.Verify.DslEvent', 'LeanSVM.Verify.HandlerCpiWriteback', 'LeanSVM.Verify.ConstructiveChainAuto', 'Lean.Elab.Tactic'],
      '# Words written into an account, read back as named fields\n\nIt names no program.', LO, byts, LN)
CO = ['open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith']
write(P + 'OpOutcomeCompute.lean', ['LeanSVM.Verify.DslBranch', 'LeanSVM.Verify.DslArith'],
      '# A checked computation as one formula over exact numbers\n\nIt names no program.', CO,
      [b for b in lib[2][1][1] if b in comp or b.startswith('variable')], LN)
def nb(r): return S[r][2]
def go(path, deps, rs, doc, blocks=None, ns=PN):
    imps = [module(d) for d in deps] + [i for r in rs for i in S[r][0]]
    write(path, imps, doc, ['open Percolator.Core.Audit' + (' ' + PN if ns != PN else '')] + [o for r in rs for o in S[r][1]], blocks or [b for r in rs for b in nb(r)], ns)
go(P + 'OpOutcomeKit.lean', [stmt, P + 'OpOutcomeWords.lean'], ['OutcomeKit'], "# From a handler's exact behaviour to `OpOutcome`\n\nWritten once; it names no op.")
go(P + 'OpOutcomeOracleCompute.lean', [stmt, P + 'OpOutcomeCompute.lean'], ['OracleCompute'], '# Op 4: what `oracleCompute` does, in exact numbers\n\nIt is about the computation alone, however the program was entered.')
go(P + 'OpOutcomeInstances.lean', [P + 'OpOutcomeKit.lean', P + 'OpOutcomeOracleCompute.lean'], ['Instances', 'Rows'], '# `OpOutcome` of Op 4 and Op 14, and the Op 4 funding rules\n\nWith a transaction that exercises the rounding.')
go(P + 'OpOutcomeCpi.lean', [P + 'OpOutcomeInstances.lean'], ['CpiEntry', 'CpiRow'], '# A handler entered through CPI, and the Op 4 funding rules for any caller', nb('CpiEntry') + cpiS[1])
go(O + 'OracleCrankCall.lean', [P + 'OpOutcomeCpi.lean'], ['AdapterCall', 'CrankKit'], '# The Op 4 call that both oracle adapters make, and what a crank keeps around it', ns='Percolator.Oracles.Proofs')
go(O + 'OracleCrankRules.lean', [O + 'OracleCrankCall.lean'], ['Cranks'], '# A successful crank of either oracle adapter obeys the Op 4 rules', crS[1], 'Percolator.Oracles.Proofs')
