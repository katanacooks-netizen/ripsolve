#!/usr/bin/env python3
"""Used by .claude/skills/ripsolve/port.sh.
port.py PROJECT REV FILE MODULE DIR HANDLER..   one test file per handler: the new handler equals its text at REV
port.py --helpers DIR                           what the old texts reach and what of it changed since REV; test files for that, names printed
port.py --collect DIR OUT HANDLER..             answers, and OUT with the proofs that were found"""
import json, os, re, struct, subprocess, sys
OPTIONS = ['set_option linter.unusedSimpArgs false', 'set_option maxRecDepth 8000', 'set_option maxHeartbeats 4000000']
def lemmas(tool, stores):
    """The lemmas of a tool as they stand in the finished file."""
    text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), tool + '.lean')).read()
    text = re.search(r'-- helpers.*?\n(.*?)-- end of helpers', text, re.S)[1].strip()
    # nothing of it is visible outside the file
    text = re.sub(r'^(theorem|def|abbrev)\b', r'private \1', text, flags=re.M)
    text = re.sub(r'^(macro|syntax|macro_rules)\b', r'local \1', text, flags=re.M)
    if not stores: text = re.sub(r'\n/-! Stores:.*?\nend Stores', '', text, flags=re.S)
    # a local macro ends with its namespace, so these stand behind it
    macros = '\n'.join(re.findall(r'^local (?:syntax|macro).*?(?=\n(?:/--|local |private |end )|\Z)', text, re.M | re.S))
    for m in re.findall(r'^local (?:syntax|macro).*?(?=\n(?:/--|local |private |end )|\Z)', text, re.M | re.S): text = text.replace(m + '\n', '')
    own = '|'.join(re.findall(r'^private (?:theorem|def|abbrev) (\w+)', text, re.M))
    macros = re.sub(rf'(?<![\w.])({own})(?![\w.])', rf'{tool}.\1', macros) + '\n' if macros else ''
    return f'namespace {tool}\n{text}\nend {tool}\n{macros}\n'


DECL = r'((?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*)(def|abbrev|structure|class|inductive|instance|theorem|lemma|opaque|axiom)\b\s*([^\s:({\[]*)'
SYNTAX = r'(?:(?:scoped|local)\s+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|infix[lr]?|prefix|postfix|declare_syntax_cat)\b'

def bare(src):
    """The text without comments, line for line."""
    out, i, depth = [], 0, 0
    while i < len(src):
        two = src[i:i + 2]
        if two == '/-': depth += 1; i += 2; continue
        if depth:
            if two == '-/': depth -= 1; i += 2; continue
            if src[i] == '\n': out.append('\n')
            i += 1; continue
        if two == '--':
            while i < len(src) and src[i] != '\n': i += 1
            continue
        if src[i] == '"':
            m = re.compile(r'"(?:\\.|[^"\\])*"', re.S).match(src, i)
            if m: out.append(m[0]); i = m.end(); continue
        out.append(src[i]); i += 1
    return ''.join(out)

class File:
    """The commands of a Lean file: first line, namespace, name (if it declares one), text without comments and attributes, original text."""
    def __init__(self, src):
        self.lines = src.split('\n'); self.all = []; self.space = None
        code = bare(src).split('\n'); self.code = code
        inner = r'\s+(@\[[^\]]*\]\s*)*((private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(def|abbrev|structure|class|inductive|instance|theorem|lemma|namespace|section|end|notation|macro)(\s+[^\s:]|\s*$|\s*:\s)'
        starts = [i for i, l in enumerate(code) if (re.match(r'[A-Za-z@#]', l) or re.match(inner, l)) and not re.match(r'(where|then|else|deriving|termination_by|decreasing_by|with|by|do|fun|let|if|from|at)\b', l)]
        # an attribute on its own line belongs to the declaration below it
        starts = [i for n, i in enumerate(starts) if n == 0 or not re.fullmatch(r'\s*(@\[[^\]]*\]\s*)+', '\n'.join(code[starts[n - 1]:i]))]
        spaces, variables = [], [[]]
        for i, e in zip(starts, starts[1:] + [len(code)]):
            text = ' '.join('\n'.join(code[i:e]).split())
            text = re.sub(r'^(@\[[^\]]*\]\s*)+', '', text); word = text.split(' ')[0]
            if word in ('namespace', 'section', 'mutual') or text.startswith('noncomputable section'):
                spaces.append(text.split(' ')[1] if word == 'namespace' else None); variables.append(list(variables[-1]))
                if word == 'namespace' and not self.space: self.space = text.split(' ')[1]
                continue
            if word == 'end':
                if spaces: spaces.pop(); variables.pop()
                continue
            if word == 'variable': variables[-1].append(text); continue
            if word in ('open', 'set_option', 'import', 'attribute') and ' in ' not in text or word.startswith('#'): continue
            m = re.match(DECL, text); space = '.'.join(s for s in spaces if s)
            name = m[3] if m else ''
            text = re.sub(r'\b(private|protected) ', '', text[:m.start(2)]) + text[m.start(2):] if m else text
            # for the comparison: line by line with the indentation, since `f a` and `b` below it are not `f a b`; `;` is a line break
            shape, base = [], None
            for l in code[i:e]:
                l = re.sub(r'^(\s*)(@\[[^\]]*\]\s*)+', r'\1', l)
                if base is None: l = re.sub(r'\b(private|protected) ', '', l)
                if not l.strip(): continue
                ind = len(l) - len(l.lstrip()); base = ind if base is None else base
                shape += [' ' * (ind - base) + ' '.join(x.split()) for x in re.split(r'(?<!<);(?!>)', l) if x.strip()]
            text = '\n'.join(shape)
            self.all.append(dict(line=i + 1, end=e, space=space, name=(space + '.' + name if space else name) if name else '', kind=m[2] if m else 'syntax' if re.match(SYNTAX, text) else '',
                                 text=' '.join(variables[-1] + [text])))
    def at(self, line):
        # a macro's constants have the line of the comment above it
        while line < len(self.code) and not self.code[line - 1].strip(): line += 1
        return next((c for c in reversed(self.all) if c['line'] <= line <= c['end']), None)
    def named(self, name): return next((c for c in self.all if c['name'] == name), None)
    def opens(self): return [m[0].rstrip() for m in re.finditer(r'^open .*\n(?: +.*\n)*', '\n'.join(self.lines) + '\n', re.M) if not m[0].rstrip().endswith(' in')]

def git(repo, *a):
    r = subprocess.run(['git', '-C', repo, *a], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None

def lake_hash(b):
    """Lake's hash of a source file, as its .trace files have it."""
    m, M = 0xc6a4a7935bd1e995, (1 << 64) - 1; b = b.replace(b'\r\n', b'\n'); h = (11 ^ (len(b) * m)) & M; n = len(b) // 8
    for k in struct.unpack(f'<{n}Q', b[:8 * n]): k = k * m & M; k ^= k >> 47; k = k * m & M; h = (h ^ k) * m & M
    if len(b) > 8 * n: h = (h ^ int.from_bytes(b[8 * n:], 'little')) * m & M
    h ^= h >> 47; h = h * m & M; h ^= h >> 47
    h = h * m & M; h ^= h >> 47; h ^= m
    return f'{(1723 ^ h) * m & M:016x}'

def compiled(root, path):
    """Is the compiled module the one of this source? Time stamps do not tell: a checkout changes them."""
    o = f'{root}/.lake/build/lib/lean/{path[:-5]}'
    try: known = [x[1] for x in json.load(open(o + '.trace'))['inputs'] if x[0].endswith('/' + path)]
    except (OSError, ValueError, KeyError): known = []
    if known: return lake_hash(open(f'{root}/{path}', 'rb').read()) in known
    return os.path.getmtime(o + '.olean') >= os.path.getmtime(f'{root}/{path}')

class Repo:
    """The project or one of its packages, now and at the commit that belonged to REV."""
    def __init__(self, root, rev, lib): self.root, self.rev, self.lib, self.old, self.now = root, rev, lib, {}, {}
    def then(self, path):
        if path not in self.old: src = git(self.root, 'show', f'{self.rev}:{path}'); self.old[path] = File(src) if src is not None else None
        return self.old[path]
    def today(self, path):
        if path not in self.now: self.now[path] = File(open(f'{self.root}/{path}').read())
        return self.now[path]
    def grep(self, pattern): return [l.split(':', 1)[1] for l in (git(self.root, 'grep', '-lE', pattern, self.rev, '--', '*.lean') or '').split('\n') if l]
    def before(self, c, path, const):
        """('same' | 'changed' | 'new', the old command, its path) for the command c that declares const today"""
        name = c['name'] or const; short = name.split('.')[-1]
        f = self.then(path)
        if f:
            if any(o['text'] == c['text'] and o['space'] == c['space'] for o in f.all): return 'same', c, path
            for n in (name, const):
                if o := f.named(n): return 'changed', o, path
        # moved: every definition of this name that is gone today, or that the handler could have meant, has this text
        found = []
        for q in self.grep(rf'(def|abbrev|structure|class|inductive|instance|opaque) +([A-Za-z_.]*\.)?{re.escape(short)}([^A-Za-z0-9_]|$)'):
            for o in self.then(q).all:
                if o['name'] in (name, const): return ('same' if o['text'] == c['text'] else 'changed'), o, q
                if o['name'].split('.')[-1] == short and o['name']: found.append((o, q))
        gone = [(o, q) for o, q in found if name.startswith(o['space'] + '.') or not os.path.exists(f'{self.root}/{q}') or not self.today(q).named(o['name'])]
        if gone and all(o['text'] == c['text'] for o, _ in gone): return 'same', *gone[0]
        if gone: return 'changed', *next((o, q) for o, q in gone if o['text'] != c['text'])
        return 'new', None, None

def test_file(out, i, module, f, c, args_of):
    """The test file of one definition: today's version equals the text of c, from file f at REV. False if c has not the form for it."""
    src = f.lines[c['line'] - 1:c['end']]; n = c['name'].split('.')[-1]; k = next(k for k, l in enumerate(src) if re.search(rf'\b(def|abbrev)\s+(\S*\.)?{re.escape(n)}\b', l))
    # the body starts at the first `:=` outside brackets: a default argument has one too
    code = f.code[c['line'] - 1:c['end']]; depth, j, at = 0, None, 0
    for n0, l in enumerate(code[k:], k):
        for m in re.finditer(r'[(\[{⦃]|[)\]}⦄]|:=', l):
            if m[0] != ':=': depth += 1 if m[0] in '([{⦃' else -1
            elif depth == 0: j, at = n0, m.start(); break
        if j is not None: break
    if j is None: return False
    head = ' '.join(x.strip() for x in [*code[k:j], code[j][:at]]).strip(); rest = src[j][at + 2:].strip()
    sig = re.match(rf'.*?\b(?:def|abbrev)\s+(\S*\.)?{re.escape(n)}\b\s*((?:[({{\[].*[)}}\]])?)\s*:\s*(.+)$', head)
    if not sig: return False
    body, code = src[j + 1:], f.code[c['line'] + j:c['end']]
    while body and not code[len(body) - 1].strip(): body.pop()
    args = ' '.join(a for g in re.findall(r'\(([^:()]*):', sig[2]) for a in g.split())
    text = [rest, *['  ' + b if b else b for b in body]]
    if '--' in text[-1]: text.append('   ')
    thm = [f'/-- `{n}` equals its text before the port. -/', f'theorem {n}_eq {sig[2]} : {n} {args} = (('.replace('  ', ' ') + text[0], *text[1:]]
    thm[-1] += f') : {sig[3]}) := by'
    if sig[3].startswith('SolanaM') and rest == 'do' and sig[3] == 'SolanaM Unit': thm[1] = thm[1].replace(' = ((do', ' = (do'); thm[-1] = thm[-1].replace(') : SolanaM Unit) := by', ') := by')
    top = [f'import {module}', 'import LeanSVM.Verify.Query', f'namespace {c["space"]}', *dict.fromkeys(f.opens()), *OPTIONS]
    # during the search only the time limit counts; the finished proof has to meet the one in OPTIONS
    search = [l.replace('4000000', '0') if 'maxHeartbeats' in l else l for l in top]
    open(f'{out}/{i}.thm', 'w').write('\n'.join(thm))
    open(f'{out}/{i}.lean', 'w').write('\n'.join(['import PortEq', *search, *thm, '  port_eq', f'end {c["space"]}', '']))
    # the second way, tried when the first one fails
    open(f'{out}/{i}.whole.lean', 'w').write('\n'.join(['import PortEqWhole', *top, *thm, '  port_eq_whole', f'end {c["space"]}', '']))
    open(f'{out}/{i}.top', 'w').write('\n'.join(top)); open(f'{out}/{i}.space', 'w').write(c['space'])
    return True

def write(project, rev, path, module, out, *names):
    f = Repo(project, rev, '').then(path)
    if not f: sys.exit(f'no {path} at {rev}')
    if not compiled(project, path): sys.exit(f'{path} is not the source of its compiled module: lake build {module}')
    for n in names:
        c = next((c for c in f.all if c['kind'] == 'def' and c['name'].split('.')[-1] == n), None)
        if c is None: sys.exit(f'no def {n} in {path} at {rev}')
        if not test_file(out, n, module, f, c, None): sys.exit(f'{n} at {rev} is not of the form `def {n} (..) : SolanaM Unit := do`')
    # handlers whose own text is today what it was at REV, in this file or wherever it is now
    old = {n: next(c for c in f.all if c['kind'] == 'def' and c['name'].split('.')[-1] == n) for n in names}
    here = {path, *(git(project, 'grep', '-lE', '--untracked', rf"def ({'|'.join(names)})([^A-Za-z0-9_]|$)", '--', '*.lean') or '').split()}
    now = [c for q in here if os.path.exists(f'{project}/{q}') for c in File(open(f'{project}/{q}').read()).all]
    same = [n for n in names if any(c['name'] == old[n]['name'] and c['text'] == old[n]['text'] for c in now)]
    json.dump(dict(project=project, rev=rev, module=module, todo=names, done={}, same=same, texts={n: next(c['text'] for c in f.all if c['name'].split('.')[-1] == n) for n in names}), open(f'{out}/state', 'w'))

def helpers(d):
    """For each text just tested: which definitions that it reaches are not what they were at REV."""
    s = json.load(open(f'{d}/state')); project, rev = s['project'], s['rev']; start = os.path.getmtime(f'{d}/start')
    packages = lambda text: {p['name'].strip('«»'): p['rev'] for p in json.loads(text)['packages'] if p.get('rev')} if text else {}
    was, now = packages(git(project, 'show', f'{rev}:lake-manifest.json')), packages(open(f'{project}/lake-manifest.json').read() if os.path.exists(f'{project}/lake-manifest.json') else '')
    repos = [Repo(project, rev, f'{project}/.lake/build/lib/lean')]
    for p in sorted(os.listdir(f'{project}/.lake/packages')): repos.append(Repo(f'{project}/.lake/packages/{p}', was.get(p) if was.get(p) != now.get(p) else None, None))
    where, verdict, fresh, signs = {}, {}, [], {}
    # files that are not what they were may define a notation, also when no definition in them is reached
    differ = [q for q in (git(project, 'diff', '--name-only', rev, '--', '*.lean') + git(project, 'ls-files', '--others', '--exclude-standard', '--', '*.lean')).split('\n') if q]
    for item in s['todo']:
        bad = {}
        if not os.path.exists(f'{d}/{item}.uses'): s['done'][item] = None; continue
        texts = [(s['texts'][item], '')]; files = {(repos[0], q) for q in differ}
        uses, ahead = {}, []
        for l in open(f'{d}/{item}.uses'):
            kind, *w = l.split()
            if kind == 'ROOT': ahead = w
            else: uses[w[0]] = w[1:]
        seen = set(ahead)
        while ahead:
            const = ahead.pop()
            if const not in uses: continue   # Lean's own
            place, line, *deps = uses[const]; line = int(line); const = re.sub(r'^_private\..*?\.0\.', '', const); ahead0 = [x for x in deps if x not in seen]
            seen.update(ahead0); ahead += ahead0
            if place == '-' or line == 0: continue
            if place not in where:
                path = place.replace('.', '/') + '.lean'; where[place] = next(((r, path) for r in repos if os.path.exists(f'{r.root}/{path}')), None)
            if where[place] is None: bad[const] = 'has no source here'; continue
            r, path = where[place]
            if r.lib:
                o = f'{r.lib}/{path[:-5]}.olean'
                if path not in r.now and not compiled(r.root, path): sys.exit(f'{path} is not the source of its compiled module: lake build {place}')
                if os.path.getmtime(o) > start: sys.exit(f'{place} was rebuilt during this run, so nothing is known: run it again after the build')
            elif r.rev is None: continue   # the same commit of the library
            elif git(r.root, 'cat-file', '-e', r.rev) is None: bad[const] = f'comes from {os.path.basename(r.root)}, whose commit at that time is not here'; continue
            c = r.today(path).at(line)
            if c is None: bad[const] = 'was not found in its file'; continue
            files.add((r, path)); key = (path, c['line'], '' if c['name'] else const)
            if key not in verdict: verdict[key] = r.before(c, path, const)
            v, o, q = verdict[key]; texts.append((c['text'], path))
            if v == 'new': bad[const] = 'is new'
            if v == 'changed':
                # what today's version mentions does not count: its old text is compared on its own
                del ahead[len(ahead) - len(ahead0):]; seen.difference_update(ahead0)
                i = o['name']; bad[i] = 'changed'
                if i not in s['done'] and i not in s['todo'] and i not in fresh and o['kind'] in ('def', 'abbrev') and o['name'] and test_file(d, i, s['module'], r.then(q), o, None):
                    fresh.append(i); s['texts'][i] = o['text']
        # notations and macros are not definitions: one that changed counts if a reached text uses its word
        for r, path in files:
            if (r, path) not in signs:
                f = r.then(path) if r.rev else r.today(path); g = r.today(path) if os.path.exists(f'{r.root}/{path}') else None
                signs[r, path] = [{c['text'] for c in x.all if c['kind'] == 'syntax'} if x else set() for x in (f, g)]
            a, b = signs[r, path]
            for t in a ^ b:
                words = [w.strip() for w in re.findall(r'"([^"]*)"', t.split('=>')[0]) if re.search(r'\w', w)][:1]
                for w in words:
                    if any(re.search(rf'(?<![\w.]){re.escape(w)}(?!\w)', x) for x, at in texts if not t.startswith('local') or at == path): bad[f'notation "{w}"'] = 'changed'
        s['done'][item] = bad
    s['todo'] = fresh; json.dump(s, open(f'{d}/state', 'w')); print('\n'.join(fresh))

def collect(d, out, *names):
    read = lambda f: open(f'{d}/{f}').read()
    s = json.load(open(f'{d}/state')); proofs, said = {}, {}
    for n in s['done']:
        rc, text = int(read(n + '.rc')), read(n + '.out')
        if rc == 0 and os.path.exists(f'{d}/{n}.script') and s['done'][n] is not None:
            proofs[n] = read(n + '.thm') + '\n' + ''.join('  ' + l + '\n' for l in read(n + '.script').rstrip().split('\n')).rstrip()
        elif rc == 124: said[n] = 'out of time'
        elif m := re.search(r'[Uu]nknown (?:identifier|constant) `([^`]*)`', text): said[n] = f'helper {m[1]} is gone since REV, or private'
        else:
            m = re.search(r'first difference.*', text, re.S)
            said[n] = m[0].strip() if m else text.strip()[:600]
    # a text is what it was only if everything it reaches is
    def broken(n, seen):
        if n in said: return n, None
        for h, why in s['done'][n].items():
            if h in seen: continue
            seen.add(h)
            if h not in s['done']: return h, why
            if b := broken(h, seen): return (h, why) if b[1] is None else b
    keep, shown, idle = [], [], []
    for n in names:
        if n in s['same'] and s['done'].get(n) == {}: idle.append(n); print(f'unchanged {n}: identical text at REV, nothing was compared. Name the commit before the port'); continue
        if n in said: print(f'open {n}: {said[n]}'); continue
        seen = set(); b = broken(n, seen)
        if b:
            print(f'open {n}: {"" if b[0].startswith("notation") else "helper "}{b[0]} {b[1]} since REV')
            if b[0] in said and b[0] not in shown: shown.append(b[0]); print('  ' + said[b[0]].replace('\n', '\n  '))
        else: keep.append(n); keep += [h for h in seen if h in proofs and h not in keep]; print(f'same {n}')
    done = [n for n in names if n in keep]
    if not done: return 4 if idle else 1
    space = read(done[0] + '.space'); text = '/- Written by ripsolve port.sh: ported handlers equal their text before the port. -/\n' + '\n'.join(l for l in read(done[0] + '.top').split('\n') if l.startswith('import ')) + '\n' + ''.join(lemmas(t, any('port_stores' in proofs[n] or 'run_fill' in proofs[n] or 'last_fill' in proofs[n] for n in keep)) for t in ('PortEq', 'PortEqWhole') if any(t + '.' in proofs[n] for n in keep)) + '\n'.join(l for l in read(done[0] + '.top').split('\n') if not l.startswith('import ')) + '\n\n' + '\n\n'.join(proofs[n] for n in done) + f'\n\nend {space}\n'
    for h in keep:
        if h not in names: text += '\n' + '\n'.join(l for l in read(h + '.top').split('\n') if not l.startswith('import ')) + f'\n{proofs[h]}\nend {read(h + ".space")}\n'
    os.makedirs(os.path.dirname(out), exist_ok=True); open(out, 'w').write(text)
    full = [read(n + '.space') + '.' + n.split('.')[-1] + '_eq' for n in keep]
    open(f'{d}/check.lean', 'w').write(text + '\n'.join(f'#print axioms {n}' for n in full) + '\n')
    return 4 if idle else 0 if len(done) == len(names) else 3

if __name__ == '__main__':
    if sys.argv[1] == '--collect': sys.exit(collect(*sys.argv[2:]))
    if sys.argv[1] == '--helpers': sys.exit(helpers(sys.argv[2]))
    write(*sys.argv[1:])
