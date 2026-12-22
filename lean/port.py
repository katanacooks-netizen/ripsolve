#!/usr/bin/env python3
"""Used by .claude/skills/ripsolve/port.sh.
port.py PROJECT REV FILE MODULE DIR HANDLER..   one test file per handler: the new handler equals its text at REV
port.py --collect DIR OUT HANDLER..             answers, and OUT with the proofs that were found"""
import os, re, subprocess, sys
OPTIONS = ['set_option linter.unusedSimpArgs false', 'set_option maxRecDepth 8000', 'set_option maxHeartbeats 1000000']
HELPERS = '''private theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split
  all_goals rfl
private theorem bind_done_eq (m : LeanSVM.SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s
  change LeanSVM.SolanaM.bind m (fun _ => LeanSVM.SolanaM.pure ()) s = m s
  unfold LeanSVM.SolanaM.bind LeanSVM.SolanaM.pure
  cases m s
  all_goals rfl
private theorem require_len_zero (n e : UInt64) : LeanSVM.SolanaM.require (decide (n ≥ 0)) e = pure () := by
  have h : n ≥ 0 := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  simp only [h, decide_true]
  rfl
private theorem require_len_ofNat (n e : UInt64) : LeanSVM.SolanaM.require (decide (n ≥ UInt64.ofNat 0)) e = pure () :=
  require_len_zero n e'''

def write(project, rev, path, module, out, *names):
    src = subprocess.run(['git', '-C', project, 'show', f'{rev}:{path}'], capture_output=True, text=True, check=True).stdout.split('\n')
    space = next(l.split()[1] for l in src if l.startswith('namespace '))
    opens = [l for l in src if re.match(r'open ', l) and not l.rstrip().endswith(' in')]
    top = [f'import {module}', f'namespace {space}', *dict.fromkeys(opens), *OPTIONS]
    for n in names:
        i = next((k for k, l in enumerate(src) if re.match(rf'(@\[.*\] )?def {n}\b', l)), None)
        if i is None: sys.exit(f'no def {n} in {path} at {rev}')
        j = i
        while j < len(src) and ':= do' not in src[j]: j += 1
        head = ' '.join(x.strip() for x in src[i:j + 1])
        sig = re.match(rf'.*?def {n}\s*(.*?)\s*:\s*SolanaM Unit := do$', head)
        if not sig: sys.exit(f'{n} at {rev} is not of the form `def {n} (..) : SolanaM Unit := do`')
        e = j + 1
        while e < len(src) and (src[e].startswith(' ') or not src[e]): e += 1
        body = src[j + 1:e]
        while not body[-1].strip(): body.pop()
        args = ' '.join(a for g in re.findall(r'\(([^:()]*):', sig[1]) for a in g.split())
        last = body[-1]
        end = ')' if '--' not in last else '\n    )'
        thm = [f'/-- The ported `{n}` equals its text before the port. -/', f'theorem {n}_eq {sig[1]} : {n} {args} = (do',
               *['  ' + b if b else b for b in body[:-1]], '  ' + last + end + ' := by']
        open(f'{out}/{n}.thm', 'w').write('\n'.join(thm))
        open(f'{out}/{n}.lean', 'w').write('\n'.join(['import PortEq', *top, *thm, '  port_eq', f'end {space}', '']))
    open(f'{out}/top', 'w').write('\n'.join(top)); open(f'{out}/space', 'w').write(space)

def collect(d, out, *names):
    read = lambda f: open(f'{d}/{f}').read()
    done = []
    for n in names:
        rc, text = int(read(n + '.rc')), read(n + '.out')
        if rc == 0 and 'SCRIPT\n' in text:
            script = re.split(r'SCRIPT\n', text)[1].strip().split('\n')
            joined = []   # Lean may break a long line of its own message
            for l in script:
                if re.match(r'(simp only|dsimp only|with_reducible)', l): joined.append(l.strip())
                else: joined[-1] += ' ' + l.strip()
            done.append(read(n + '.thm') + '\n' + '\n'.join('  ' + l for l in joined)); print(f'same {n}')
        elif rc == 124: print(f'open {n}: out of time')
        else:
            m = re.search(r'first difference.*', text, re.S)
            print(f'open {n}: ' + (m[0].strip() if m else text.strip()[:600]))
    if not done: return 1
    space = read('space')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, 'w').write('/- Written by ripsolve port.sh: ported handlers equal their text before the port. -/\n' + read('top') + '\n' + HELPERS + '\n\n' + '\n\n'.join(done) + f'\n\nend {space}\n')
    names_ok = [n + '_eq' for n in names if any(f'theorem {n}_eq ' in t for t in done)]
    open(f'{d}/check.lean', 'w').write(open(out).read() + '\n'.join(f'#print axioms {space}.{n}' for n in names_ok) + '\n')
    return 0 if len(done) == len(names) else 3

if __name__ == '__main__':
    if sys.argv[1] == '--collect': sys.exit(collect(*sys.argv[2:]))
    write(*sys.argv[1:])
