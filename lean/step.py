#!/usr/bin/python3 -I
"""lean/step.py FILE.lean OUT.lean [--more]: generate an op's ExitStepIff proof and one concrete state in which the op succeeds.
Run it through prove.sh, which sets LIB and Z3. FILE has `#read_handler K n op k := ...` and
`theorem T : ExitStepIff ... Enabled none (Writes Effect) := step_from K (by ripsolve)`.
`ok` means that Lean accepted all of OUT with the standard axioms and the hygiene audit; otherwise nothing is written."""
import atexit,re,shutil,subprocess,sys,os,tempfile,time
more='--more' in sys.argv; f,o=[os.path.abspath(a) for a in sys.argv[1:] if a!='--more']
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(R)
s=open(f).read(); t0=time.time(); b=os.path.basename(f)[:-5]
os.makedirs('.state/run',exist_ok=True)
D=tempfile.mkdtemp(prefix=f'{os.getpid()}-step-',dir=os.path.join(R,'.state/run')); atexit.register(shutil.rmtree,D,True)
def stop(kind,m): print(f'{kind} {T}: {m.strip()}\n{time.time()-t0:.0f}s, nothing written'); sys.exit(1)
def lean(name,text):
    a=f'{D}/{b}_{name}.lean'; open(a,'w').write(text)
    r=subprocess.run(['sh','lean/gen.sh',a],capture_output=True,text=True,env={**os.environ,'T':'300','N':'100000','W':'100000'}).stdout.rstrip().split('\n')
    return '\n'.join(r[:-1]),' rc=0 ' in r[-1] and r[-1].endswith('sorry=0')
def said(t,tag):
    m=re.search(tag+r'\s(.*?)(?=^\S+:\d+:\d+: |^\'|\Z)',t,re.S|re.M); return m and m[1].rstrip()
def errors(t): return '\n'.join(l[:300] for l in t[max(t.find('error'),0):].split('\n')[:12])
def need(p,x,what):
    m=re.search(p,x)
    if not m: print(f'invalid statement: {what}'); sys.exit(1)
    return m
T='?'; k,op=need(r'#read_handler (\S+) \d+ op (\d+)',s,'it needs `#read_handler NAME ACCOUNTS op N := DISPATCH`').groups()
i=s.find('theorem ',s.index('#read_handler')); T=need(r'^theorem (\S+)',s[i:],'no theorem after #read_handler')[1]; end=s.rindex('end ')
en,ef=need(r'\(fun _ _ _ => True\) (\S+) none \(Writes (\S+?)\)',s[i:],'the theorem must end in `(fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect)`').groups()
call=need(r'step_from\s+\S+\s+\(by ripsolve\)',s,'the proof must be `step_from NAME (by ripsolve)`')[0]
tool=lambda t:t.replace('import ','import Why\nimport ',1)
# one run for both: the statement, and the claim that no path succeeds, whose counterexample is the state
a,z=f'{D}/{b}.lean',f'{D}/{b}.out.lean'
goal=lambda p:f'theorem reach : True := open Ripsolve.Any.Follow in reach_from {k} ({p})\n'
open(a,'w').write(tool(s[:end])+goal('by ripsolve')+s[end:])
if os.path.exists(z): os.remove(z)
r=subprocess.run(['target/release/ripsolve','prove',a,z],capture_output=True,text=True,timeout=400,env={**os.environ,'RIPSOLVE_UNCHECKED':'1'}); out=r.stdout+r.stderr
if more and not re.match(rf'ok {re.escape(T)} ',out): print(out)
if 'in its order' in out: stop('false',said(lean('why',tool(s[:i])+f'open Ripsolve.Any.Follow in\n#writes {k} {en} {ef}\n'+s[end:])[0],'WHY') or out[:600])
if not os.path.exists(z): stop('invalid',out[:900])
mine,_,reach=out.partition(' reach'); at=lambda t:re.search(r'^\s*at (.*)$',t,re.M); m=at(mine)
if out.startswith('false') and m:
    t,_=lean('why',tool(s).replace(call,f'open Ripsolve.Any.Follow in why_from {k} [{m[1].strip()}]')); w=said(t,'WHY')
    if w and w.startswith('GAP'): stop('gap',w[4:])
    stop('false',w) if w else stop('gap','the counterexample could not be checked: '+errors(t))
if not out.startswith('ok'):
    l=mine.strip().split('\n')
    stop('gap',' … '.join([l[0].split(': ',1)[-1].rsplit('→',1)[-1][:300]]+[x.strip()[:200] for x in l[1:4] if x.startswith(' ')])+'\n  (--more shows the whole condition)')
m=at(reach)
if not m: stop('gap','the statement follows, but no state was found in which the op succeeds: '+reach[:400])
t1=time.time()
t,_=lean('state',tool(s[:i])+f'open Ripsolve.Any.Follow in\n#state {k} [{m[1].strip()}]\n'+s[end:]); st=said(t,'STATE')
if not st: stop('gap','the statement follows, but its state could not be written: '+errors(t))
g=open(z).read().replace('import Why\n','',1); g=g[:g.index('theorem reach : True')]+g[g.rindex('end '):]
g=re.sub(r'Regenerate: .*? -/',f'Regenerate: prove.sh PROJECT {os.path.basename(f)} -/',g,count=1); e=g.rindex('end ')
g=g[:e]+f'/-- One state that the op accepts, found by z3 from the tree. -/\ntheorem {T}_can : Can {op} {en} :=\n  {st.strip()}\n'+g[e:]
ns=re.search(r'^namespace (\S+)',g,re.M)[1]
t,ok=lean('final',g.replace('import ','import LeanSVM.Verify.Hygiene\nimport ',1)+''.join(f'\n#print axioms {ns}.{n}' for n in (T,T+'_can'))+f'\n#eval LeanSVM.Verify.Hygiene.auditNamespaces ["{ns}."]\n')
ax=dict(re.findall(r"'\S*?([^.\s']+)' depends on axioms:\s*\[(.*?)\]",t,re.S))
for n in (T,T+'_can'):
    if not ok or n not in ax or not {x.strip() for x in ax[n].split(',')}<={'propext','Classical.choice','Quot.sound'}: stop('gap',f'z3 agrees but Lean does not accept {n}: '+errors(t))
os.makedirs(os.path.dirname(o),exist_ok=True); open(o,'w').write(g)
print(f'ok {T}: {len(g.splitlines())-len(s.splitlines())} generated lines\n{time.time()-t0:.0f}s (Lean {time.time()-t1:.0f}s), checked by Lean: {o}')
