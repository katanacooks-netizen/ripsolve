#!/usr/bin/python3 -I
"""lean/step.py FILE.lean OUT.lean [--more]: generate an op's ExitStepIff proof and one concrete state in which the op succeeds.
Run it through prove.sh, which sets LIB and Z3. FILE has `#read_handler K n op k := ...` and
`theorem T : ExitStepIff ... Enabled none (Writes Effect) := step_from K (by ripsolve)`, or several such pairs: each is proved and reported.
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
def checked(g,names):
    """The errors, and the file: an operation with many paths is long work for Lean, so if that is the only trouble the file asks for more."""
    e=errors_in(g,names)
    if e and 'maximum number of heartbeats' in e:
        g=re.sub(r'^(namespace \S+\n)',r'\1set_option maxHeartbeats 2000000 -- operations with many paths\n',g,count=1,flags=re.M); e=errors_in(g,names)
    return e,g
def errors_in(g,names):
    """Lean accepts the whole file: standard axioms only, hygiene audit clean. Returns the errors."""
    ns=re.search(r'^namespace (\S+)',g,re.M)[1]
    t,ok=lean('final',g.replace('import ','import LeanSVM.Verify.Hygiene\nimport ',1)+''.join(f'\n#print axioms {ns}.{n}' for n in names)+f'\n#eval LeanSVM.Verify.Hygiene.auditNamespaces ["{ns}."]\n')
    ax=dict(re.findall(r"'\S*?([^.\s']+)' depends on axioms:\s*\[(.*?)\]",t,re.S))
    for n in names:
        if not ok or n not in ax or not {x.strip() for x in ax[n].split(',')}<={'propext','Classical.choice','Quot.sound'}: return f'z3 agrees but Lean does not accept {n}: '+errors(t)
# cases of one operation: a line must say that they leave no transaction out
COVERS=re.compile(r'^(?:/--(?:(?!-/).)*-/\s*)?theorem (\S+) : Covers \[(.*?)\] := by cover_cases\n',re.S|re.M)
if 'CaseStepIff' in s and not os.environ.get('RIPSOLVE_COVERED'):
    T='covers'; mine={}
    for n,op,k in re.findall(r'^#read_handler \S+ (\d+) op (\d+) case (\S+)',s,re.M): mine.setdefault(op,set()).add((n,k))
    said_=[{(n,k.split('.')[-1]) for n,k in re.findall(r'⟨(\d+), (\S+?)⟩',m[2])} for m in COVERS.finditer(s)]
    for op,ks in mine.items():
        if {(n,k.split('.')[-1]) for n,k in ks} not in said_: stop('gap',f'not covered: op {op} needs `theorem NAME : Covers ['+', '.join(f'⟨{n}, {k}⟩' for n,k in sorted(ks))+'] := by cover_cases`, with exactly the cases that this file proves')
    t,ok=lean('covers',re.sub(r'^(?:/--(?:(?!-/).)*-/\s*)?#read_handler.*?step_from\s+\S+\s+\(by ripsolve\)','',s,flags=re.S|re.M))
    if not ok: stop('gap','not covered: '+(t[t.index('the cases do not'):] if 'the cases do not' in t else errors(t)))
    os.environ['RIPSOLVE_COVERED']='1'
# several operations in one file: each alone with the definitions of all, side by side, then the whole file once
parts=[m.span() for m in re.finditer(r'^#read_handler.*?step_from\s+\S+\s+\(by ripsolve\)',s,re.S|re.M)]
if len(parts)<s.count('#read_handler'): print('invalid statement: every #read_handler needs its own theorem that ends in `step_from NAME (by ripsolve)`'); sys.exit(1)
if len(parts)>1:
    def one(i):
        d=f'{D}/{i}'; os.makedirs(d); t=s
        for j,(x,y) in reversed(list(enumerate(parts))):
            if j!=i: t=t[:x]+t[y:]
        t=COVERS.sub('',t)
        open(f'{d}/{b}.lean','w').write(t)
        r=subprocess.run([os.path.abspath(__file__),f'{d}/{b}.lean',f'{d}/out.lean']+['--more']*more,capture_output=True,text=True)
        return r.returncode,r.stdout+r.stderr,d
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(4) as pool: rs=list(pool.map(one,range(len(parts))))
    for rc,out,_ in rs: print('\n'.join(l for l in out.rstrip().split('\n') if more or not re.match(r'\d+s[ ,]',l)))
    if any(rc for rc,_,_ in rs): print(f'{time.time()-t0:.0f}s, nothing written'); sys.exit(1)
    g,names=s,[]
    for (x,y),(_,_,d) in reversed(list(zip(parts,rs))):
        q=open(f'{d}/out.lean').read(); t=open(f'{d}/{b}.lean').read(); rest=t[t.index('(by ripsolve)')+13:t.rindex('end ')]
        if rest.strip(): q='\n'.join(q.rsplit(rest,1))  # what follows the operation in FILE is already in g
        g=g[:x]+q[q.index('#read_handler'):q.rindex('end ')].rstrip()+g[y:]
        names+=re.findall(r'^theorem (\S+)',q[q.index('#read_handler'):],re.M)
    g=f'/- Generated by ripsolve (https://github.com/aeyakovenko/ripsolve); do not edit; review the statements only.\n   Regenerate: prove.sh PROJECT {os.path.basename(f)} -/\n'+g
    e,g=checked(g,names)
    if e: print(f'gap: each operation is proved, but not the whole file: {e}\nnothing written'); sys.exit(1)
    os.makedirs(os.path.dirname(o),exist_ok=True); open(o,'w').write(g)
    print(f'{time.time()-t0:.0f}s, checked by Lean: {o}'); sys.exit(0)
T='?'; k,op=need(r'#read_handler (\S+) \d+ op (\d+)',s,'it needs `#read_handler NAME ACCOUNTS op N := DISPATCH`').groups()
kase=(re.search(r'#read_handler \S+ \d+ op \d+ case (\S+)',s) or [None,None])[1]
i=s.find('theorem ',s.index('#read_handler')); T=need(r'^theorem (\S+)',s[i:],'no theorem after #read_handler')[1]; end=s.rindex('end ')
en,ef,ef2=need((rf'CaseStepIff .*?\.distinct\)\s+{re.escape(kase)}\s+(\S+)\s+' if kase else r'\(fun _ _ _ => True\)\s+(\S+)\s+none\s+')+r'\((?:Writes (\S+?)|WritesPays (\S+) \S+?)\)',s[i:],'the theorem must end in `(fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect)`, or `(WritesPays Effect Payments)`').groups(); ef=ef or ef2
can=f'CanCase {op} {kase}' if kase else f'Can {op}'
call=need(r'step_from\s+\S+\s+\(by ripsolve\)',s,'the proof must be `step_from NAME (by ripsolve)`')[0]
tool=lambda t:t.replace('import ','import Why\nimport ',1)
# one run for both: the statement, and the claim that no path succeeds, whose counterexample is the state
a,z=f'{D}/{b}.lean',f'{D}/{b}.out.lean'
goal=lambda p:f'theorem reach : True := open Ripsolve.Any.Follow in reach_from {k} ({p})\n'
open(a,'w').write(tool(s[:end])+goal('by ripsolve')+s[end:])
if os.path.exists(z): os.remove(z)
r=subprocess.run(['target/release/ripsolve','prove',a,z],capture_output=True,text=True,timeout=400,env={**os.environ,'RIPSOLVE_UNCHECKED':'1'}); out=r.stdout+r.stderr
if more and not re.match(rf'ok {re.escape(T)} ',out): print(out)
if 'in its order' in out: stop('gap',said(lean('why',tool(s[:i])+f'open Ripsolve.Any.Follow in\n#writes {k} {en} {ef}\n'+s[end:])[0],'WHY') or out[:600])
if 'no rejection lemma: ' in out: stop('gap','no rejection lemma: '+out.split('no rejection lemma: ',1)[1].split('\n')[0][:400])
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
g=g[:e]+f'/-- One state that the op accepts, found by z3 from the tree. -/\ntheorem {T}_can : {can} {en} :=\n  {st.strip()}\n'+g[e:]
e,g=checked(g,(T,T+'_can'))
if e: stop('gap',e)
os.makedirs(os.path.dirname(o),exist_ok=True); open(o,'w').write(g)
print(f'ok {T}: {len(g.splitlines())-len(s.splitlines())} generated lines\n{time.time()-t0:.0f}s (Lean {time.time()-t1:.0f}s), checked by Lean: {o}')
