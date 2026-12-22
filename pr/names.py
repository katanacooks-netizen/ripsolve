import re,glob,os
def names(f):
    ns=[];out=[]
    for l in re.sub(r'(?s)/-.*?-/',lambda m:'\n'*m[0].count('\n'),open(f).read()).split('\n'):
        m=re.match(r'namespace (\S+)',l)
        if m: ns.append(('n',m[1])); continue
        m=re.match(r'(?:noncomputable )?section\b',l)
        if m: ns.append(('s','')); continue
        if re.match(r'end\b',l) and ns: ns.pop(); continue
        m=re.match(r'\s*(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable )*)(theorem|def|abbrev|structure|inductive|instance|lemma) ([^\s:({\[]+)',l)
        if m and 'private' not in m[1]:
            n=m[3]; out.append(n[7:] if n.startswith('_root_.') else '.'.join([x for k,x in ns if k=='n']+[n]))
    return out
import sys; S=sys.argv[1].rstrip('/')+'/'    # a source copy of percolator-lean
mine={f[3:] for f in glob.glob('pr/Percolator/**/*.lean',recursive=True)}
up={}
for f in glob.glob(S+'Percolator/**/*.lean',recursive=True):
    if f[len(S):] in mine: continue
    for n in names(f): up.setdefault(n,f[len(S):])
L=glob.glob('/home/ubuntu/build-tree/bc2a0c6/src/.lake/packages/lean-svm/LeanSVM/**/*.lean',recursive=True)
for f in L:
    for n in names(f): up.setdefault(n,'lean-svm')
seen={}; k=0
for f in sorted(mine):
    for n in names('pr/'+f):
        k+=1
        if n in up: print('CLASH',n,f,up[n])
        if n in seen: print('TWICE',n)
        seen[n]=f
print(k,'names checked against',len(up))
