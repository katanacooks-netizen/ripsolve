#!/usr/bin/python3 -I
"""closure.py OUTDIR MODULE..: copy the .olean import closure from a built tree (read only) into OUTDIR.
Files equal to one in lean-lib/ are hard links to it."""
import re,os,sys,shutil,filecmp
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/'; OUT=ROOT+sys.argv[1]
T='/home/ubuntu/build-tree/bc2a0c6/src'; L=T+'/.lake/packages/lean-svm'
def src(m):
    for r in (T,L):
        p=f"{r}/{m.replace('.','/')}.lean"
        if os.path.exists(p): return r,p
def put(f,d):
    o=ROOT+'lean-lib'+f.split('/lib/lean',1)[1]
    if os.path.exists(d): os.remove(d)
    if o!=d and os.path.exists(o) and filecmp.cmp(o,f,False): os.link(o,d)
    else: shutil.copyfile(f,d)
    assert filecmp.cmp(f,d,False), d+' changed while copying'
seen={};todo=sys.argv[2:]
while todo:
    m=todo.pop()
    if m in seen: continue
    s=src(m)
    if not s: seen[m]=None; continue
    seen[m]=s
    for l in open(s[1],errors='replace'):
        x=re.match(r'\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.]+)',l)
        if x: todo.append(x[1])
tot=0;miss=[]
for m,s in seen.items():
    if not s: miss.append(m); continue
    b=f"{s[0]}/.lake/build/lib/lean/{m.replace('.','/')}"
    fs=[b+e for e in ('.olean','.olean.private','.olean.server','.ir','.ir.sig') if os.path.exists(b+e)]
    if not fs: miss.append(m+' NO OLEAN')
    for f in fs:
        d=OUT+f.split('/lib/lean',1)[1]; os.makedirs(os.path.dirname(d),exist_ok=True); put(f,d)
    tot+=sum(os.path.getsize(f) for f in fs)
print(len(seen),tot/1e6,'MB',miss[:20])
