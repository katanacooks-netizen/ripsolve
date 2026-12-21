#!/usr/bin/python3 -I
"""Copy the .olean import closure of the given modules from a built tree (read only) into lean-lib/."""
import re,os,sys,shutil
OUT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/lean-lib'
T='/home/ubuntu/build-tree/bc2a0c6/src'; L=T+'/.lake/packages/lean-svm'
def src(m):
    for r in (T,L):
        p=f"{r}/{m.replace('.','/')}.lean"
        if os.path.exists(p): return r,p
seen={};todo=sys.argv[1:]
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
    fs=[b+e for e in ('.olean','.olean.private','.olean.server','.ir') if os.path.exists(b+e)]
    if not fs: miss.append(m+' NO OLEAN')
    for f in fs:
        d=OUT+f.split('/lib/lean',1)[1]; os.makedirs(os.path.dirname(d),exist_ok=True); shutil.copyfile(f,d)
    tot+=sum(os.path.getsize(f) for f in fs)
print(len(seen),tot/1e6,'MB',miss[:20])
