import os, hashlib
base=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
lines=[]
if os.path.exists(os.path.join(base,"COMPUTATIONAL.md")):
    h=hashlib.sha256(open(os.path.join(base,"COMPUTATIONAL.md"),"rb").read()).hexdigest()
    lines.append(f"{h}  COMPUTATIONAL.md")
for sub in ("scripts","results","instances","records"):
    d=os.path.join(base,sub)
    if not os.path.isdir(d): continue
    for fn in sorted(os.listdir(d)):
        p=os.path.join(d,fn)
        if os.path.isfile(p):
            h=hashlib.sha256(open(p,"rb").read()).hexdigest()
            lines.append(f"{h}  {sub}/{fn}")
open(os.path.join(base,"SHA256SUMS.txt"),"w").write("\n".join(lines)+"\n")
print("\n".join(lines))
