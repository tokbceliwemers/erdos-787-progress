import os, hashlib
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
lines=[]
for dirpath,_,files in os.walk(ROOT):
    for f in sorted(files):
        if f=="SHA256SUMS.txt": continue
        p=os.path.join(dirpath,f); rel=os.path.relpath(p,ROOT).replace("\\","/")
        h=hashlib.sha256(open(p,"rb").read()).hexdigest()
        lines.append(f"{h}  {rel}")
open(os.path.join(ROOT,"SHA256SUMS.txt"),"w").write("\n".join(sorted(lines,key=lambda s:s.split("  ",1)[1]))+"\n")
print(len(lines),"files hashed")
