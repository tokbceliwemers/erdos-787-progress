"""Add primitive representative A/d (d=gcd of elements) to each best instance.
Scaling by nonzero d preserves M(A) and edge count exactly (x+y in A iff dx+dy in dA
for the scaled host). Primitive form removes trivial scaling replicas before
structure mining (runs/AP metrics are scale-sensitive and must not be artefacts)."""
import sys, os, json, math, hashlib
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb
base=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
def sha(o): return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()
for fn in sorted(os.listdir(os.path.join(base,"instances"))):
    if not fn.startswith("best_"): continue
    p=os.path.join(base,"instances",fn); inst=json.load(open(p)); A=inst["A"]
    g=0
    for v in A: g=math.gcd(g,abs(v))
    prim=[v//g for v in A] if g>1 else list(A)
    a_prim,w=exact_alpha_bb(prim)
    assert a_prim==inst["M_alpha_exact_BB"], (fn,a_prim,inst["M_alpha_exact_BB"])
    inst["scale_factor_d"]=g; inst["primitive_A"]=prim; inst["primitive_alpha_verified"]=a_prim
    inst["sha256"]=sha({k:v for k,v in inst.items() if k!="sha256"})
    json.dump(inst,open(p,"w"),indent=2)
    print(fn,"d=",g,"prim=",prim)
print("done")
