import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import cex_family
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out=[]
for a in [16,20,30,40,60,80]:
    A=cex_family(a); A=sorted(set(A))
    bs=bands(A); ts=[b["t"] for b in bs]
    asc=greedy_asc(A); desc=greedy_desc(A)
    ex=exact_alpha_cpsat(A,timelimit_sec=120,hint_values=max(asc,desc,key=len))
    if ex["witness"]: verify_independent(A,ex["witness"])
    alpha=ex["alpha"]
    r={"a":a,"n":len(A),"t":ts,"alpha":alpha,"status":ex["status"],"bound":ex["bound"],
       "max_t_over_alpha":max(ts)/alpha if alpha else None,"asc":len(asc),"desc":len(desc)}
    print(f"a={a} n={len(A)} t={ts} alpha={alpha}({ex['status']}) max_t/alpha={r['max_t_over_alpha']}",flush=True)
    out.append(r)
json.dump(out,open(os.path.join(ROOT,"results","cex_band_ratio.json"),"w"),indent=1)
