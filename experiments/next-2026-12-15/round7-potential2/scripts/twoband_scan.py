import sys, os, json, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def analyse(name,A):
    A=sorted(set(A)); n=len(A)
    bs=bands(A); ts=[b["t"] for b in bs]
    asc=greedy_asc(A); desc=greedy_desc(A)
    ex=exact_alpha_cpsat(A,timelimit_sec=60,hint_values=max(asc,desc,key=len))
    alpha=ex["alpha"]
    if ex["witness"]: verify_independent(A,ex["witness"])
    r={"name":name,"n":n,"t_bands":ts,"alpha":alpha,"status":ex["status"],"bound":ex["bound"],
       "max_t_over_alpha":max(ts)/alpha if alpha else None,"alpha_over_sqrtn":alpha/math.sqrt(n) if alpha else None}
    print(f"{name} n={n} bands={ts} alpha={alpha}({ex['status']}) max_t/alpha={r['max_t_over_alpha']}",flush=True)
    return r

out=[]
L=800
for d in [1,2,3,4,6,8,12,16,24]:
    Z=list(range(L//2+1,L+1,d))
    X=list(range(L//4+1,L//2+1))
    out.append(analyse(f"two_fullX_Zstep{d}",sorted(set(Z)|set(X))))
for d1 in [3,6,12]:
    for e in [2,3,4]:
        Z=list(range(L//2+1,L+1,d1)); X=list(range(L//4+1,L//2+1,e))
        out.append(analyse(f"two_Xstep{e}_Zstep{d1}",sorted(set(Z)|set(X))))
# Z sparse extremes / clustered
for name,Z in [
    ("Z_extremes",[L//2+1,L]),
    ("Z_midcluster",list(range(3*L//4,3*L//4+50))),
    ("Z_topcluster",list(range(L-49,L+1))),
    ("Z_botcluster",list(range(L//2+1,L//2+51))),
]:
    X=list(range(L//4+1,L//2+1)); out.append(analyse(f"two_fullX_{name}",sorted(set(Z)|set(X))))
# Z random subsets
rng=random.Random(11)
for t1 in [20,50,100]:
    Z=sorted(rng.sample(range(L//2+1,L+1),t1)); X=list(range(L//4+1,L//2+1))
    out.append(analyse(f"two_fullX_Zrand{t1}",sorted(set(Z)|set(X))))
# three bands: Z1 full step d, X full, Y full in (L/8,L/4]
for d in [2,4,8]:
    A=sorted(set(list(range(L//2+1,L+1,d)))|set(range(L//4+1,L//2+1))|set(range(L//8+1,L//4+1)))
    out.append(analyse(f"three_full_d{d}",A))
json.dump(out,open(os.path.join(ROOT,"results","twoband_scan.json"),"w"),indent=1)
print("max ratio",max((r["max_t_over_alpha"],r["name"]) for r in out if r["max_t_over_alpha"]))
