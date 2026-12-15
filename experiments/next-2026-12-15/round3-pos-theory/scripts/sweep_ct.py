"""Sweep (c,t) with L=f+E (and L variants for finalists) for n up to ~300.
Screening lb/ub for all; exactify candidates with lb <= best_lb+2.
EXACT labels only where lb=ub / cappedBB / CP-SAT OPTIMAL."""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import baseline_family, lb_ub, exact_alpha

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

for n in [96,120,144,192,240,300]:
    t0=time.time(); cand=[]
    for c in range(max(6,n//4), n-3):
        t=n-c-1
        if t<3: continue
        A,info = baseline_family(c,t)
        if len(A)!=n: continue
        lb,wit,ub,adj = lb_ub(A, trials=12)
        cand.append({"c":c,"t":t,"E":info["E"],"L":info["L"],"lb":lb,"ub":ub})
    cand.sort(key=lambda d:(d["lb"],d["ub"]))
    best_lb=cand[0]["lb"]
    print(f"\nn={n} screened={len(cand)} best_lb={best_lb} time={time.time()-t0:.1f}s")
    for d in cand[:12]:
        print("  screen",d)
    # exactify top by lb (<=best_lb+2)
    ex=[]
    for d in [x for x in cand if x["lb"]<=best_lb+2][:40]:
        A,info=baseline_family(d["c"],d["t"])
        r=exact_alpha(A,trials=16,node_cap=800000,cpsat_time=20)
        ex.append({**d,"exact_M":r["M"],"status":r["status"],"lb2":r.get("lb"),"ub2":r.get("ub")})
        print("  exact?",d["c"],d["t"],"E",d["E"],"L",d["L"],"->",r["M"],r["status"],r.get("lb"),r.get("ub"))
    with open(os.path.join(ROOT,"results",f"sweep_ct_n{n}.json"),"w") as fh:
        json.dump({"n":n,"screened":cand,"exactified":ex},fh,indent=1)
