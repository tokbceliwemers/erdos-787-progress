"""L sweep at n=96,144,200 for c near (c,t) optimum, L in (E,4n].
Screen lb/ub; exactify lb<=best+1. Determines whether L=f+E is optimal
and whether larger L (width relaxation) helps within single-endpoint family."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import baseline_family, lb_ub, exact_alpha
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out={}
for n,copt in [(96,63),(144,95),(200,133)]:
    cand=[]
    for c in range(copt-8,copt+9):
        t=n-c-1
        if t<3: continue
        f=c+1 if (c+1)%2==0 else c+2; E=f+2*(t-1)
        for L in range(E+1,4*n+1):
            A=sorted(set(list(range(1,c+1))+[f+2*i for i in range(t)]+[L]))
            if len(A)!=n: continue
            lb,wit,ub,adj=lb_ub(A,trials=8)
            cand.append({"c":c,"t":t,"E":E,"L":L,"lb":lb,"ub":ub,"A":A,"fE":f+E})
    cand.sort(key=lambda d:(d["lb"],d["ub"]))
    best_lb=cand[0]["lb"]
    ex=[]
    for d in [x for x in cand if x["lb"]<=best_lb+1][:30]:
        r=exact_alpha(d["A"],trials=14,node_cap=1000000,cpsat_time=15)
        ex.append({"c":d["c"],"t":d["t"],"E":d["E"],"L":d["L"],"f+E":d["fE"],"exact_M":r["M"],"status":r["status"]})
    best_ex=min([e for e in ex if e["exact_M"] is not None],key=lambda e:e["exact_M"],default=None)
    # L values attaining best_lb in screening
    optL=sorted(set(d["L"]-d["fE"] for d in cand if d["lb"]==best_lb))
    rec={"n":n,"num_candidates":len(cand),"best_lb":best_lb,"best_exact_among_exactified":best_ex,
         "exactified":ex,"L_minus_(f+E)_for_screen_best":optL[:20],
         "subfamily_proved_optimum": bool(best_ex and best_lb+2>best_ex["exact_M"])}
    out[str(n)]=rec
    print(f"n={n} cand={len(cand)} best_lb={best_lb} best_exact={best_ex} proved={rec['subfamily_proved_optimum']}")
    print("  L-(f+E) at screen best:",optL[:20])
with open(os.path.join(ROOT,"results","l_sweep_large.json"),"w") as fh: json.dump(out,fh,indent=1)
