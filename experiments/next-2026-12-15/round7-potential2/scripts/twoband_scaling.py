import sys, os, json, math, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def analyse(name,A,tl=90):
    A=sorted(set(A)); n=len(A)
    bs=bands(A); ts=[b["t"] for b in bs]
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A); best=max(desc,asc,key=len)
    # local search for n<=1600
    ls=[]
    if n<=1600:
        ls=local_search_independent(A,adj,rng_seed=5,restarts=6)
        if len(ls)>len(best): best=ls
    ub,_=clique_cover_greedy(A,adj,order=list(range(n-1,-1,-1)))
    ex=exact_alpha_cpsat(A,timelimit_sec=tl,hint_values=best)
    alpha=ex["alpha"]; bound=ex["bound"]
    if ex["witness"]: verify_independent(A,ex["witness"])
    # rigorous ratio interval: alpha in [LB, UB_CP], also greedy clique ub
    lb=len(best); ub_all=min([ub]+([int(bound)] if bound else []))
    r={"name":name,"n":n,"t_bands":ts,"lb":lb,"asc":len(asc),"desc":len(desc),"local":len(ls),
       "clique_ub_greedy":ub,"cpsat_status":ex["status"],"cpsat_alpha":alpha,"cpsat_bound":bound,
       "max_t_over_alpha_interval":[max(ts)/ub_all, max(ts)/lb] if lb else None}
    print(f"{name} n={n} bands={ts} lb={lb} cliqueUB={ub} CP={ex['status']} alpha={alpha} bound={bound} ratio_interval={r['max_t_over_alpha_interval']}",flush=True)
    return r

out=[]
# reproduce Zrand20/50 at L800 exactly as twoband_scan
rng=random.Random(11)
for t1 in [20,50,100]:
    Z=sorted(rng.sample(range(401,801),t1)); X=list(range(201,401))
    A=sorted(set(Z)|set(X))
    if t1 in (20,50):
        json.dump({"A":A,"Z":Z,"X":X,"L":800},open(os.path.join(ROOT,"instances",f"twoband_Zrand{t1}_L800.json"),"w"),indent=1)
    out.append(analyse(f"Zrand{t1}_L800_repro",A,tl=120))
# scaling random Z
for L,t1,seed in [(2000,32,21),(2000,50,22),(4000,50,23),(4000,100,24)]:
    rng=random.Random(seed); Z=sorted(rng.sample(range(L//2+1,L+1),t1)); X=list(range(L//4+1,L//2+1))
    # ensure max Z = L? add L to avoid band shift issues? keep as is but record max
    A=sorted(set(Z)|set(X))
    out.append(analyse(f"Zrand{t1}_L{L}_seed{seed}",A,tl=90))
json.dump(out,open(os.path.join(ROOT,"results","twoband_scaling.json"),"w"),indent=1)
