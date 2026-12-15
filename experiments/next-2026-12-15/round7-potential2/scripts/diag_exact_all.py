import sys, os, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import dyadicJ

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R6=os.path.join(ROOT,"..","round6-cellcharge","instances")

def analyse(name,A,timelimit):
    A=sorted(set(int(x) for x in A)); n=len(A)
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A)
    best=max(desc,asc,key=len)
    t0=time.time()
    ls=local_search_independent(A,adj,rng_seed=7,restarts=8) if n<=700 else []
    if len(ls)>len(best): best=ls
    ub,_=clique_cover_greedy(A,adj,order=list(range(n-1,-1,-1)))
    ex=exact_alpha_cpsat(A,timelimit_sec=timelimit,hint_values=best)
    # verify witness
    witok=None
    if ex["witness"]:
        verify_independent(A,ex["witness"]); witok=True
    rec={"name":name,"n":n,"maxA":A[-1],"edges":len(edges),"davg":2*len(edges)/n if n else 0,
         "k_desc":len(desc),"asc":len(asc),"local_search":len(ls),"best_lb":len(best),
         "clique_cover_ub_greedy":ub,"cpsat_status":ex["status"],"cpsat_alpha":ex["alpha"],
         "cpsat_bound":ex["bound"],"witness_verified":witok,"time_sec":round(time.time()-t0,2),
         "alpha_over_sqrtn": (ex["alpha"]/math.sqrt(n) if ex["alpha"] else None),
         "alpha_over_n": (ex["alpha"]/n if ex["alpha"] else None)}
    print(f"{name} n={n} edges={len(edges)} desc={len(desc)} asc={len(asc)} ls={len(ls)} cliqueUB={ub} CP={ex['status']} alpha={ex['alpha']} bound={ex['bound']} ratio_sqrt={rec['alpha_over_sqrtn']}")
    # save witness if optimal/feasible for small instances
    if ex["witness"] and n<=1500:
        json.dump({"A":A,"witness_independent":ex["witness"],"alpha":ex["alpha"],"name":name},
                  open(os.path.join(ROOT,"instances",f"alpha_witness_{name}.json"),"w"),indent=1)
    return rec

out=[]
files=[("layered_single_s30",90),("layered_single_s40",90),
       ("layered_depth1multi_t20",90),("layered_depth1multi_t30",60),
       ("layered_depth2_t16",60)]
for name,tl in files:
    data=json.load(open(os.path.join(R6,f"{name}.json")))
    out.append(analyse(name,data["A"],tl))
json.dump(out,open(os.path.join(ROOT,"results","diag_exact_all.json"),"w"),indent=1)
print("done")
