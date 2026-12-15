import sys, os, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import dyadicJ, step_stats

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R6=os.path.join(ROOT,"..","round6-cellcharge","instances")

def analyse(name, A, timelimit=60):
    A=sorted(set(int(x) for x in A))
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A)
    ls=local_search_independent(A,adj,rng_seed=7,restarts=12)
    best_lb=max([desc,asc,ls],key=len)
    # clique cover upper bounds with few orders
    ubs=[]
    for order_name,order in [("asc",list(range(len(A)))),("desc",list(range(len(A)-1,-1,-1)))]:
        nb,blocks=clique_cover_greedy(A,adj,order=order)
        ubs.append((nb,order_name))
    ub=min(ubs)
    cw=caro_wei(adj); tur=turan_lb(len(A),len(edges))
    degs=[len(x) for x in adj]
    print(f"{name}: n={len(A)} edges={len(edges)} davg={2*len(edges)/len(A):.2f} dmax={max(degs)} k_desc={len(desc)} asc={len(asc)} local={len(ls)} caro={cw:.1f} turan={tur:.1f} cliqueUB={ub}")
    t0=time.time()
    ex=exact_alpha_cpsat(A,timelimit_sec=timelimit,hint_values=best_lb)
    print(f"  CP-SAT {ex['status']} alpha={ex['alpha']} bound={ex['bound']} time={time.time()-t0:.1f}s")
    if ex["witness"]:
        verify_independent(A,ex["witness"])
    return {"name":name,"n":len(A),"edges":len(edges),"davg":2*len(edges)/len(A),"dmax":max(degs),
            "deg_hist":dict(sorted(__import__('collections').Counter(degs).items())),
            "k_desc":len(desc),"asc":len(asc),"local_search":len(ls),
            "caro_wei_lb":cw,"turan_lb":tur,"clique_cover_ub_greedy":ub[0],
            "cpsat_status":ex["status"],"cpsat_alpha":ex["alpha"],"cpsat_bound":ex["bound"],
            "cpsat_witness_size":len(ex["witness"]) if ex["witness"] else None,
            "maxA":A[-1],"sqrt_n":math.sqrt(len(A))}

out=[]
# dyadic comparators near n=268: exact formula known, also compute cpsat small case sanity
for (c,J) in [(40,11),(44,11),(32,9)]:
    A=dyadicJ(c,J)  # note dyadicJ in cell_lib: c params...
    # formula M=c/4+J+2 requires c divisible by4
    rec=analyse(f"dyadic_c{c}_J{J}",A,timelimit=30)
    rec["dyadic_formula_M"]=c//4+J+2
    out.append(rec)

for fname,label in [("layered_single_s20.json","layered_single_s20")]:
    data=json.load(open(os.path.join(R6,fname)))
    A=data["A"]
    rec=analyse(label,A,timelimit=120)
    out.append(rec)

json.dump(out,open(os.path.join(ROOT,"results","diag1_exact.json"),"w"),indent=1)
print(json.dumps(out,indent=1)[:4000])
