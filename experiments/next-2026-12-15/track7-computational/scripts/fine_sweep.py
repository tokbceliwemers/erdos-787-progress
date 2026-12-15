"""Phase-2 fine structured sweep (motivated by POS n=21 host found by annealing:
[1..14] U evens(16..26) U {42}, M=6 -- endpoint 42 was NOT in the coarse phase-1
endpoint grid {..,40,44,48,..}). Exhaustive over ALL endpoints L in range.
If a host improves on search_results.py best (strictly smaller alpha, or equal
alpha with more edges), results/search_results.json best and instances/ are updated
and the improvement is logged in results/fine_sweep.json. All alpha exact B&B."""
import sys, os, json, time, hashlib
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb, edge_count
base=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
def sha(o): return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()
S=json.load(open(os.path.join(base,"results","search_results.json")))
improvements=[]; t0=time.time(); evals=0

def consider(uname,A,family):
    global evals
    A=sorted(set(A)); n=len(A)
    if not (8<=n<=24): return
    if uname=="POS64" and not (1<=A[0] and A[-1]<=64): return
    if uname=="SYM32" and not (-32<=A[0] and A[-1]<=32): return
    a,w=exact_alpha_bb(A); e=edge_count(A); evals+=1
    cur=S["universes"][uname]["per_n"][str(n)]["best"]
    if a<cur["alpha"] or (a==cur["alpha"] and e>cur["edges"]):
        rec={"host":A,"alpha":a,"witness":sorted(w),"edges":e,"method":f"fine-sweep-{family}"}
        S["universes"][uname]["per_n"][str(n)]["best"]=rec
        improvements.append({"universe":uname,"n":n,"old_alpha":cur["alpha"],"old_edges":cur["edges"],"new":rec})
        print(f"IMPROVE {uname} n={n} alpha {cur['alpha']}->{a} edges {e} via {family} A={A}",flush=True)
        inst={"universe":uname,"U_min":1 if uname=="POS64" else -32,"U_max":64 if uname=="POS64" else 32,"n":n,"A":A,"M_alpha_exact_BB":a,"witness_B":sorted(w),"edges":e,"method":rec["method"]}
        inst["sha256"]=sha({k:v for k,v in inst.items() if k!="sha256"})
        json.dump(inst,open(os.path.join(base,"instances",f"best_{uname}_n{n:02d}.json"),"w"),indent=2)

# POS fine: core [1..c], outer step s (s=1 or 2) t terms, endpoint L arbitrary, optional second endpoint L2=L+2
for c in range(4,22):
    for s in (1,2):
        for t in range(0,14):
            core=list(range(1,c+1))+[c+i*s for i in range(1,t+1)]
            if len(set(core))!=len(core) or max(core)>64: continue
            consider("POS64",core,"core+outer-noendpoint")
            for L in range(max(core)+1,65):
                consider("POS64",core+[L],"core+outer+endpoint")
print(f"POS fine done evals={evals} elapsed={time.time()-t0:.1f}s improvements={len(improvements)}",flush=True)

# SYM fine: core [-c..c], outer step s t pairs, endpoint pair +-L or single, optional hole +-d
for c in range(3,14):
    for s in (1,2):
        for t in range(0,9):
            core=set(range(-c,c+1))
            for i in range(1,t+1): core.add(c+i*s); core.add(-(c+i*s))
            if max(core)>32: continue
            consider("SYM32",sorted(core),"core+outer-noendpoint")
            for d in range(1,c+1):
                consider("SYM32",sorted(core-{d,-d}),"core+outer+hole")
            for L in range(max(core)+1,33):
                consider("SYM32",sorted(core|{L,-L}),"core+outer+endpointpair")
                consider("SYM32",sorted(core|{L}),"core+outer+endpoint-single+")
                consider("SYM32",sorted(core|{-L}),"core+outer+endpoint-single-")
print(f"ALL fine done evals={evals} elapsed={time.time()-t0:.1f}s improvements={len(improvements)}",flush=True)
json.dump(S,open(os.path.join(base,"results","search_results.json"),"w"),indent=2)
json.dump({"improvements":improvements,"evals":evals,"elapsed_sec":time.time()-t0},open(os.path.join(base,"results","fine_sweep.json"),"w"),indent=2)
