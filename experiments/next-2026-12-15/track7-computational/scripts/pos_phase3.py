"""Phase 3 (targeted POS): try to beat POS best for n=16..24 (alpha 6/7).
(a) two-endpoint fine sweep: [1..c] + evens/step + {L1,L2}, all L1<L2<=64.
(b) longer annealing seeded from current best and from n=21 pattern host.
Updates search_results.json/instances on improvement; logs to results/pos_phase3.json."""
import sys, os, json, time, hashlib, itertools
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb, edge_count
from heuristic import anneal
base=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
def sha(o): return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()
S=json.load(open(os.path.join(base,"results","search_results.json"))); t0=time.time(); evals=0; imps=[]
def consider(A,family):
    global evals
    A=sorted(set(A)); n=len(A)
    if not (8<=n<=24 and A[0]>=1 and A[-1]<=64): return
    a,w=exact_alpha_bb(A); e=edge_count(A); evals+=1
    cur=S["universes"]["POS64"]["per_n"][str(n)]["best"]
    if a<cur["alpha"] or (a==cur["alpha"] and e>cur["edges"]):
        rec={"host":A,"alpha":a,"witness":sorted(w),"edges":e,"method":f"pos-phase3-{family}"}
        S["universes"]["POS64"]["per_n"][str(n)]["best"]=rec; imps.append({"n":n,"old":cur["alpha"],"new":rec})
        print(f"IMPROVE pos n={n} {cur['alpha']}->{a} edges{e} {family} A={A}",flush=True)
        inst={"universe":"POS64","U_min":1,"U_max":64,"n":n,"A":A,"M_alpha_exact_BB":a,"witness_B":sorted(w),"edges":e,"method":rec["method"]}
        inst["sha256"]=sha({k:v for k,v in inst.items() if k!="sha256"})
        json.dump(inst,open(os.path.join(base,"instances",f"best_POS64_n{n:02d}.json"),"w"),indent=2)

# (a) two endpoints
for c in range(8,20):
    for s in (1,2):
        for t in range(0,14):
            core=list(range(1,c+1))+[c+i*s for i in range(1,t+1)]
            if len(set(core))!=len(core) or max(core)>60: continue
            if not (14<=len(core)<=22): continue
            for L1,L2 in itertools.combinations(range(max(core)+1,65),2):
                consider(core+[L1,L2],"two-endpoint")
print(f"two-endpoint done evals={evals} elapsed={time.time()-t0:.1f}s imps={len(imps)}",flush=True)

# (b) longer annealing for n where alpha>=6, seeds: best, random (2 seeds)
for n in (16,22,23,24,11,12):
    best=S["universes"]["POS64"]["per_n"][str(n)]["best"]
    for label,init,seed,secs in [("best-seed",best["host"],777+n,12),("random",None,888+n,12)]:
        r=anneal(list(range(1,65)),n,seed=seed,seconds=secs,init=init,T0=20.0 if label=="random" else 8.0)
        consider(r["host"],f"anneal-{label}-seed{seed}")
        print(f" anneal pos n={n} {label}: alpha={r['alpha']} host={r['host']}",flush=True)
    json.dump(S,open(os.path.join(base,"results","search_results.json"),"w"),indent=2)
json.dump({"improvements":imps,"evals":evals,"elapsed_sec":time.time()-t0},open(os.path.join(base,"results","pos_phase3.json"),"w"),indent=2)
print("done",time.time()-t0)
