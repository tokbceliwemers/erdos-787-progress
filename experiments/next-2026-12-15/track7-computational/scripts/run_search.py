"""Track 7 Task 1-2 search driver.
Universes: POS64=[1,64] (literal prompt), SYM32=[-32,32] (width-64 signed interval).
Methods per (universe,n): (A) deterministic structured sweep, (B) annealing
(random / structured-seed / interval-seed), (C) exhaustive 1-swap polish of the best.
All alpha values by exact B&B in core.py; CP-SAT re-check is in cpsat_check.py.
Seeds fixed. Timings logged.
"""
import sys, os, json, time, hashlib, itertools
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb, edge_count
from heuristic import anneal, centred_interval, core_shell_sym, core_shell_pos

OUTDIR=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
def sha256_obj(o):
    return hashlib.sha256(json.dumps(o,sort_keys=True).encode()).hexdigest()

def eval_host(A):
    a,w=exact_alpha_bb(A); return a, sorted(w), edge_count(A)

def structured_sym():
    cand={}  # n -> list of A
    def add(A):
        A=tuple(sorted(set(A)))
        if 8<=len(A)<=24 and -32<=A[0] and A[-1]<=32:
            cand.setdefault(len(A),set()).add(A)
    # all centred-ish intervals (any placement in [-32,32])
    for n in range(8,25):
        for lo in range(-32,33-n): add(list(range(lo,lo+n)))
    # core + even/step shells + endpoint (A21/A31 pattern family, parametric)
    for c in range(2,14):
        for step in (1,2,3):
            for t in range(0,9):
                for L in (0,10,12,14,15,16,18,20,21,24,27,30,32):
                    base=core_shell_sym(c,step,t,L); add(base)
                    # single-sided endpoint variants (even/asymmetric sizes)
                    if L: add(sorted(set(base)|{L})); add(sorted(set(base)|{-L}))
                    # hole variants: remove +-d from core
                    for d in range(1,c+1):
                        add([v for v in base if abs(v)!=d])
                    # remove one outer element
                    if t>0: add(base[:-1])
    return {n:sorted(v) for n,v in cand.items()}

def structured_pos():
    cand={}
    def add(A):
        A=tuple(sorted(set(v for v in A if 1<=v<=64)))
        if 8<=len(A)<=24: cand.setdefault(len(A),set()).add(A)
    for n in range(8,25):
        for lo in range(1,65-n): add(list(range(lo,lo+n)))
    for c in range(2,22):
        for step in (1,2,3,4):
            for t in range(0,14):
                for L in (0,18,20,24,27,32,36,40,44,48,52,56,60,64):
                    add(core_shell_pos(c,step,t,L))
    # two-block hosts [1..a] U [T+1..T+b]
    for a in range(2,20):
        for T in (12,16,20,24,28,32,36,40):
            for b in range(1,16):
                add(list(range(1,a+1))+list(range(T+1,T+b+1)))
    # scaled-by-2 / by-3 small cores
    for c in range(3,14):
        add([2*v for v in range(1,c+1)])
        add([3*v for v in range(1,c+1)])
    return {n:sorted(v) for n,v in cand.items()}

def polish(U,A,max_rounds=6):
    U=list(U); best=list(A); ba,bw,be=eval_host(best); evals=0; t0=time.time()
    for r in range(max_rounds):
        improved=False; best_swap=None; best_key=(ba,-be)
        S=set(best)
        for out in list(best):
            for inn in U:
                if inn in S: continue
                cand=sorted((S-{out})|{inn}); a,w,e=eval_host(cand); evals+=1
                key=(a,-e)
                if key<best_key: best_key=key; best_swap=cand; bsw=(a,w,e)
        if best_swap is not None:
            best=best_swap; ba,bw,be=bsw; improved=True
        if not improved: break
    return {"host":best,"alpha":ba,"witness":bw,"edges":be,"polish_evals":evals,"polish_seconds":time.time()-t0}

def main():
    t_global=time.time(); results={"universes":{},"method":"structured sweep + annealing (seeds below) + 1-swap polish","seeds":{"anneal_random":1000,"anneal_structured":2000,"anneal_interval":3000}}
    instdir=os.path.join(OUTDIR,"instances"); os.makedirs(instdir,exist_ok=True)
    for uname,U,struct_fn,interval_fn in [
        ("SYM32",list(range(-32,33)),structured_sym,lambda n: centred_interval(n)),
        ("POS64",list(range(1,65)),structured_pos,lambda n: list(range(1,n+1))),
    ]:
        print(f"=== {uname} ===",flush=True); t0=time.time()
        sweep=struct_fn(); print(f" sweep candidates total={sum(len(v) for v in sweep.values())} time={time.time()-t0:.1f}s",flush=True)
        ures={}
        for n in range(8,25):
            tn=time.time(); records=[]
            # A structured
            best=None
            for A in sweep.get(n,[]):
                a,w,e=eval_host(list(A))
                rec={"host":list(A),"alpha":a,"witness":w,"edges":e,"method":"structured"}
                records.append(rec)
                if best is None or (a,-e)<(best["alpha"],-best["edges"]): best=rec
            struct_best=dict(best) if best else None
            # B annealing
            anneal_recs=[]
            inits=[("random",None,1000+n,4.0,30.0),("structured-seed",struct_best["host"] if struct_best else None,2000+n,4.0,10.0),("interval-seed",interval_fn(n),3000+n,2.0,30.0)]
            for label,init,seed,secs,T0 in inits:
                r=anneal(U,n,seed=seed,seconds=secs,init=init,T0=T0)
                a,w,e=eval_host(r["host"])
                rec={"host":r["host"],"alpha":a,"witness":w,"edges":e,"method":f"anneal-{label}","seed":seed,"seconds_budget":secs,"evals":r["evals"]}
                anneal_recs.append(rec); records.append(rec)
                if (a,-e)<(best["alpha"],-best["edges"]): best=rec
            # C polish best
            pol=polish(U,best["host"])
            prec={"host":pol["host"],"alpha":pol["alpha"],"witness":pol["witness"],"edges":pol["edges"],"method":"polish-1swap-best","polish_evals":pol["polish_evals"]}
            records.append(prec)
            if (pol["alpha"],-pol["edges"])<(best["alpha"],-best["edges"]): best=prec
            # keep top-3 distinct hosts (by alpha, edges) for structure mining diversity
            records_sorted=sorted(records,key=lambda r:(r["alpha"],-r["edges"]))
            top=[]; seen=set()
            for r in records_sorted:
                key=tuple(r["host"])
                if key in seen: continue
                seen.add(key); top.append(r)
                if len(top)>=5: break
            ures[str(n)]={"best":best,"structured_best":struct_best,"anneal":anneal_recs,"polish":prec,"top5":top,"elapsed_sec":time.time()-tn,"sweep_candidates":len(sweep.get(n,[]))}
            # instance file for best
            inst={"universe":uname,"U_min":min(U),"U_max":max(U),"n":n,"A":best["host"],"M_alpha_exact_BB":best["alpha"],"witness_B":best["witness"],"edges":best["edges"],"method":best["method"]}
            inst["sha256"]=sha256_obj({k:v for k,v in inst.items() if k!="sha256"})
            with open(os.path.join(instdir,f"best_{uname}_n{n:02d}.json"),"w") as f: json.dump(inst,f,indent=2)
            print(f" {uname} n={n}: best M={best['alpha']} edges={best['edges']} via {best['method']} struct={struct_best['alpha'] if struct_best else None} elapsed={time.time()-tn:.1f}s A={best['host']}",flush=True)
        results["universes"][uname]={"U":[min(U),max(U)],"per_n":ures,"sweep_seconds":None}
        with open(os.path.join(OUTDIR,"results","search_results_partial.json"),"w") as f: json.dump(results,f,indent=2)
    results["total_seconds"]=time.time()-t_global
    with open(os.path.join(OUTDIR,"results","search_results.json"),"w") as f: json.dump(results,f,indent=2)
    print("TOTAL",results["total_seconds"])

if __name__=="__main__": main()
