"""Exact bounded-universe decision experiments (all-clause CP-SAT + CEGIS).
All-clause: clauses for ALL (k+1)-subsets B of U. SAT => host in U with M<=k
(verified independently). INFEASIBLE => no host in U (this bounded universe ONLY)
has M<=k. NOT_SOLVED within limit => inconclusive (never a refutation).
CEGIS cases import cegis.cegis with log=False.
Usage: python exact_decisions.py   (case list fixed below, timings logged)
"""
import sys, os, json, time, itertools
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb
from ortools.sat.python import cp_model

base_dir=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"

def allclause(U,n,k,seconds=120.0,seed=1):
    U=list(U); idx={v:i for i,v in enumerate(U)}; t0=time.time()
    nclauses=sum(1 for _ in itertools.combinations(U,k+1))
    print(f" allclause |U|={len(U)} n={n} k={k} clauses={nclauses} building...",flush=True)
    m=cp_model.CpModel(); a=[m.NewBoolVar(f"a_{v}") for v in U]; m.Add(sum(a)==n)
    Uset=set(U)
    for B in itertools.combinations(U,k+1):
        S=set()
        for x,y in itertools.combinations(B,2):
            s=x+y
            if s in Uset: S.add(s)
        m.AddBoolOr([a[idx[b]].Not() for b in B]+[a[idx[s]] for s in S])
    build=time.time()-t0
    solver=cp_model.CpSolver(); solver.parameters.max_time_in_seconds=float(seconds)
    solver.parameters.num_search_workers=8; solver.parameters.random_seed=int(seed)
    st=solver.Solve(m); dt=time.time()-t0
    sname={cp_model.OPTIMAL:"OPTIMAL",cp_model.FEASIBLE:"FEASIBLE",cp_model.INFEASIBLE:"INFEASIBLE",cp_model.MODEL_INVALID:"MODEL_INVALID",cp_model.UNKNOWN:"NOT_SOLVED"}.get(st,str(st))
    host=None; alpha=None
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        host=[U[i] for i in range(len(U)) if solver.Value(a[i])]; alpha,w=exact_alpha_bb(host)
    rec={"method":"all-clause CP-SAT","U":[min(U),max(U)],"|U|":len(U),"n":n,"k":k,"clauses":nclauses,"build_sec":build,"solve_total_sec":dt,"time_limit_sec":seconds,"status":sname,"host":host,"alpha_verified_BB":alpha,"seed":seed}
    print("  ->",sname,"host",host,"alpha",alpha,f"{dt:.1f}s",flush=True)
    return rec

def main():
    out=[]
    cases=[
        (list(range(-16,17)),13,3,60),
        (list(range(-16,17)),13,2,60),
        (list(range(-16,17)),21,4,90),
        (list(range(-16,17)),21,3,60),
        (list(range(1,33)),13,4,90),
        (list(range(1,33)),13,5,90),
    ]
    for U,n,k,sec in cases:
        out.append(allclause(U,n,k,seconds=sec))
        with open(os.path.join(base_dir,"results","exact_decisions_partial.json"),"w") as f: json.dump(out,f,indent=2)
    # CEGIS on POS64 below heuristic best (k = best-1), moderate total time each
    from cegis import cegis
    with open(os.path.join(base_dir,"results","search_results.json")) as f: S=json.load(f)
    for n,k,tot in [(13,4,60),(21,6,90),(24,6,90)]:
        hint=S["universes"]["POS64"]["per_n"][str(n)]["best"]["host"]
        print(f" CEGIS POS64 n={n} k={k} total={tot}s hint_alpha={S['universes']['POS64']['per_n'][str(n)]['best']['alpha']}",flush=True)
        res=cegis(list(range(1,65)),n,k,max_iter=3000,per_iter_time=15.0,total_time=float(tot),seed=1,workers=8,hint=hint,log=False)
        hist=res.get("history",[])
        rec={"method":"CEGIS CP-SAT (lazy clauses)","U":[1,64],"n":n,"k":k,"status":res["status"],"host":res.get("host"),"iterations":res.get("iterations"),"clauses":res.get("clauses"),"elapsed_sec":res.get("elapsed"),"best_candidate_alpha_seen":(min([h.get("candidate_alpha") for h in hist if h.get("candidate_alpha") is not None],default=None)),"hint_host":hint}
        if rec["host"]: rec["alpha_verified_BB"]=exact_alpha_bb(rec["host"])[0]
        out.append(rec); print("  ->",rec["status"],rec["host"],flush=True)
        with open(os.path.join(base_dir,"results","exact_decisions_partial.json"),"w") as f: json.dump(out,f,indent=2)
    with open(os.path.join(base_dir,"results","exact_decisions.json"),"w") as f: json.dump(out,f,indent=2)

if __name__=="__main__": main()
