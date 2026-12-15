"""CEGIS CP-SAT decision: exists A subset U, |A|=n, M(A)<=k ?
Adapted from Track7 cegis.py (copied logic, paths relative to this file).
Clause for forbidden independent (k+1)-set B (values):
  not( all a_b=1 for b in B AND all a_s=0 for s in S_B ), S_B={x+y in U : distinct x,y in B}
CNF: (OR_{b in B} ~a_b) OR (OR_{s in S_B} a_s).
UNSAT of accumulated clauses => full decision UNSAT in this universe U only.
SAT candidate: verify exact alpha by BB (core.exact_alpha_bb) AND CP-SAT optionally;
if alpha>k add clauses for ALL (k+1)-subsets of a max independent witness W.
Optional symmetry restriction (only if universe symmetric and flag set) -- labelled in output.
"""
import sys, time, itertools, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import exact_alpha_bb
from ortools.sat.python import cp_model

def cegis(U, n, k, max_iter=2000, per_iter_time=10.0, total_time=120.0, seed=1, workers=8, hint=None, symmetry=False, log=True):
    U=list(U); idx={v:i for i,v in enumerate(U)}; t0=time.time(); clauses=[]; seen=set()
    status_history=[]
    best_alpha_seen=None; best_host_seen=None
    for it in range(max_iter):
        if time.time()-t0>total_time:
            return {"status":"TIMEOUT_TOTAL","host":best_host_seen,"best_alpha_seen":best_alpha_seen,"iterations":it,"clauses":len(clauses),"elapsed":time.time()-t0,"history":status_history,"U":[min(U),max(U)],"n":n,"k":k,"symmetry_restricted":symmetry}
        m=cp_model.CpModel()
        a=[m.NewBoolVar(f"a_{v}") for v in U]
        m.Add(sum(a)==n)
        if symmetry:
            for v in U:
                if v>0 and -v in idx: m.Add(a[idx[v]]==a[idx[-v]])
        for (B,S) in clauses:
            lits=[a[idx[b]].Not() for b in B]+[a[idx[s]] for s in S]
            m.AddBoolOr(lits)
        if hint is not None:
            hs=set(hint)
            for v in U: m.AddHint(a[idx[v]], 1 if v in hs else 0)
        solver=cp_model.CpSolver(); solver.parameters.max_time_in_seconds=float(per_iter_time)
        solver.parameters.num_search_workers=int(workers); solver.parameters.random_seed=int(seed)
        st=solver.Solve(m)
        elapsed=time.time()-t0
        if st==cp_model.INFEASIBLE:
            status_history.append({"iter":it,"status":"INFEASIBLE","elapsed":elapsed,"clauses":len(clauses)})
            return {"status":"INFEASIBLE","host":None,"iterations":it+1,"clauses":len(clauses),"elapsed":elapsed,"history":status_history,"U":[min(U),max(U)],"n":n,"k":k,"symmetry_restricted":symmetry}
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            status_history.append({"iter":it,"status":"NOT_SOLVED","elapsed":elapsed,"clauses":len(clauses)})
            return {"status":"NOT_SOLVED","host":best_host_seen,"best_alpha_seen":best_alpha_seen,"iterations":it+1,"clauses":len(clauses),"elapsed":elapsed,"history":status_history,"U":[min(U),max(U)],"n":n,"k":k,"symmetry_restricted":symmetry}
        A=[U[i] for i in range(len(U)) if solver.Value(a[i])]
        alpha,W=exact_alpha_bb(A)
        if best_alpha_seen is None or alpha<best_alpha_seen:
            best_alpha_seen=alpha; best_host_seen=list(A)
        status_history.append({"iter":it,"status":"SAT_CANDIDATE","elapsed":elapsed,"candidate_alpha":alpha,"clauses_before":len(clauses)})
        if log: print(f" iter {it} clauses={len(clauses)} cand_alpha={alpha} elapsed={elapsed:.1f}s A={A}", flush=True)
        if alpha<=k:
            return {"status":"SAT","host":A,"witness_independent_B":list(W),"alpha":alpha,"iterations":it+1,"clauses":len(clauses),"elapsed":time.time()-t0,"history":status_history,"U":[min(U),max(U)],"n":n,"k":k,"symmetry_restricted":symmetry}
        added=0
        W=list(W)
        UB=set(U)
        for B in itertools.combinations(W,k+1):
            S=set()
            for x,y in itertools.combinations(B,2):
                s=x+y
                if s in UB: S.add(s)
            key=(tuple(B),tuple(sorted(S)))
            if key not in seen:
                seen.add(key); clauses.append((tuple(B),tuple(sorted(S)))); added+=1
        if log and it%20==0: print(f"   added {added} clauses total={len(clauses)}", flush=True)
    return {"status":"MAXITER","host":best_host_seen,"best_alpha_seen":best_alpha_seen,"iterations":max_iter,"clauses":len(clauses),"elapsed":time.time()-t0,"history":status_history,"U":[min(U),max(U)],"n":n,"k":k,"symmetry_restricted":symmetry}

def parse_universe(name):
    if name.startswith("pos"):
        N=int(name[3:]); return list(range(1,N+1))
    if name.startswith("sym"):
        N=int(name[3:]); return list(range(-N,N+1))
    raise ValueError(name)

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(); p.add_argument("--universe",required=True); p.add_argument("--n",type=int,required=True); p.add_argument("--k",type=int,required=True)
    p.add_argument("--total-time",type=float,default=120); p.add_argument("--per-iter",type=float,default=10); p.add_argument("--seed",type=int,default=1)
    p.add_argument("--symmetry",action="store_true"); p.add_argument("--max-iter",type=int,default=2000)
    p.add_argument("--hint-host",default=None,help="comma list")
    args=p.parse_args()
    U=parse_universe(args.universe)
    hint=[int(x) for x in args.hint_host.split(",")] if args.hint_host else None
    res=cegis(U,args.n,args.k,max_iter=args.max_iter,per_iter_time=args.per_iter,total_time=args.total_time,seed=args.seed,symmetry=args.symmetry,hint=hint)
    print(json.dumps(res,indent=2))
