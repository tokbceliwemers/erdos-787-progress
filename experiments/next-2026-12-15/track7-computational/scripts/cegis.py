"""CEGIS CP-SAT decision search: exists A subset U, |A|=n, M(A)<=k ?
Clause for a forbidden independent (k+1)-set B (values):
  not( all a_b=1 for b in B  AND  all a_s=0 for s in S_B )
  where S_B = {x+y: distinct x,y in B} intersect U.
As CNF: ( OR_{b in B} ~a_b ) OR ( OR_{s in S_B} a_s ).
If the accumulated clause set is UNSAT, the full problem is UNSAT (clauses are necessary).
If SAT, extract A and verify exactly; if M(A)>k, extract a max independent set W
and add clauses for ALL (k+1)-subsets of W (each is itself a forbidden pattern).
"""
import sys, time, itertools, json
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb
from ortools.sat.python import cp_model

def cegis(U, n, k, max_iter=200, per_iter_time=10.0, total_time=120.0, seed=1, workers=8, hint=None, symmetry=False, log=True):
    U=list(U); idx={v:i for i,v in enumerate(U)}; t0=time.time(); clauses=[]; seen=set()
    status_history=[]
    for it in range(max_iter):
        if time.time()-t0>total_time: 
            return {"status":"TIMEOUT_TOTAL","host":None,"iterations":it,"clauses":len(clauses),"elapsed":time.time()-t0,"history":status_history}
        m=cp_model.CpModel()
        a=[m.NewBoolVar(f"a_{v}") for v in U]
        m.Add(sum(a)==n)
        if symmetry:
            # only for symmetric universes containing -v pairs and maybe 0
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
            return {"status":"INFEASIBLE","host":None,"iterations":it+1,"clauses":len(clauses),"elapsed":elapsed,"history":status_history}
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            status_history.append({"iter":it,"status":"NOT_SOLVED","elapsed":elapsed,"clauses":len(clauses)})
            return {"status":"NOT_SOLVED","host":None,"iterations":it+1,"clauses":len(clauses),"elapsed":elapsed,"history":status_history}
        A=[U[i] for i in range(len(U)) if solver.Value(a[i])]
        alpha,W=exact_alpha_bb(A)
        status_history.append({"iter":it,"status":"SAT_CANDIDATE","elapsed":elapsed,"candidate_alpha":alpha,"clauses_before":len(clauses)})
        if log: print(f" iter {it} clauses={len(clauses)} cand_alpha={alpha} elapsed={elapsed:.1f}s A={A}", flush=True)
        if alpha<=k:
            return {"status":"SAT","host":A,"witness_independent_B":list(W),"alpha":alpha,"iterations":it+1,"clauses":len(clauses),"elapsed":time.time()-t0,"history":status_history}
        # add clauses for all (k+1)-subsets of W
        added=0
        W=list(W)
        for B in itertools.combinations(W,k+1):
            S=set()
            UB=set(U)
            for x,y in itertools.combinations(B,2):
                s=x+y
                if s in UB: S.add(s)
            key=(tuple(B),tuple(sorted(S)))
            if key not in seen:
                seen.add(key); clauses.append((tuple(B),tuple(sorted(S)))); added+=1
        if log: print(f"   added {added} clauses", flush=True)
    return {"status":"MAXITER","host":None,"iterations":max_iter,"clauses":len(clauses),"elapsed":time.time()-t0,"history":status_history}

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(); p.add_argument("--universe",required=True); p.add_argument("--n",type=int,required=True); p.add_argument("--k",type=int,required=True)
    p.add_argument("--total-time",type=float,default=120); p.add_argument("--per-iter",type=float,default=10); p.add_argument("--seed",type=int,default=1)
    p.add_argument("--symmetry",action="store_true"); p.add_argument("--max-iter",type=int,default=500)
    args=p.parse_args()
    if args.universe=="pos64": U=list(range(1,65))
    elif args.universe=="sym32": U=list(range(-32,33))
    elif args.universe=="sym48": U=list(range(-48,49))
    elif args.universe=="pos96": U=list(range(1,97))
    else: raise ValueError(args.universe)
    res=cegis(U,args.n,args.k,max_iter=args.max_iter,per_iter_time=args.per_iter,total_time=args.total_time,seed=args.seed,symmetry=args.symmetry)
    print(json.dumps(res,indent=2))
