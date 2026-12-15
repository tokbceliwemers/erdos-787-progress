"""Exact mu(C,B): constraint generation with HiGHS master + CP-SAT MIS separation.

Master: min sum y s.t. hitting constraints for U in pool (grows).
Separation: exact alpha(G(C,Y)) via CP-SAT; if alpha<=B stop (optimal:
master is a relaxation, its optimum is a lower bound on mu, and Y feasible
=> optimal).  Per round add sampled (B+1)-subsets of the max independent set
and of randomized greedy independent sets.
Usage: python exact_mu_cg_highs.py <sides> <B> [max_rounds] [seed] [per_round_time]
Writes ../results/exact_mu_cg_highs.json (append).
"""
import itertools, json, math, os, random, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from ortools.sat.python import cp_model

def box_points(ms): return list(itertools.product(*[range(m) for m in ms]))
def sigma(a,b): return tuple(x+y for x,y in zip(a,b))

def solve(ms,B,max_rounds=3000,seed=20261215,t_round=60):
    rng=random.Random(seed); t0=time.time()
    pts=box_points(ms); n=len(pts)
    poolset=set()
    for i,a in enumerate(pts):
        for b in pts[i+1:]: poolset.add(sigma(a,b))
    pool=sorted(poolset); pidx={s:i for i,s in enumerate(pool)}; P=len(pool)
    pair_idx={}
    for i in range(n):
        for j in range(i+1,n): pair_idx[(i,j)]=pidx[sigma(pts[i],pts[j])]
    cons=[]; seen=set()
    def add_U(idxs):
        s=frozenset(pair_idx[(i,j)] for i,j in itertools.combinations(sorted(idxs),2))
        if s in seen: return 0
        seen.add(s); cons.append(s); return 1
    Yidx=[]; exact=False; rounds=0; master_lb=None
    while rounds<max_rounds:
        rounds+=1
        if cons:
            rows=[];cols=[];data=[]
            for r,s in enumerate(cons):
                for k in s: rows.append(r);cols.append(k);data.append(1.0)
            A=sparse.coo_matrix((data,(rows,cols)),shape=(len(cons),P)).tocsc()
            res=milp(c=np.ones(P),integrality=np.ones(P),bounds=Bounds(0,1),
                     constraints=LinearConstraint(A,lb=np.ones(len(cons)),ub=np.full(len(cons),np.inf)),
                     options={"time_limit":float(t_round),"mip_rel_gap":0.0})
            if res.status!=0 or res.x is None:
                return {"C_sides":list(ms),"B":B,"exact":False,"rounds":rounds,
                        "error":f"master status {res.status} {res.message}","seconds":round(time.time()-t0,1)}
            Yidx=[i for i in range(P) if res.x[i]>0.5]; master_lb=len(Yidx)
        else:
            Yidx=[]
        Yset=set(pool[i] for i in Yidx)
        # exact MIS separation
        mm=cp_model.CpModel(); x=[mm.NewBoolVar(f"x{i}") for i in range(n)]
        for (i,j),k in pair_idx.items():
            if pool[k] in Yset: mm.Add(x[i]+x[j]<=1)
        mm.Maximize(sum(x))
        s2=cp_model.CpSolver(); s2.parameters.max_time_in_seconds=300.0; s2.parameters.num_search_workers=8
        st2=s2.Solve(mm)
        if st2!=cp_model.OPTIMAL:
            return {"C_sides":list(ms),"B":B,"exact":False,"rounds":rounds,"error":"separation not optimal","seconds":round(time.time()-t0,1)}
        alpha=int(round(s2.ObjectiveValue()))
        if alpha<=B:
            exact=True; break
        Ustar=[i for i in range(n) if s2.Value(x[i])]
        added=0
        subs=list(itertools.combinations(Ustar,B+1)); rng.shuffle(subs)
        for sub in subs[:500]:
            added+=add_U(sub)
        for _ in range(40):
            order=list(range(n)); rng.shuffle(order); U=[]
            for i in order:
                if all(sigma(pts[i],pts[j]) not in Yset for j in U): U.append(i)
            if len(U)>=B+1:
                subs2=list(itertools.combinations(U,B+1)); rng.shuffle(subs2)
                for sub in subs2[:100]: added+=add_U(sub)
        if rounds%10==0 or rounds<=3:
            print(f" round {rounds} |Y|={len(Yidx)} alpha={alpha} cons={len(cons)} +{added} t={time.time()-t0:.1f}s",flush=True)
        if added==0:
            print("stall: no new constraints"); break
    out={"C_sides":list(ms),"d":len(ms),"|C|":n,"B":B,"|Mid*(C)|_distinct":P,
         "exact":exact,"rounds":rounds,"n_constraints_final":len(cons),
         "seconds":round(time.time()-t0,1),"method":"CG HiGHS master + CP-SAT exact MIS separation"}
    if exact:
        Y=[pool[i] for i in Yidx]; out["mu_count"]=len(Y); out["Y"]=[list(s) for s in Y]
        out["mu_density_Midstar"]=len(Y)/P; out["density_x_B"]=len(Y)/P*B
        if n>1: out["density_x_B_over_log|C|"]=len(Y)/P*B/math.log(n)
        out["verified_alpha"]=alpha
    return out

if __name__=="__main__":
    ms=tuple(int(v) for v in sys.argv[1].split(",")); B=int(sys.argv[2])
    maxr=int(sys.argv[3]) if len(sys.argv)>3 else 3000
    seed=int(sys.argv[4]) if len(sys.argv)>4 else 20261215
    print(f"CG-HiGHS C={ms} B={B}",flush=True)
    r=solve(ms,B,maxr,seed)
    print({k:r.get(k) for k in ("exact","mu_count","mu_density_Midstar","rounds","error")},flush=True)
    base=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results")
    os.makedirs(base,exist_ok=True); path=os.path.join(base,"exact_mu_cg_highs.json")
    data=[]
    if os.path.exists(path): data=json.load(open(path))
    data.append(r); json.dump(data,open(path,"w"),indent=1)
    print("wrote",path)
