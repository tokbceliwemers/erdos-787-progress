"""Exact mu(C,B) via HiGHS MILP (scipy.optimize.milp) for cases where
CP-SAT direct hitting-set is slow.  Same formulation as exact_mu.py:
min sum y_sigma s.t. for every (B+1)-subset U, sum_{sigma in Mid(U)} y_sigma >= 1,
y binary.  Optimality certified by HiGHS (status 0, mip_gap reported);
returned Y independently verified with exact alpha via CP-SAT MIS.

Usage: python exact_mu_highs.py <sides comma-sep> <B> [time_limit_s]
Appends to ../results/exact_mu_highs.json
"""
import itertools, json, math, os, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy import sparse
from ortools.sat.python import cp_model

def box_points(ms): return list(itertools.product(*[range(m) for m in ms]))
def sigma(a,b): return tuple(x+y for x,y in zip(a,b))

def exact_alpha(ms, Yset, tlim=300):
    pts=box_points(ms); n=len(pts); Y=set(Yset)
    m=cp_model.CpModel(); x=[m.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if sigma(pts[i],pts[j]) in Y: m.Add(x[i]+x[j]<=1)
    m.Maximize(sum(x))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=float(tlim); s.parameters.num_search_workers=8
    st=s.Solve(m)
    return (int(round(s.ObjectiveValue())) if st in (cp_model.OPTIMAL,cp_model.FEASIBLE) else None), s.StatusName(st)

def main():
    ms=tuple(int(v) for v in sys.argv[1].split(",")); B=int(sys.argv[2])
    tlim=float(sys.argv[3]) if len(sys.argv)>3 else 600
    t0=time.time()
    pts=box_points(ms); n=len(pts)
    poolset=set()
    for i,a in enumerate(pts):
        for b in pts[i+1:]: poolset.add(sigma(a,b))
    pool=sorted(poolset); pidx={s:i for i,s in enumerate(pool)}; P=len(pool)
    rows=[]; cols=[]; data=[]; r=0
    for U in itertools.combinations(range(n), B+1):
        sums=set()
        for i,j in itertools.combinations(U,2): sums.add(pidx[sigma(pts[i],pts[j])])
        for k in sums: rows.append(r); cols.append(k); data.append(1.0)
        r+=1
    A=sparse.coo_matrix((data,(rows,cols)),shape=(r,P)).tocsc()
    print(f"C={ms} B={B} vars={P} constraints={r} build={time.time()-t0:.1f}s",flush=True)
    res=milp(c=np.ones(P), integrality=np.ones(P), bounds=Bounds(0,1),
             constraints=LinearConstraint(A, lb=np.ones(r), ub=np.full(r,np.inf)),
             options={"time_limit":tlim,"mip_rel_gap":0.0,"disp":False})
    print("status",res.status,res.message,flush=True)
    out={"C_sides":list(ms),"d":len(ms),"|C|":n,"B":B,"|Mid*(C)|_distinct":P,
         "n_U_constraints":r,"highs_status":int(res.status),"highs_message":str(res.message),
         "mip_gap": (float(res.mip_gap) if hasattr(res,'mip_gap') else None),
         "mip_dual_bound": (float(res.mip_dual_bound) if hasattr(res,'mip_dual_bound') else None),
         "seconds":round(time.time()-t0,1)}
    if res.x is not None and res.status==0:
        Y=[pool[i] for i in range(P) if res.x[i]>0.5]
        out["mu_count"]=len(Y); out["Y"]=[list(s) for s in Y]
        out["mu_density_Midstar"]=len(Y)/P
        out["density_x_B"]=len(Y)/P*B
        if n>1: out["density_x_B_over_log|C|"]=len(Y)/P*B/math.log(n)
        al,st=exact_alpha(ms,Y); out["verified_alpha_of_optimal_Y"]=al; out["verify_status"]=st
    base=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results")
    os.makedirs(base,exist_ok=True); path=os.path.join(base,"exact_mu_highs.json")
    data=[]
    if os.path.exists(path): data=json.load(open(path))
    data.append(out); json.dump(data,open(path,"w"),indent=1)
    print(json.dumps({k:out.get(k) for k in ("mu_count","mu_density_Midstar","highs_status","verified_alpha_of_optimal_Y")}),flush=True)

if __name__=="__main__": main()
