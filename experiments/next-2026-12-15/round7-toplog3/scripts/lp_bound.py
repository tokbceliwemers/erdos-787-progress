"""LP lower bound for mu(64,4) (and check (32,4),(64,3)): min sum y, 0<=y<=1,
sum_{Mid(U)} y >=1 for U in a subset of constraints (intervals-length-L subsets + APs).
LP optimum <= mu (relaxation of integer problem restricted to those constraints
is still a relaxation: fewer constraints + fractional => optimum <= mu).
"""
import itertools, json, os, sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_mu2 import pool_sums

def lp_bound(N,B,Lmax,tlimit_note=""):
    t0=time.time()
    pool=list(range(1,2*N-2)); pidx={s:i for i,s in enumerate(pool)}
    rows=[]
    # APs length B+1 all steps
    d=1
    while d*B<N:
        for a in range(N-d*B):
            rows.append(tuple(sorted(pool_sums(N, tuple(a+t*d for t in range(B+1))))))
        d+=1
    nAP=len(rows)
    # interval subsets: all U inside intervals of length L (L=B+1 .. Lmax), deduplicated by Mid set per interval position? use all positions, dedup global Mid sets
    seen=set(rows)
    for L in range(B+1, Lmax+1):
        for a0 in range(N-L+1):
            for U in itertools.combinations(range(a0,a0+L), B+1):
                key=tuple(sorted(pool_sums(N,U)))
                if key not in seen:
                    seen.add(key); rows.append(key)
    print(f"N={N} B={B} Lmax={Lmax}: constraints={len(rows)} (APs {nAP}) build {time.time()-t0:.1f}s", flush=True)
    A=lil_matrix((len(rows),len(pool)))
    for r,sums in enumerate(rows):
        for s in sums: A[r,pidx[s]]=1.0
    res=linprog(c=np.ones(len(pool)), A_ub=-A.tocsr(), b_ub=-np.ones(len(rows)),
                bounds=(0,1), method="highs")
    print(" status",res.status,res.message,"LP_lb=",res.fun if res.success else None, f"t={time.time()-t0:.1f}s", flush=True)
    return {"N":N,"B":B,"Lmax_interval_subsets":Lmax,"n_constraints":len(rows),"n_AP_constraints":nAP,
            "LP_status":int(res.status),"LP_lower_bound_count":float(res.fun) if res.fun is not None else None,
            "seconds":round(time.time()-t0,2)}

if __name__=="__main__":
    N,B,Lmax=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    r=lp_bound(N,B,Lmax)
    base=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    path=os.path.join(base,"results","lp_bounds.json")
    out=json.load(open(path)) if os.path.exists(path) else []
    out.append(r); json.dump(out,open(path,"w"),indent=1)
    print("wrote",path)
