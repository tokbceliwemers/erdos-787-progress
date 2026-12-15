"""Round6 exact mu for 1-D [N], HiGHS MILP versions.

full: all (B+1)-subsets enumerated as hitting constraints, HiGHS MILP
      min sum y s.t. for each U: sum_{sigma in Mid(U)} y_sigma >= 1.
      OPTIMAL (gap closed) => mu certified. Final Y re-verified by CP-SAT alpha.
cg:   constraint generation with HiGHS master + HiGHS separation (max indep set);
      final Y re-verified by CP-SAT exact_alpha.

Usage: python exact_mu_highs2.py full N B timelimit
       python exact_mu_highs2.py cg   N B timelimit
Writes/merged ../results/exact_mu2.json keyed (N,B,method_hgs_full|cg).
"""
import itertools, json, math, os, random, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_mu2 import exact_alpha, pool_sums, decorate, BASE

def highs_solve(c, A, lb, ub, integrality, maximize=False, tlimit=300.0):
    """min c^T x s.t. lb<=A x<=ub, x binary/integer. Returns scipy result."""
    cc = -np.asarray(c, dtype=float) if maximize else np.asarray(c, dtype=float)
    constraints = LinearConstraint(A, lb, ub)
    bounds = Bounds(lb=np.zeros(len(cc)), ub=np.ones(len(cc)))
    res = milp(cc, integrality=np.ones(len(cc)), bounds=bounds, constraints=constraints,
               options={"time_limit": float(tlimit), "mip_rel_gap": 0.0})
    return res

def solve_full(N, B, tlimit):
    t0 = time.time()
    pool = list(range(1, 2*N-2)); pidx = {s:i for i,s in enumerate(pool)}
    Us = list(itertools.combinations(range(N), B+1))
    A = lil_matrix((len(Us), len(pool)), dtype=float)
    for r, U in enumerate(Us):
        for s in pool_sums(N, U):
            A[r, pidx[s]] = 1.0
    res = highs_solve(np.ones(len(pool)), A.tocsr(), np.ones(len(Us)), np.full(len(Us), np.inf),
                      None, tlimit=tlimit)
    out = {"N": N, "B": B, "method": "hgs_full", "n_U_constraints": len(Us),
           "seconds": round(time.time()-t0,2), "highs_status": int(res.status), "highs_message": str(res.message)}
    # status 0 = optimal
    if res.x is not None:
        Y = [pool[i] for i in range(len(pool)) if res.x[i] > 0.5]
        al, ast, _ = exact_alpha(N, Y)
        out["verified_alpha"] = al; out["verify_status"] = ast; out["Y"] = Y
        out["incumbent_upper"] = len(Y)
        try: out["mip_dual_bound"] = float(res.mip_dual_bound)
        except Exception: pass
        try: out["mip_gap"] = float(res.mip_gap)
        except Exception: pass
        if res.status == 0 and al is not None and al <= B:
            out["mu_count"] = len(Y)
    return decorate(out)

def sep_highs(N, Yset, tlimit=120.0):
    Y = set(Yset)
    edges = [(a,b) for a in range(N) for b in range(a+1,N) if (a+b) in Y]
    A = lil_matrix((len(edges), N), dtype=float)
    for r,(a,b) in enumerate(edges):
        A[r,a]=1.0; A[r,b]=1.0
    res = highs_solve(np.ones(N), A.tocsr(), np.full(len(edges),-np.inf), np.ones(len(edges)),
                      None, maximize=True, tlimit=tlimit)
    if res.x is None:
        return None, None, int(res.status)
    U = [i for i in range(N) if res.x[i] > 0.5]
    return len(U), U, int(res.status)

def solve_cg(N, B, tlimit):
    t0 = time.time()
    pool = list(range(1, 2*N-2)); pidx = {s:i for i,s in enumerate(pool)}
    cons = []; seen = set()
    def add_U(U):
        key = tuple(sorted(pool_sums(N, U)))
        if key not in seen:
            seen.add(key); cons.append(key); return 1
        return 0
    for a in range(N-B): add_U(tuple(range(a,a+B+1)))
    d=1
    while d*B < N:
        for a in range(N-d*B): add_U(tuple(a+t*d for t in range(B+1)))
        d+=1
    init_n = len(cons); it=0; last_lb=None; last_Y=None
    while time.time()-t0 < tlimit:
        it+=1
        A = lil_matrix((len(cons), len(pool)), dtype=float)
        for r,sums in enumerate(cons):
            for s in sums: A[r,pidx[s]]=1.0
        res = highs_solve(np.ones(len(pool)), A.tocsr(), np.ones(len(cons)), np.full(len(cons),np.inf),
                          None, tlimit=max(10.0, tlimit-(time.time()-t0)))
        if res.x is None or res.status not in (0,):
            out = {"N":N,"B":B,"method":"cg_hgs","status_note":f"MASTER_STATUS_{res.status}",
                   "iterations":it,"n_constraints":len(cons),"init_constraints":init_n,
                   "seconds":round(time.time()-t0,2)}
            if last_lb is not None: out["master_lb_last_optimal"] = last_lb
            return decorate(out)
        Y = [pool[i] for i in range(len(pool)) if res.x[i]>0.5]
        last_lb = len(Y); last_Y = Y
        al, Umax, sep_st = sep_highs(N, Y, tlimit=180.0)
        if al is None:
            return decorate({"N":N,"B":B,"method":"cg_hgs","status_note":f"SEP_STATUS_{sep_st}",
                             "iterations":it,"n_constraints":len(cons),"init_constraints":init_n,
                             "master_lb":last_lb,"seconds":round(time.time()-t0,2)})
        if it%10==0 or it<5:
            print(f"  CG-HiGHS N={N} B={B} it={it} lb={last_lb} alpha={al} cons={len(cons)} t={time.time()-t0:.1f}s", flush=True)
        if al <= B:
            al2, ast, _ = exact_alpha(N, Y)   # independent CP-SAT verification
            out = {"N":N,"B":B,"method":"cg_hgs","status_note":"OPTIMAL_CG_HIGHS",
                   "iterations":it,"n_constraints":len(cons),"init_constraints":init_n,
                   "mu_count":last_lb,"Y":Y,"verified_alpha":al2,"verify_status":ast,
                   "seconds":round(time.time()-t0,2)}
            return decorate(out)
        rng = random.Random(99991+it)
        subs=[tuple(sorted(Umax[:B+1]))]
        for _ in range(30): subs.append(tuple(sorted(rng.sample(Umax,B+1))))
        added=0
        for U in subs: added += add_U(U)
        if added==0:
            # all sampled subsets already present but alpha>B: add whole-set subsets systematically
            for U in itertools.combinations(Umax, B+1): add_U(U)
    out = {"N":N,"B":B,"method":"cg_hgs","status_note":"TIME_BUDGET_EXCEEDED",
           "iterations":it,"n_constraints":len(cons),"init_constraints":init_n,
           "master_lb_last_optimal":last_lb,"seconds":round(time.time()-t0,2)}
    if last_Y is not None:
        out["last_master_Y"] = last_Y
    return decorate(out)

def main():
    mode, N, B, tlimit = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    print(f"{mode} N={N} B={B} tlimit={tlimit} ...", flush=True)
    r = solve_full(N,B,tlimit) if mode=="full" else solve_cg(N,B,tlimit)
    print(" ->", {k:r.get(k) for k in ("method","mu_count","mu_density","incumbent_upper","mip_dual_bound","verified_alpha","status_note","seconds")}, flush=True)
    path = os.path.join(BASE,"results","exact_mu2.json")
    out = json.load(open(path)) if os.path.exists(path) else []
    out = [x for x in out if not (x.get("N")==N and x.get("B")==B and x.get("method")==r["method"])]
    out.append(r); json.dump(out, open(path,"w"), indent=1)
    print("wrote", path)

if __name__=="__main__":
    main()
