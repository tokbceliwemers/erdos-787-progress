"""Finite check: max k-AP-free subset of [M] for (M,k)=(125,5),(49,7) vs digit construction.
Maximize sum x_i s.t. every k-AP in [0,M) has sum x <= k-1. CP-SAT, workers=2 (avoid contending background runs).
Digit comparison: Z_digit = {x: no base-q digit 0} (q=k prime), density (1-1/q)^D, AP-free by TOPLOG2 Lemma 2.1.
Usage: python apfree_test3.py M k timelimit
Writes ../results/apfree_test3.json
"""
import itertools, json, math, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ortools.sat.python import cp_model

def digits_base(x, q, D):
    ds = []
    for _ in range(D):
        ds.append(x % q); x //= q
    return ds

def main():
    M, k = int(sys.argv[1]), int(sys.argv[2])
    tlimit = float(sys.argv[3]) if len(sys.argv) > 3 else 120.0
    # D such that M=q^D with q=k
    D = round(math.log(M)/math.log(k))
    assert k**D == M, (M, k, D)
    t0 = time.time()
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(M)]
    nAP = 0
    d = 1
    while (k-1)*d < M:
        for a in range(M-(k-1)*d):
            model.Add(sum(x[a+t*d] for t in range(k)) <= k-1)
            nAP += 1
        d += 1
    model.Maximize(sum(x))
    # hint digit set
    Zdig = set(i for i in range(M) if all(dg != 0 for dg in digits_base(i, k, D)))
    for i in range(M):
        model.AddHint(x[i], 1 if i in Zdig else 0)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(tlimit)
    solver.parameters.num_search_workers = 2
    st = solver.Solve(model)
    status = solver.StatusName(st)
    res = {"M": M, "k": k, "D": D, "n_AP_constraints": nAP, "solver_status": status,
           "seconds": round(time.time()-t0, 2),
           "digit_Z_size": len(Zdig), "digit_density": len(Zdig)/M}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        Z = [i for i in range(M) if solver.Value(x[i])]
        # independent verification: brute-force check no k-AP fully in Z
        Zset = set(Z); bad = 0
        d = 1
        while (k-1)*d < M:
            for a in range(M-(k-1)*d):
                if all((a+t*d) in Zset for t in range(k)):
                    bad += 1
            d += 1
        res["verified_n_APs_in_Z"] = bad
        res["Z"] = Z
        res["max_APfree_size"] = len(Z)
        res["max_APfree_density"] = len(Z)/M
        res["min_hitting_density_lower"] = 1 - len(Z)/M  # if OPTIMAL: = 1-r_k/M
        try:
            res["dual_bound_size"] = float(solver.BestObjectiveBound())
        except Exception:
            pass
        if st == cp_model.OPTIMAL:
            res["verdict"] = "OPTIMAL r_k(M) certified (toy size only)"
    print(res)
    base = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    path = os.path.join(base, "results", "apfree_test3.json")
    out = json.load(open(path)) if os.path.exists(path) else []
    out = [r for r in out if not (r.get("M")==M and r.get("k")==k)]
    out.append(res); json.dump(out, open(path, "w"), indent=1)
    print("wrote", path)

if __name__ == "__main__":
    main()
