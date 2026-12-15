"""Exact mu(C,B) for small boxes: hitting-set CP-SAT.

C = prod_i [0, m_i-1] in Z^d.  Vertices = points of C.
Pool Mid*(C) = {a+b : a,b in C, a != b}  (distinct-pair sums; diagonal-only
corner sums are irrelevant to the graph and excluded -- see TOPLOG.md).
mu_count(C,B) = min |Y|, Y subset of Mid*, s.t. every U subset of C with
|U| = B+1 has Mid(U) cap Y != empty.  Equivalent: alpha(G(C,Y)) <= B.

Formulation: binary y_sigma (sigma in Mid*); for every (B+1)-subset U,
sum_{sigma in Mid(U)} y_sigma >= 1.  Minimise sum y.
Solved for all U enumerated directly when the count is feasible;
CP-SAT must return OPTIMAL.  The returned Y is independently verified:
exact alpha (max independent set, CP-SAT) <= B checked in verify_alpha.

Usage: python exact_mu.py [timeout_seconds_per_case]
Writes ../results/exact_mu.json
"""
import itertools, json, math, sys, time
from ortools.sat.python import cp_model

def box_points(ms):
    return list(itertools.product(*[range(m) for m in ms]))

def sigma(a, b):
    return tuple(x + y for x, y in zip(a, b))

def pool(ms):
    pts = box_points(ms)
    s = set()
    for i, a in enumerate(pts):
        for b in pts[i+1:]:
            s.add(sigma(a, b))
    return sorted(s), pts

def mid_all(ms):
    # sums allowing a=b (TOP.md's |Mid(C)| normalisation)
    pts = box_points(ms)
    s = set()
    for a in pts:
        for b in pts:
            s.add(sigma(a, b))
    return sorted(s)

def exact_alpha(ms, Yset):
    pts = box_points(ms)
    n = len(pts)
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    Y = set(Yset)
    for i in range(n):
        for j in range(i+1, n):
            if sigma(pts[i], pts[j]) in Y:
                m.Add(x[i] + x[j] <= 1)
    m.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 120.0
    solver.parameters.num_search_workers = 8
    status = solver.Solve(m)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, solver.StatusName(status)
    return int(round(solver.ObjectiveValue())), solver.StatusName(status)

def solve_case(ms, B, tlimit):
    t0 = time.time()
    pool_star, pts = pool(ms)
    mid = mid_all(ms)
    pidx = {s: i for i, s in enumerate(pool_star)}
    model = cp_model.CpModel()
    y = [model.NewBoolVar(f"y{i}") for i in range(len(pool_star))]
    nU = 0
    for U in itertools.combinations(range(len(pts)), B+1):
        sums = set()
        for i, j in itertools.combinations(U, 2):
            sums.add(pidx[sigma(pts[i], pts[j])])
        model.Add(sum(y[k] for k in sums) >= 1)
        nU += 1
    model.Minimize(sum(y))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(tlimit)
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    st = solver.StatusName(status)
    res = {
        "C_sides": list(ms), "d": len(ms), "s_support": sum(1 for m in ms if m > 1),
        "|C|": len(pts), "B": B, "|Mid(C)|_incl_diag": len(mid),
        "|Mid*(C)|_distinct": len(pool_star), "n_U_constraints": nU,
        "solver_status": st, "seconds": round(time.time()-t0, 2),
    }
    if status == cp_model.FEASIBLE:
        Yf = [pool_star[i] for i in range(len(pool_star)) if solver.Value(y[i])]
        res["incumbent_upper_bound"] = len(Yf)
        try:
            res["solver_best_objective_bound"] = float(solver.BestObjectiveBound())
        except Exception:
            pass
        # verify incumbent alpha exactly (upper bound is only valid if feasible-for-all-U;
        # CP-SAT incumbent satisfies all enumerated constraints by construction)
        al, ast = exact_alpha(ms, Yf)
        res["incumbent_alpha"] = al; res["incumbent_verify_status"] = ast
    if status == cp_model.OPTIMAL:
        Y = [pool_star[i] for i in range(len(pool_star)) if solver.Value(y[i])]
        res["mu_count"] = len(Y)
        res["Y"] = [list(s) for s in Y]
        res["mu_density_Midstar"] = len(Y)/len(pool_star)
        res["mu_density_Mid_incl"] = len(Y)/len(mid)
        res["mu_density_x_B"] = len(Y)/len(pool_star)*B
        res["log|C|"] = math.log(len(pts)) if len(pts) > 1 else 0.0
        res["density_x_B_over_log|C|"] = (len(Y)/len(pool_star)*B/math.log(len(pts))) if len(pts) > 1 else None
        res["density_over_(log|C|)/B"] = res["density_x_B_over_log|C|"]
        # independent verification of alpha <= B for this Y
        al, ast = exact_alpha(ms, [tuple(s) for s in Y])
        res["verified_alpha_of_optimal_Y"] = al
        res["verify_status"] = ast
        assert al is not None and al <= B, (al, B)
        # proved lower bounds for comparison (distinct-pair conventions)
        N = len(pts)
        res["turan_count_lb"] = max(0, math.ceil(N/(2*B) - 1)) if B > 0 else None
        res["turan_density_lb"] = max(0.0, (N/(2*B)-1))/len(pool_star)
    return res

def main():
    tlimit = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    cases = []
    # main grid: cubes [0,2^s)^d, s=1,2,3, d=1,2 ; B=1,2,3
    for d in (1, 2):
        for s in (1, 2, 3):
            ms = tuple([2**s]*d)
            for B in (1, 2, 3):
                if B+1 > math.prod(ms):
                    continue
                cases.append((ms, B))
    # extensions: 1-D trend at fixed B
    for N in (16, 32):
        for B in (2, 3):
            cases.append(((N,), B))
    # diagnostic: B = |C|/2 (singleton regime), 1-D 16 B=8 and 2-D (4,4) B=8
    cases.append(((16,), 8))
    cases.append(((4, 4), 8))
    cases.append(((8,), 4))
    out = []
    for ms, B in cases:
        print(f"case C={ms} B={B} ...", flush=True)
        r = solve_case(ms, B, tlimit)
        print(" ->", {k: r.get(k) for k in ("mu_count","mu_density_Midstar","solver_status","verified_alpha_of_optimal_Y")}, flush=True)
        out.append(r)
    import os
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results", "exact_mu.json")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", path)

if __name__ == "__main__":
    main()
