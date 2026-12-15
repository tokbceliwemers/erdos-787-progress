"""Minimal |Y cap Top(T)| subject to alpha(G_T)<=A, with Y\\Top = ALL of
Mid(T)\\Top(T) FREE (strongest adversary against TOP: non-Top points cost
nothing and are all present).  Iterative constraint generation:

 master: min sum y_sigma (sigma in Top) s.t. for each generated U (|U|=A+1,
          all pair sums in Top): sum_{sigma in Mid(U)} y_sigma >= 1
 separation: exact max-independent-set via CP-SAT on current Y.
If separation alpha<=A the master optimum is the true minimum (constraints
are necessary; final Y feasible).

Label: [Numerical-exact] for the finite tiles run (CP-SAT OPTIMAL each
separation; master is a pure ILP solved by CP-SAT to optimality).
"""
import itertools, json, math, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import box_points, all_sigmas, top_sigmas, is_top, sigma_of, mid_pairs_U, verify_independent
from ortools.sat.python import cp_model


def mis_exact(pts, Yset, time_limit=30.0):
    n = len(pts)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if sigma_of(pts[i], pts[j]) in Yset:
                model.Add(x[i] + x[j] <= 1)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    st = solver.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, solver.StatusName(st), []
    U = [pts[i] for i in range(n) if solver.Value(x[i])]
    return int(round(solver.ObjectiveValue())), solver.StatusName(st), U


def min_top(ms, A, max_iter=200, verbose=True):
    pts = box_points(ms)
    sigmas = all_sigmas(ms)
    tops = top_sigmas(ms)
    top_index = {s: i for i, s in enumerate(tops)}
    non_top = [s for s in sigmas if not is_top(s, ms)]
    constraints = []   # list of frozensets of top indices (Mid(U))
    seen_U = set()
    y_choice = None
    for it in range(max_iter):
        # master
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"y{i}") for i in range(len(tops))]
        for con in constraints:
            model.Add(sum(y[i] for i in con) >= 1)
        model.Minimize(sum(y))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 30.0
        st = solver.Solve(model)
        assert st == cp_model.OPTIMAL, solver.StatusName(st)
        y_choice = [tops[i] for i in range(len(tops)) if solver.Value(y[i])]
        Yset = set(non_top) | set(y_choice)
        alpha, status, U = mis_exact(pts, Yset)
        if alpha is None:
            return {"error": "separation failed", "status": status}
        if verbose:
            print(f"  iter {it}: master |YTop|={len(y_choice)} alpha={alpha} ({status})")
        if alpha <= A:
            # verify U-independent machinery sanity + record
            assert verify_independent(U, Yset)
            return {"ms": list(ms), "s_support": sum(1 for m in ms if m > 1),
                    "|T|": len(pts), "A": A, "|Top|": len(tops),
                    "min_|YcapTop|": len(y_choice), "density_in_Top": len(y_choice) / len(tops),
                    "iterations": it + 1, "separation_status": status,
                    "top_density_x_A": len(y_choice) / len(tops) * A,
                    "TOP_rhs_density_c1": math.log(len(pts)) * (2 ** sum(1 for m in ms if m > 1)) / A if len(pts) > 1 else 0.0,
                    "log_over_A": math.log(len(pts)) / A if len(pts) > 1 else 0.0,
                    "one_over_A": 1.0 / A,
                    "YTop": [list(t) for t in y_choice]}
        Usub = tuple(sorted(U[:A + 1]))
        if Usub in seen_U:
            return {"error": "repeated U but alpha>A (should not happen)", "ms": list(ms), "A": A}
        seen_U.add(Usub)
        midU = mid_pairs_U(list(Usub))
        # all pair sums must be in Top (else pair would be an edge via non-Top=all)
        assert all(is_top(s, ms) for s in midU), "U not Top-closed!"
        con = frozenset(top_index[s] for s in midU)
        assert con
        constraints.append(con)
    return {"error": "max_iter", "ms": list(ms), "A": A}


CASES = [
    # (ms, A)  -- final list: cases that converged with single-U constraints;
    # (32,6) and (16,4)/8 hit max_iter=200 in exploratory runs (lower bounds
    # on min|YTop| recorded there: master value 4 and 3 resp. at abort).
    ((16,), 4), ((16,), 6), ((32,), 8),
    ((4, 4), 4), ((4, 4), 6), ((8, 4), 6), ((8, 8), 8),
    ((4, 4, 4), 6), ((4, 4, 4), 8),
]


def main():
    sel = sys.argv[1:]  # optional case indices
    cases = [CASES[int(i)] for i in sel] if sel else CASES
    results = []
    for ms, A in cases:
        print(f"case ms={ms} A={A} ...", flush=True)
        t0 = time.time()
        r = min_top(list(ms), A, verbose=False)
        r["seconds"] = round(time.time() - t0, 1)
        print(json.dumps({k: r[k] for k in r if k != "YTop"}, indent=1), flush=True)
        results.append(r)
    p = Path(__file__).resolve().parent.parent / "results" / "minimal_top.json"
    p.write_text(json.dumps(results, indent=2))
    print("wrote", p)


if __name__ == "__main__":
    main()
