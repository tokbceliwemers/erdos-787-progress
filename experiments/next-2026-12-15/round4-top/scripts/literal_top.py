"""Literal TOP falsification check + exact alpha (CP-SAT) for full/empty Y
on 2^s tiles, and verification of the density-cap arithmetic.
Toy/exact finite verification of the parametric family in TOP.md sec.2.
"""
import itertools, json, math, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import box_points, all_sigmas, top_sigmas, verify_independent
from ortools.sat.python import cp_model


def exact_alpha(ms, Ysig):
    pts = box_points(ms)
    n = len(pts)
    Y = set(Ysig)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if tuple(a + b for a, b in zip(pts[i], pts[j])) in Y:
                model.Add(x[i] + x[j] <= 1)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 60.0
    st = solver.Solve(model)
    U = [pts[i] for i in range(n) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and solver.Value(x[i])]
    return {"status": solver.StatusName(st), "alpha": int(round(solver.ObjectiveValue())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None,
            "U_size": len(U), "U_verified": verify_independent(U, Y)}


def main():
    out = {"family": "m_i=2 for all i (s=d), |T|=2^s, A=|T|", "rows": []}
    # density cap: required density (generous |Top|=|T|) = c*ln|T|*2^s/A = c*s*ln2
    for c in [1.0, 0.1, 0.01, 0.001]:
        s_min = math.floor(1.0 / (c * math.log(2))) + 1
        out["rows"] if False else None
        out.setdefault("density_cap_min_s", {})[str(c)] = s_min
    # exact-alpha checks at small s: Y=empty (alpha=|T|=A) and Y=full Mid (alpha=1)
    for s in [2, 3, 4]:
        ms = tuple([2] * s)
        T = 2 ** s
        full = all_sigmas(ms)
        tops = top_sigmas(ms)
        r_empty = exact_alpha(ms, [])
        r_full = exact_alpha(ms, full)
        row = {"s": s, "ms": list(ms), "|T|": T, "A_set_|T|": T,
               "|Top|_our_def": len(tops), "|Mid|": len(full),
               "Y_empty": r_empty, "Y_full": r_full,
               "rhs_count_c=0.01_ln": 0.01 * T * math.log(T) * (2 ** s) / T,
               "rhs_count_c=1_ln": 1.0 * T * math.log(T) * (2 ** s) / T}
        out["rows"].append(row)
        print(row)
    p = Path(__file__).resolve().parent.parent / "results" / "literal_top.json"
    p.write_text(json.dumps(out, indent=2))
    print("wrote", p)
    print("min s with c*s*ln2>1:", out["density_cap_min_s"])


if __name__ == "__main__":
    main()
