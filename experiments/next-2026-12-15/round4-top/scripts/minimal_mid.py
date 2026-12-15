"""Min |Y| subseteq Mid(C) (ALL sums counted, no free outside) s.t. alpha<=B
on box C.  Iterative constraint generation with greedy multi-constraints +
exact CP-SAT separation.  [Numerical-exact] for finished cases.

This is the central-box problem from TOP.md sec.3: for T with sides 2*m_i,
Top(T) (shifted) = Mid(C), density in Top(T) = |Y|/|Mid(C)|.
"""
import itertools, json, math, random, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import box_points, all_sigmas, sigma_of, mid_pairs_U, verify_independent
from ortools.sat.python import cp_model


def mis_exact(pts, Yset, time_limit=60.0):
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
    return int(round(solver.ObjectiveValue())), solver.StatusName(st), [pts[i] for i in range(n) if solver.Value(x[i])]


def greedy_U(pts, Yset, rng, trials=60):
    best = []
    for _ in range(trials):
        order = list(pts); rng.shuffle(order)
        U = []
        for p in order:
            if all(sigma_of(p, q) not in Yset for q in U):
                U.append(p)
        if len(U) > len(best):
            best = U
    return best


def min_mid(ms, B, max_rounds=60, seed=20261215):
    rng = random.Random(seed)
    pts = box_points(ms)
    sigmas = all_sigmas(ms)
    idx = {s: i for i, s in enumerate(sigmas)}
    constraints = []
    seen = set()
    def add_from_U(U):
        added = 0
        if len(U) < B + 1: return 0
        # several random (B+1)-subsets + the first B+1
        cand = [tuple(sorted(U[:B + 1]))]
        for _ in range(2):
            cand.append(tuple(sorted(rng.sample(U, B + 1))))
        for sub in cand:
            if sub in seen: continue
            seen.add(sub)
            con = frozenset(idx[s] for s in mid_pairs_U(list(sub)))
            if con:
                constraints.append(con); added += 1
        return added
    for rnd in range(max_rounds):
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"y{i}") for i in range(len(sigmas))]
        for con in constraints:
            model.Add(sum(y[i] for i in con) >= 1)
        model.Minimize(sum(y))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 120.0
        st = solver.Solve(model)
        assert st in (cp_model.OPTIMAL, cp_model.FEASIBLE), solver.StatusName(st)
        master_status = solver.StatusName(st)
        Ychoice = [sigmas[i] for i in range(len(sigmas)) if solver.Value(y[i])]
        Yset = set(Ychoice)
        U = greedy_U(pts, Yset, rng)
        added = add_from_U(U) if len(U) > B else 0
        print(f"  round {rnd}: |Y|={len(Ychoice)} greedy_alpha_lb={len(U)} added={added} ncon={len(constraints)}", flush=True)
        if added:
            continue
        alpha, status, Ux = mis_exact(pts, Yset)
        print(f"    exact alpha={alpha} ({status})", flush=True)
        if alpha is None:
            return {"error": "sep fail", "status": status}
        assert verify_independent(Ux, Yset)
        if alpha <= B:
            s = sum(1 for m in ms if m > 1)
            return {"C_sides": list(ms), "s": s, "|C|": len(pts), "B": B,
                    "|Mid(C)|": len(sigmas), "min_|Y|": len(Ychoice),
                    "density_in_Mid": len(Ychoice) / len(sigmas),
                    "density_x_B": len(Ychoice) / len(sigmas) * B,
                    "log|C|": math.log(len(pts)) if len(pts) > 1 else 0.0,
                    "rounds": rnd + 1, "sep_status": status, "master_final_status": master_status,
                    "exact_minimum": master_status == "OPTIMAL",
                    "Y": [list(t) for t in Ychoice]}
        add_from_U(Ux)
    return {"error": "max_rounds", "C_sides": list(ms), "B": B,
            "master_last_|Y|_lower_bound_on_min": len(Ychoice),
            "|Mid(C)|": len(sigmas),
            "density_lb_x_B": len(Ychoice) / len(sigmas) * B}


CASES = [((16,), 8), ((32,), 12), ((4, 4), 6), ((8, 8), 12), ((8, 8), 16),
         ((4, 4, 4), 12), ((4, 4, 4), 16)]


def main():
    sel = sys.argv[1:]
    cases = [CASES[int(i)] for i in sel] if sel else CASES
    out = []
    for ms, B in cases:
        print(f"case C={ms} B={B}", flush=True)
        t0 = time.time()
        r = min_mid(list(ms), B)
        r["seconds"] = round(time.time() - t0, 1)
        print(json.dumps({k: r[k] for k in r if k != "Y"}, indent=1), flush=True)
        out.append(r)
    p = Path(__file__).resolve().parent.parent / "results" / "minimal_mid.json"
    p.write_text(json.dumps(out, indent=2))
    print("wrote", p)


if __name__ == "__main__":
    main()
