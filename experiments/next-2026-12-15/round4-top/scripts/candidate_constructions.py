"""Improved-candidate toys (Task 3): GAP_2 / GAP_3 centre boxes (l=1),
Y sampled from delta = base + prioritised (support-1 column + global top)
allocations, same |Y| budget for uniform and literal-fractal comparators.
Exact alpha by CP-SAT; exhibited U inside corner sub-box (greedy, verified);
best tile greedy.  [Numerical-exact] alpha; [Numerical] greedy lower bounds.
Toy distortion: d=2,3 and A_toy free (not literal A=C*lambda^3)."""
import itertools, json, math, random, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import box_points, all_sigmas, top_interval, sigma_of, verify_independent
from ortools.sat.python import cp_model


def top_at_shape(sigma, ks, sides):
    """sigma in Top(T) for some tile T of partition shape `sides`?"""
    for i in range(len(ks)):
        m = sides[i]; s = sigma[i]
        o = (s // (2 * m)) * m
        if s > 2 * o + 2 * m - 2:
            return False
        lo, hi = top_interval(m)
        if not (2 * o + lo <= s <= 2 * o + hi):
            return False
    return True


def shapes_all(ks):
    choices = []
    for k in ks:
        ch = []; m = 1
        while m <= k:
            ch.append(m); m *= 2
        choices.append(ch)
    return list(itertools.product(*choices))


def build_delta(ks, profile, target, rng):
    sigmas = all_sigmas(ks)
    n = 1
    for k in ks: n *= k
    shapes = shapes_all(ks)
    support1 = [sh for sh in shapes if sum(1 for m in sh if m > 1) == 1]
    global_shape = tuple(ks)
    if profile == "uniform":
        delta = [0.0] * len(sigmas); used = []
    elif profile == "improved":
        used = support1 + [global_shape]
        delta = [0.0] * len(sigmas)
        for sh in used:
            eps = 0.03 if sh != global_shape else 0.06
            for idx, sg in enumerate(sigmas):
                if top_at_shape(sg, ks, sh):
                    delta[idx] += eps
    elif profile == "fractal_all":
        used = shapes
        delta = [0.0] * len(sigmas)
        for sh in shapes:
            eps = 0.012
            for idx, sg in enumerate(sigmas):
                if top_at_shape(sg, ks, sh):
                    delta[idx] += eps
    else:
        raise ValueError(profile)
    # bisection on base q0 to hit expected |Y| = target
    lo, hi = 0.0, 1.0
    for _ in range(50):
        mid = (lo + hi) / 2
        exp_size = sum(min(1.0, d + mid) for d in delta)
        if exp_size < target: lo = mid
        else: hi = mid
    q0 = (lo + hi) / 2
    Y = [sg for idx, sg in enumerate(sigmas) if rng.random() < min(1.0, delta[idx] + q0)]
    return Y, {"q0": q0, "shapes_used": len(used), "expected": sum(min(1.0, d + q0) for d in delta)}


def exact_alpha(pts, Yset):
    n = len(pts)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if sigma_of(pts[i], pts[j]) in Yset:
                model.Add(x[i] + x[j] <= 1)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = 120.0
    st = solver.Solve(model)
    U = [pts[i] for i in range(n) if solver.Value(x[i])] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else []
    return {"status": solver.StatusName(st),
            "alpha": int(round(solver.ObjectiveValue())) if U else None,
            "U": [list(u) for u in U], "verified": verify_independent(U, Yset)}


def greedy_in(pts, Yset, rng, trials=120):
    best = []
    for _ in range(trials):
        order = list(pts); rng.shuffle(order)
        U = []
        for p in order:
            if all(sigma_of(p, q) not in Yset for q in U):
                U.append(p)
        if len(U) > len(best): best = U
    return best


def run_case(ks, seed=20261215):
    pts = box_points(ks)
    n = len(pts)
    target = n // 3
    out = {"ks": list(ks), "n": n, "target_|Y|": target, "profiles": {}}
    for profile in ["uniform", "improved", "fractal_all"]:
        rng = random.Random(seed)
        Y, info = build_delta(ks, profile, target, rng)
        Yset = set(Y)
        ex = exact_alpha(pts, Yset)
        # corner sub-box: low quarter per coord (side max(2,k//4))
        corner_ranges = [range(max(2, k // 4)) for k in ks]
        corner = list(itertools.product(*corner_ranges))
        Uc = greedy_in(corner, Yset, rng)
        # central intermediate tile: tile containing centre, sides k//2
        ranges = []
        for k in ks:
            h = k // 2
            ranges.append(range(h // 2, h // 2 + h))
        ctile = list(itertools.product(*ranges))
        Ut = greedy_in(ctile, Yset, rng)
        # parity transversal greedy (one per parity class, then prune)
        classes = {}
        for p in pts: classes.setdefault(tuple(c % 2 for c in p), []).append(p)
        best_par = []
        for _ in range(60):
            chosen = [rng.choice(v) for v in classes.values()]
            U = []
            for p in chosen:
                if all(sigma_of(p, q) not in Yset for q in U): U.append(p)
            if len(U) > len(best_par): best_par = U
        out["profiles"][profile] = {
            "info": info, "|Y|": len(Y), "exact_alpha": ex["alpha"], "exact_status": ex["status"],
            "exact_U_verified": ex["verified"],
            "corner_box": {"size": len(corner), "greedy_alpha_lb": len(Uc),
                           "U_verified": verify_independent(Uc, Yset), "U": [list(u) for u in Uc]},
            "central_tile_half": {"size": len(ctile), "greedy_alpha_lb": len(Ut),
                                  "U_verified": verify_independent(Ut, Yset)},
            "parity_transversal_lb": len(best_par),
        }
        print(profile, "|Y|=", len(Y), "alpha_exact=", ex["alpha"], ex["status"],
              "corner_lb=", len(Uc), "tile_lb=", len(Ut), "parity_lb=", len(best_par), flush=True)
    return out


def main():
    cases = [(8, 8), (4, 4, 4), (16, 8)]
    if len(sys.argv) > 1:
        cases = [cases[int(i)] for i in sys.argv[1:]]
    results = []
    for ks in cases:
        print("case", ks, flush=True)
        results.append(run_case(ks))
    p = Path(__file__).resolve().parent.parent / "results" / "candidate_toys.json"
    p.write_text(json.dumps(results, indent=2))
    print("wrote", p)


if __name__ == "__main__":
    main()
