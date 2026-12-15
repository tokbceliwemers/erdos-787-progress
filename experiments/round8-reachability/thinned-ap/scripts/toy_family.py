"""Toy numerics for Round 8 Track B thinned interleaved AP family.

[Toy]/[Numerical-exact] only: literal asymptotic parameters
(A = C0*log(2N)^3, P = k*A^6) are infeasible at toy N (P >> N).
Toy cases use free small primes, free A_cap, and are mechanism checks only.
Greedy outputs are rigorous LOWER bounds on alpha (verified independent
sets); they never certify cheapness.  CP-SAT status is reported verbatim:
OPTIMAL certifies exact alpha for that toy instance only, FEASIBLE gives
a lower bound plus the solver's proven upper bound.

Reproduce: python scripts/toy_family.py
Seed: 20261215 (numpy Generator PCG64 via default_rng).
"""
import json
import math
import os
import statistics
import time

import numpy as np

SEED = 20261215
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "toy_family.json")


def primes_in(P_lo, P_hi, k):
    """First k primes in [P_lo, P_hi] by deterministic sieve."""
    n = P_hi
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:n + 1:step] = b"\x00" * ((n - start) // step + 1)
    return [i for i in range(P_lo, P_hi + 1) if sieve[i]][:k]


def construct(N, primes, rng):
    """APs x==1 (mod p) in [1,N]; X=union; Udot=union of interiors
    (drop first and last point of each AP); F = 1/3-thinning of Udot."""
    Xset = set()
    interiors = []
    for p in primes:
        ap = list(range(1, N + 1, p))
        Xset.update(ap)
        interiors.append(ap[1:-1])  # drop first (=1) and last point
    Udot = sorted(set().union(*[set(x) for x in interiors])) if interiors else []
    flags = rng.random(len(Udot)) < (1.0 / 3.0)
    F = [x for x, keep in zip(Udot, flags) if keep]
    return sorted(Xset), Udot, F, interiors


def check_midpoint_claim(F, Xset, interiors, primes):
    """Deterministic check: every y in F has y-p, y+p in X for some AP
    whose interior contains y. Returns (ok, n_checked)."""
    interior_sets = [set(x) for x in interiors]
    for y in F:
        ok = False
        for j, p in enumerate(primes):
            if y in interior_sets[j] and (y - p) in Xset and (y + p) in Xset:
                ok = True
                break
        if not ok:
            return False, y
    return True, len(F)


def energy_stats(arr_sorted, N):
    """E_unif and D_unif by FFT convolution (integer counts, rounded)."""
    if not arr_sorted:
        return None
    ind = np.zeros(N + 1)
    ind[np.asarray(arr_sorted)] = 1.0
    size = 1
    while size < 2 * (N + 1):
        size *= 2
    # convolution via FFT: |FFT|^2 inverse, then exact integer rounding
    spec = np.fft.rfft(ind, size)
    counts = np.fft.irfft(spec * spec, size)[: 2 * N + 1]
    counts = np.rint(counts).astype(np.int64)
    n = len(arr_sorted)
    s2 = int(sum(int(c) * int(c) for c in counts))
    total = int(counts.sum())
    E = s2 / (n ** 4)
    D = (1.0 / n) / E if E > 0 else float("inf")
    return {"n": n, "sum_r": total, "sum_r2": s2, "E_unif": E, "D_unif": D,
            "sum_r_check_n2": total == n * n}


def rp_diagnostic(F, N, primes, moduli):
    """[Toy pattern check] min residue class count of F per modulus.
    Not the asymptotic (RP) proof: at toy scale any literal
    (2A+1)^{t_R} requirement is either vacuous or crossover."""
    Fnp = np.asarray(F)
    pmax = max(primes)
    out = {}
    for m in moduli:
        counts = np.bincount(Fnp % m, minlength=m)
        ap_scale = N / (m * pmax) / 3.0  # expected thinned AP contribution scale
        out[str(m)] = {
            "min": int(counts.min()),
            "zeros": int((counts == 0).sum()),
            "mean": float(counts.mean()),
            "max": int(counts.max()),
            "ap_thinned_scale_N/(3*m*pmax)": ap_scale,
            "min_over_ap_scale": float(counts.min() / ap_scale) if ap_scale > 0 else None,
        }
    return out


def build_graph(X, F):
    """Adjacency (list of sets) of G(X,F). Edge iff distinct pair midpoint in F."""
    idx = {x: i for i, x in enumerate(X)}
    Xset = set(X)
    adj = [set() for _ in X]
    Xlist = X
    for y in F:
        # partners x < y < x2 or x2 < y < x handled by x in X, x2=2y-x in X, x!=x2
        for x in Xlist:
            x2 = 2 * y - x
            if x2 <= x or x2 not in Xset:
                continue
            i, j = idx[x], idx[x2]
            adj[i].add(j)
            adj[j].add(i)
    nedges = sum(len(a) for a in adj) // 2
    return adj, nedges


def greedy_independent(adj, order):
    chosen = []
    chosen_set = set()
    for v in order:
        if adj[v].isdisjoint(chosen_set):
            chosen.append(v)
            chosen_set.add(v)
    return chosen


def verify_independent(adj, verts):
    s = set(verts)
    return all(adj[v].isdisjoint(s) for v in verts)


def exact_alpha_cpsat(adj, time_limit_s=30.0):
    from ortools.sat.python import cp_model
    n = len(adj)
    model = cp_model.CpModel()
    z = [model.NewBoolVar(f"z_{i}") for i in range(n)]
    for i in range(n):
        for j in adj[i]:
            if j > i:
                model.Add(z[i] + z[j] <= 1)
    model.Maximize(sum(z))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    name = solver.StatusName(status)
    lb = int(round(solver.ObjectiveValue())) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    ub = solver.BestObjectiveBound() if status in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE) else None
    sol = [i for i in range(n) if lb is not None and solver.Value(z[i])] if lb is not None else []
    verified = verify_independent(adj, sol) if sol else None
    return {"status": name, "lb": lb, "proven_ub": ub,
            "solution_verified_independent": verified, "wall_time_s": solver.WallTime()}


def run_case(name, N, primes, seed, exact=False, exact_time=30.0, greedy_trials=20):
    t0 = time.time()
    rng = np.random.default_rng(seed)
    X, Udot, F, interiors = construct(N, primes, rng)
    Xset = set(X)
    claim1_ok, claim1_info = check_midpoint_claim(F, Xset, interiors, primes)
    Fsorted = sorted(F)
    gaps = [b - a for a, b in zip(Fsorted, Fsorted[1:])]
    res = {
        "case": name,
        "N": N,
        "primes": primes,
        "seed": seed,
        "|X|": len(X),
        "|Udot|": len(Udot),
        "|X|-|Udot| (endpoint-only points)": len(X) - len(Udot),
        "|F|": len(F),
        "|F|/|X|": len(F) / len(X) if X else None,
        "|F|/|Udot|": len(F) / len(Udot) if Udot else None,
        "claim1_F_subset_Mid_distinct_X_exact_check": {"ok": bool(claim1_ok), "info": claim1_info},
        "span_F": (max(F) - min(F) + 1) if F else None,
        "maxgap_F": max(gaps) if gaps else None,
        "min_F": min(F) if F else None,
        "max_F": max(F) if F else None,
        "E_unif_F": energy_stats(Fsorted, N),
        "E_unif_X": energy_stats(X, N),
        "D_unif_F_over_k2": None,  # filled below
        "D_unif_X_over_k2": None,
        "construction_s": time.time() - t0,
    }
    k = len(primes)
    if res["E_unif_F"]:
        res["D_unif_F_over_k2"] = res["E_unif_F"]["D_unif"] / (k * k)
    if res["E_unif_X"]:
        res["D_unif_X_over_k2"] = res["E_unif_X"]["D_unif"] / (k * k)
    # component sizes (assigned to smallest interior AP containing point)
    comp = [0] * k
    Fset = set(F)
    for j, inter in enumerate(interiors):
        # handled globally below with assignment; placeholder
        pass
    # assignment
    assigned = []
    seen = set()
    for j, inter in enumerate(interiors):
        pts = [x for x in inter if x not in seen]
        seen.update(pts)
        cnt = sum(1 for x in pts if x in Fset)
        assigned.append({"j": j, "p": primes[j], "|C_j|": len(pts), "F_j": cnt})
    res["components_assigned"] = assigned
    res["RP_diagnostic"] = rp_diagnostic(F, N, primes,
                                         [2, 3, 4, 5, 7, 8, 16, 31, 64, 101, 128, 256, 1000])
    # graph
    tg = time.time()
    adj, nedges = build_graph(X, F)
    res["graph"] = {"vertices_|X|": len(X), "edges": nedges,
                    "build_s": time.time() - tg}
    # greedy lower bounds
    grng = np.random.default_rng(seed + 777)
    best = []
    sizes = []
    for _ in range(greedy_trials):
        order = grng.permutation(len(X)).tolist()
        s = greedy_independent(adj, order)
        assert verify_independent(adj, s)
        sizes.append(len(s))
        if len(s) > len(best):
            best = s
    res["graph"]["greedy_alpha_lb_max"] = len(best)
    res["graph"]["greedy_alpha_lb_trials"] = sizes
    res["graph"]["greedy_best_verified"] = bool(verify_independent(adj, best))
    lam = math.log(2 * N)
    res["toy_scales"] = {
        "lambda=log(2N)": lam,
        "k*lambda^2": k * lam * lam,
        "greedy_lb_over_k_lambda2": len(best) / (k * lam * lam) if best else None,
        "note": "[Toy] asymptotic alpha bound constant (~10^4*k*lambda^2) is vacuous at toy lambda; "
                "comparison is a mechanism scale check only, not a literal parameter test.",
    }
    if exact:
        res["graph"]["cpsat_exact_or_bound"] = exact_alpha_cpsat(adj, exact_time)
    res["total_s"] = time.time() - t0
    return res


def main():
    cases = []
    p_small = primes_in(101, 202, 4)
    # Tiny exact case: aimed at CP-SAT OPTIMAL (status reported verbatim)
    cases.append(run_case("tiny_N2000_p101_k4", 2000, p_small, SEED,
                          exact=True, exact_time=30.0, greedy_trials=30))
    print("tiny done", cases[-1]["|X|"], cases[-1]["|F|"],
          cases[-1]["graph"].get("cpsat_exact_or_bound"), flush=True)
    # Small bracket case: primes ~100, N=20000 (AP size ~198 each);
    # CP-SAT status reported verbatim (OPTIMAL or FEASIBLE bracket).
    cases.append(run_case("small_N20000_p101_k4", 20000, p_small, SEED,
                          exact=True, exact_time=60.0, greedy_trials=30))
    print("small done", cases[-1]["|X|"], cases[-1]["|F|"],
          cases[-1]["graph"].get("cpsat_exact_or_bound"), flush=True)
    # Medium greedy case: N=120000, same primes (siblings' toy scale)
    cases.append(run_case("medium_N120000_p101_k4", 120000, p_small, SEED,
                          exact=False, greedy_trials=20))
    print("medium done", cases[-1]["|X|"], cases[-1]["|F|"],
          cases[-1]["graph"]["greedy_alpha_lb_max"], flush=True)
    # Medium case 2: primes ~1009, k=5, N=240000
    p_med = primes_in(1009, 2018, 5)
    cases.append(run_case("medium2_N240000_p1009_k5", 240000, p_med, SEED,
                          exact=False, greedy_trials=20))
    print("medium2 done", cases[-1]["|X|"], cases[-1]["|F|"],
          cases[-1]["graph"]["greedy_alpha_lb_max"], flush=True)

    out = {
        "note": "[Toy]/[Numerical-exact] mechanism checks at feasible sizes. Literal asymptotic "
                "parameters (A=C0*log(2N)^3, k=ceil(log(2N)/loglog(2N)), P=k*A^6) give P>>N at "
                "toy N and thr<1; toy primes/A_cap are free parameters as in sibling rounds. "
                "Greedy values are rigorous lower bounds on alpha (verified independent sets), "
                "never upper bounds. CP-SAT OPTIMAL (if reported) is exact for that toy instance only.",
        "seed": SEED,
        "cases": cases,
    }
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        json.dump(out, f, indent=2)
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
