"""Round2 Task 3: midpoint chains to completion for best hosts (n=25..64).
Model (construction STATUS sec.1, ../../construction/STATUS.md):
  F0 = host (integers -> Fractions), F_{i+1} subset of distinct-pair midpoints
  of F_i, |F_{i+1}| = ceil(|F_i|/3) (capped at pool size), a_i = alpha(G(F_i,F_{i+1}))
  (midpoint graph), K = sum a_i + terminal cost (|F_last| when target empty;
  loop stops when |F|=1 with terminal cost 1, or pool empty with cost |F|).
Strategies for choosing Y=F_{i+1} at each step:
  uniform        : one seeded uniform sample from the midpoint pool.
  uniform_best20 : best (smallest exact alpha) of 20 seeded uniform samples. (selection labelled)
  topm           : m highest-multiplicity midpoints (ties by value).
  greedy_hitting : iteratively add the highest-multiplicity midpoint of a pair
                   inside a greedily-found large independent set of the current
                   graph, until |Y|=m (heuristic choices; alpha_i then exact).
alpha_i measured EXACTLY where possible: greedy MIS lb + complement-coloring ub
(lb=ub exact), else capped B&B on the midpoint graph, else CP-SAT (20 s).
Per-step method label recorded; if any step is only a feasible-lb, K is a
lower bound and labelled K_lb.
Baselines: (a) interval host of same |F0| in same universe, uniform + greedy;
(b) seeded random host same |F0|/U, uniform (5 trials, median K);
(c) construction-style interval F0=[1..span] (different |F0|, labelled).
Per-step optimal-Y reference (small steps only, |F|<=21, decision CNF from
Track7 chains.optimal_Y, strict caps) recorded where attempted; it does NOT
alter the chain.
Proves nothing asymptotic: n<=64, log^2 ratios are finite-size proxies only.
"""
import sys, os, json, time, random, math, itertools, zlib
from fractions import Fraction
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from alpha_fast import greedy_lb, coloring_ub, exact_alpha_capped, edge_count_masks
from ortools.sat.python import cp_model

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def frac_str(f):
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"

def midpoint_pool(X):
    pool = set()
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            pool.add((X[i] + X[j]) / 2)
    return sorted(pool)

def multiplicities(X):
    cnt = Counter()
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            cnt[(X[i] + X[j]) / 2] += 1
    return cnt

def build_masks_mid(X, Yset):
    n = len(X); adj = [0] * n
    for i in range(n):
        m = 0; xi = X[i]
        for j in range(n):
            if i != j and ((xi + X[j]) / 2) in Yset:
                m |= 1 << j
        adj[i] = m
    return adj

def exact_alpha_mid_fast(X, Y, cpsat_time=20.0):
    X = list(X); Yset = set(Y); adj = build_masks_mid(X, Yset)
    rng = random.Random(777)
    lb, wit = greedy_lb(adj, X, rng, random_trials=24)
    ub = coloring_ub(adj); e = edge_count_masks(adj)
    if lb == ub:
        return {"alpha": lb, "witness": [frac_str(v) for v in wit], "edges": e, "method": "exact greedy+coloring(lb=ub)", "exact": True}
    a2, w2 = exact_alpha_capped(adj, X, node_cap=300000, incumbent=(lb, tuple(wit)))
    if a2 is not None:
        return {"alpha": a2, "witness": [frac_str(v) for v in w2], "edges": e, "method": "exact cappedBB", "exact": True}
    # CP-SAT
    m = cp_model.CpModel(); x = [m.NewBoolVar(f"x{i}") for i in range(len(X))]
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            if ((X[i] + X[j]) / 2) in Yset:
                m.Add(x[i] + x[j] <= 1)
    m.Maximize(sum(x))
    solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = float(cpsat_time)
    solver.parameters.num_search_workers = 8; solver.parameters.random_seed = 3
    st = solver.Solve(m)
    sname = {cp_model.OPTIMAL: "OPTIMAL", cp_model.FEASIBLE: "FEASIBLE"}.get(st, "UNKNOWN")
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        val = int(round(solver.ObjectiveValue()))
        witv = [frac_str(X[i]) for i in range(len(X)) if solver.Value(x[i])]
        bound = float(solver.BestObjectiveBound()) if st == cp_model.FEASIBLE else val
        return {"alpha": val, "witness": witv, "edges": e, "method": f"CP-SAT {sname} bound={bound}", "exact": st == cp_model.OPTIMAL, "cpsat_bound": bound}
    return {"alpha": lb, "witness": [frac_str(v) for v in wit], "edges": e, "method": "FEASIBLE-lb (greedy) CP-SAT failed", "exact": False}

def choose_Y(X, m, strategy, rng):
    pool = midpoint_pool(X); cnt = multiplicities(X)
    if m >= len(pool):
        return list(pool), {"pool_size": len(pool)}
    if strategy == "uniform":
        return sorted(rng.sample(pool, m)), {"pool_size": len(pool)}
    if strategy == "topm":
        Y = sorted(sorted(pool, key=lambda p: (-cnt[p], p))[:m])
        return Y, {"pool_size": len(pool)}
    if strategy == "uniform_best20":
        best = None
        for t in range(20):
            Y = sorted(rng.sample(pool, m))
            sc = exact_alpha_mid_fast(X, Y, cpsat_time=10.0)
            key = (sc["alpha"], -sc["edges"])
            if best is None or key < best[0]:
                best = (key, Y, sc)
        return best[1], {"pool_size": len(pool), "selection": "best of 20 uniform trials by exact alpha"}
    if strategy == "greedy_hitting":
        Y = []; Yset = set()
        while len(Y) < m:
            adj = build_masks_mid(X, Yset)
            lb, wit = greedy_lb(adj, X, rng, random_trials=16)
            wit = list(wit)
            if len(wit) < 2:
                break
            # best pair inside wit by multiplicity
            best_pair = None
            for a, b in itertools.combinations(wit, 2):
                mid = (a + b) / 2
                if mid in Yset: continue
                key = (cnt[mid], rng.random())
                if best_pair is None or key > best_pair[0]:
                    best_pair = (key, mid)
            if best_pair is None:
                break
            Y.append(best_pair[1]); Yset.add(best_pair[1])
        if len(Y) < m:
            rest = [p for p in pool if p not in Yset]
            rng.shuffle(rest)
            Y += rest[: m - len(Y)]
        return sorted(Y), {"pool_size": len(pool), "note": "heuristic greedy hitting rounds; final alpha exact"}
    raise ValueError(strategy)

def optimal_Y_reference(X, m, time_budget=45.0):
    """Per-step optimal alpha reference via decision CNF (Track7 style), small only."""
    X = list(X); pool = midpoint_pool(X); pidx = {p: i for i, p in enumerate(pool)}
    pair_mid = {}
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            pair_mid[(i, j)] = pidx[(X[i] + X[j]) / 2]
    # upper bound from topm
    cnt = multiplicities(X)
    Ytop = sorted(sorted(pool, key=lambda p: (-cnt[p], p))[:m])
    ub_sc = exact_alpha_mid_fast(X, Ytop, cpsat_time=10.0)
    if not ub_sc["exact"]:
        return {"status": "SKIP_topm_not_exact"}
    ub = ub_sc["alpha"]
    t0 = time.time()
    for k in range(0, ub):
        if math.comb(len(X), k + 1) > 80000:
            return {"status": "SKIP_too_many_clauses", "k_tried_below": k, "topm_ub": ub}
        if time.time() - t0 > time_budget:
            return {"status": "TIMEOUT_REF", "topm_ub": ub}
        model = cp_model.CpModel(); y = [model.NewBoolVar(f"y{t}") for t in range(len(pool))]
        model.Add(sum(y) == m)
        for B in itertools.combinations(range(len(X)), k + 1):
            lits = []; seen = set()
            for i, j in itertools.combinations(B, 2):
                t = pair_mid[(i, j)]
                if t not in seen: seen.add(t); lits.append(y[t])
            model.AddBoolOr(lits)
        solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = float(max(5.0, time_budget - (time.time() - t0)))
        solver.parameters.num_search_workers = 8; solver.parameters.random_seed = 5
        st = solver.Solve(model)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return {"status": "OPTIMAL_PER_STEP_REF", "alpha_optimal_per_step": k, "topm_alpha_reference": ub, "seconds": time.time() - t0}
        elif st == cp_model.INFEASIBLE:
            continue
        else:
            return {"status": "NOT_SOLVED_REF", "k_attempted": k, "topm_ub": ub, "seconds": time.time() - t0}
    return {"status": "OPTIMAL_PER_STEP_REF", "alpha_optimal_per_step": ub, "note": "no k<ub feasible; topm optimal", "seconds": time.time() - t0}

def run_chain(F0_ints, label, strategy, seed=1, do_opt_ref=False):
    rng = random.Random(seed)
    F = [Fraction(v) for v in F0_ints]
    steps = []; K = 0; i = 0; t0 = time.time(); all_exact = True
    F0 = list(F)
    while True:
        n = len(F)
        scaled = []
        ok_scale = True
        for v in F:
            s = v * (2 ** i)
            if s.denominator != 1: ok_scale = False; break
            scaled.append(int(s))
        if n <= 1:
            K += n; all_exact = all_exact and True
            steps.append({"i": i, "F_size": n, "F_scaled_x2^i": scaled if ok_scale else None,
                          "F": [frac_str(v) for v in F], "terminal_cost": n, "note": "target empty"})
            break
        pool = midpoint_pool(F)
        if not pool:
            K += n; steps.append({"i": i, "F_size": n, "terminal_cost": n, "note": "empty pool"}); break
        m = min(len(pool), max(1, math.ceil(n / 3)))
        Y, info = choose_Y(F, m, strategy, rng)
        sc = exact_alpha_mid_fast(F, Y)
        all_exact = all_exact and bool(sc["exact"])
        a = sc["alpha"]; K += a
        step = {"i": i, "F_size": n, "F_scaled_x2^i": scaled if ok_scale else None, "F": [frac_str(v) for v in F],
                "pool_size": len(pool), "m_next": m, "strategy": strategy, "a_i": a, "a_method": sc["method"],
                "a_exact": bool(sc["exact"]), "a_witness": sc["witness"], "edges": sc["edges"],
                "F_next": [frac_str(v) for v in Y],
                "F_next_scaled_x2^(i+1)": [int(v * (2 ** (i + 1))) for v in Y]}
        if do_opt_ref and n <= 21:
            step["optimal_Y_reference"] = optimal_Y_reference(F, m)
        steps.append(step)
        F = sorted(Y); i += 1
        if i > 30: break
    D = float(max(F0) - min(F0)) if F0 else 0.0
    return {"label": label, "F0": [int(v) for v in F0_ints], "strategy": strategy, "seed": seed,
            "steps": steps, "K_including_terminal": K, "K_is_exact": all_exact,
            "K_label": "K exact" if all_exact else "K_lb (some a_i only feasible-lb; true K >= this)",
            "elapsed_sec": time.time() - t0, "diameter_F0": D,
            "ratio_logD_over_log2K2": (math.log(D) / (math.log(2 * K) ** 2) if D > 1 and K > 0 else None),
            "note": "finite-size only (n<=64); log ratio is a proxy, not asymptotic evidence"}

def main():
    with open(os.path.join(BASE, "results", "search_results2.json")) as f: S = json.load(f)
    def best(uname, n): return S["universes"][uname]["per_n"][str(n)]["best"]["host"]
    chains = []
    def add_chain(F0, label, strategy, seed=11, opt_ref=False):
        print(f"chain {label} strat={strategy} n0={len(F0)}", flush=True)
        t0 = time.time()
        ch = run_chain(F0, label, strategy, seed=seed, do_opt_ref=opt_ref)
        print(f"  K={ch['K_including_terminal']} exact={ch['K_is_exact']} steps={[(s.get('a_i'), s.get('terminal_cost')) for s in ch['steps']]} {time.time()-t0:.1f}s", flush=True)
        chains.append(ch)
        with open(os.path.join(BASE, "results", "chains2_partial.json"), "w") as f:
            json.dump({"chains": chains}, f, indent=2)
        return ch
    # primary hosts + strategies
    hosts = [
        ("SYM64", 64), ("SYM64", 48), ("SYM64", 32),
        ("POS128", 48), ("POS128", 32),
        ("UNRESTRICTED", 64),
    ]
    for uname, n in hosts:
        A = best(uname, n)
        add_chain(A, f"{uname}-best-n{n}", "greedy_hitting", seed=1100 + n, opt_ref=True)
        add_chain(A, f"{uname}-best-n{n}", "uniform", seed=2200 + n)
        add_chain(A, f"{uname}-best-n{n}", "topm", seed=3300 + n)
        if n <= 48:
            add_chain(A, f"{uname}-best-n{n}", "uniform_best20", seed=4400 + n)
    # baselines: interval same n (SYM centered / POS [1..n]) uniform + greedy
    for label, A0 in [("SYM-interval-n48", list(range(-24, 25))), ("SYM-interval-n64", list(range(-32, 33))[:64]),
                      ("POS-interval-n48", list(range(1, 49))), ("POS-interval-n32", list(range(1, 33)))]:
        # fix SYM n64 interval size
        if len(A0) != int(label.rsplit("n", 1)[1]):
            nn = int(label.rsplit("n", 1)[1]); lo = -(nn // 2); A0 = list(range(lo, lo + nn))
        add_chain(A0, label, "uniform", seed=5500 + len(A0))
        add_chain(A0, label, "greedy_hitting", seed=6600 + len(A0))
    # random host same n/U uniform, 5 trials each for two configs
    rng = random.Random(20261215)
    for uname, U, n in [("SYM64", list(range(-64, 65)), 48), ("POS128", list(range(1, 129)), 48)]:
        for t in range(5):
            A0 = sorted(rng.sample(U, n))
            add_chain(A0, f"random-{uname}-n{n}-trial{t}", "uniform", seed=7700 + 100 * t + n)
    # construction-style interval [1..span] uniform (different |F0| labelled in chain label)
    A64 = best("UNRESTRICTED", 64); span = max(A64) - min(A64) + 1
    add_chain(list(range(1, span + 1)), f"POS-interval-span{span}-of-UNRES-n64 (size differs)", "uniform", seed=8800)
    out = {"chains": chains, "protocol": "m=ceil(|F|/3); strategies uniform/uniform_best20/topm/greedy_hitting; exact alpha_i where labelled; terminal included"}
    with open(os.path.join(BASE, "results", "chains2.json"), "w") as f: json.dump(out, f, indent=2)
    print("DONE chains:", len(chains), flush=True)
    for ch in chains:
        print(ch["label"], ch["strategy"], "K=", ch["K_including_terminal"], "exact=", ch["K_is_exact"], flush=True)

if __name__ == "__main__":
    main()
