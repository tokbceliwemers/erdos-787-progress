"""CEGIS v3: exists A subset U, |A|=n, M(A)<=k ?
Differences from Track7/R2 cegis: per candidate, clauses are generated from
MANY independent (k+1)-sets (randomized greedy MIS on the candidate graph,
exact witness subsets capped), not only subsets of one max independent set.
Exact alpha per candidate via alpha_fast screening (CP-SAT fallback).
UNSAT (clauses infeasible) => decision UNSAT in universe U (proof, clauses are
necessary conditions). Timeout => inconclusive (never a refutation).
Optional symmetry restriction restricts the search space (labelled in output).
"""
import sys, os, time, itertools, json, random, zlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped
from core import cpsat_alpha
from ortools.sat.python import cp_model

def exact_alpha_fast(A):
    A = sorted(A); adj = build_masks(A)
    rng = random.Random(zlib.crc32(str(A).encode()) & 0xffffffff)
    lb, wit = greedy_lb(adj, A, rng, random_trials=24)
    ub = coloring_ub(adj)
    if lb == ub:
        return lb, list(wit), adj
    a2, w2 = exact_alpha_capped(adj, A, node_cap=300000, incumbent=(lb, tuple(wit)))
    if a2 is None:
        ca, cw, st, bd = cpsat_alpha(A, time_limit=20.0, workers=8)
        if st == "OPTIMAL":
            return ca, list(cw), adj
        return None, list(wit), adj
    return a2, list(w2), adj

def gen_clauses(A, adj, k, W, rng, max_clauses_per_iter=400):
    """Independent (k+1)-sets B of candidate A -> clauses (B, S_B)."""
    clauses = []
    seen_local = set()
    UBset = None  # set in caller universe; computed via A-independent U below as global
    # exact witness subsets (capped)
    if W and len(W) >= k + 1:
        subs = list(itertools.combinations(sorted(W), k + 1))
        rng.shuffle(subs)
        for B in subs[:120]:
            clauses.append(tuple(B))
    # randomized greedy independent sets on candidate graph
    n = len(A)
    deg = [m.bit_count() for m in adj]
    for trial in range(60):
        order = list(range(n)); rng.shuffle(order)
        order.sort(key=lambda v: deg[v] + rng.random() * 6)
        chosen = []; forbidden = 0
        for v in order:
            if not (forbidden >> v) & 1:
                chosen.append(A[v]); forbidden |= (1 << v) | adj[v]
        if len(chosen) >= k + 1:
            subs = list(itertools.combinations(sorted(chosen), k + 1))
            rng.shuffle(subs)
            for B in subs[:8]:
                if len(clauses) >= max_clauses_per_iter: break
                clauses.append(tuple(B))
        if len(clauses) >= max_clauses_per_iter: break
    # dedup preserve order
    out = []
    for B in clauses:
        if B not in seen_local:
            seen_local.add(B); out.append(B)
    return out

def cegis3(U, n, k, total_time=120.0, per_iter_time=10.0, seed=1, workers=8, hint=None, symmetry=False, max_iter=10000, log=True):
    U = list(U); idx = {v: i for i, v in enumerate(U)}; Uset = set(U)
    rng = random.Random(seed)
    t0 = time.time(); clauses = []; seen = set(); history = []
    best_alpha = None; best_host = None
    # seed clauses from hint host witness
    if hint is not None:
        ha, hw, hadj = exact_alpha_fast(hint)
        if ha is not None and ha > k:
            for B in gen_clauses(sorted(hint), hadj, k, hw, rng, max_clauses_per_iter=600):
                S = tuple(sorted({x + y for x, y in itertools.combinations(B, 2) if (x + y) in Uset}))
                key = (B, S)
                if key not in seen: seen.add(key); clauses.append(key)
            history.append({"iter": -1, "seeded_from_hint": True, "hint_alpha": ha, "clauses": len(clauses)})
            if log: print(f" seeded {len(clauses)} clauses from hint alpha={ha}", flush=True)
    for it in range(max_iter):
        if time.time() - t0 > total_time:
            return {"status": "TIMEOUT_TOTAL", "host": best_host, "best_alpha_seen": best_alpha, "iterations": it,
                    "clauses": len(clauses), "elapsed": time.time() - t0, "history": history,
                    "U": [min(U), max(U)], "n": n, "k": k, "symmetry_restricted": symmetry, "seed": seed}
        m = cp_model.CpModel()
        a = [m.NewBoolVar(f"a_{v}") for v in U]
        m.Add(sum(a) == n)
        if symmetry:
            for v in U:
                if v > 0 and -v in idx: m.Add(a[idx[v]] == a[idx[-v]])
        for (B, S) in clauses:
            m.AddBoolOr([a[idx[b]].Not() for b in B] + [a[idx[s]] for s in S])
        if hint is not None:
            hs = set(hint)
            for v in U: m.AddHint(a[idx[v]], 1 if v in hs else 0)
        solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = float(per_iter_time)
        solver.parameters.num_search_workers = int(workers); solver.parameters.random_seed = int(seed + it)
        st = solver.Solve(m); elapsed = time.time() - t0
        if st == cp_model.INFEASIBLE:
            history.append({"iter": it, "status": "INFEASIBLE", "elapsed": elapsed, "clauses": len(clauses)})
            return {"status": "INFEASIBLE", "host": None, "iterations": it + 1, "clauses": len(clauses), "elapsed": elapsed,
                    "history": history, "U": [min(U), max(U)], "n": n, "k": k, "symmetry_restricted": symmetry, "seed": seed,
                    "note": "INFEASIBLE of accumulated necessary clauses => no host in U (with symmetry restriction if set) has M<=k"}
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            history.append({"iter": it, "status": "NOT_SOLVED", "elapsed": elapsed, "clauses": len(clauses)})
            return {"status": "NOT_SOLVED", "host": best_host, "best_alpha_seen": best_alpha, "iterations": it + 1,
                    "clauses": len(clauses), "elapsed": elapsed, "history": history, "U": [min(U), max(U)], "n": n, "k": k,
                    "symmetry_restricted": symmetry, "seed": seed}
        A = [U[i] for i in range(len(U)) if solver.Value(a[i])]
        alpha, W, adj = exact_alpha_fast(A)
        if alpha is None:
            history.append({"iter": it, "status": "CANDIDATE_ALPHA_UNRESOLVED", "elapsed": elapsed, "clauses": len(clauses)})
            # still generate clauses from greedy independent sets if possible: use W (lb witness) subsets of size k+1 if lb>k
            if W and len(W) > k:
                alpha_lb = len(W)
            else:
                return {"status": "CANDIDATE_UNRESOLVED", "host": A, "iterations": it + 1, "clauses": len(clauses),
                        "elapsed": time.time() - t0, "history": history, "U": [min(U), max(U)], "n": n, "k": k,
                        "symmetry_restricted": symmetry, "seed": seed}
        else:
            if best_alpha is None or alpha < best_alpha:
                best_alpha = alpha; best_host = list(A)
        history.append({"iter": it, "status": "SAT_CANDIDATE", "elapsed": elapsed, "candidate_alpha": alpha, "clauses_before": len(clauses)})
        if log: print(f" iter {it} clauses={len(clauses)} alpha={alpha} best={best_alpha} elapsed={elapsed:.1f}s", flush=True)
        if alpha <= k:
            return {"status": "SAT", "host": A, "alpha": alpha, "witness_independent_B": list(W), "iterations": it + 1,
                    "clauses": len(clauses), "elapsed": time.time() - t0, "history": history, "U": [min(U), max(U)], "n": n, "k": k,
                    "symmetry_restricted": symmetry, "seed": seed}
        Bs = gen_clauses(A, adj, k, W, rng)
        added = 0
        for B in Bs:
            S = tuple(sorted({x + y for x, y in itertools.combinations(B, 2) if (x + y) in Uset}))
            key = (B, S)
            if key not in seen:
                seen.add(key); clauses.append(key); added += 1
        if added == 0:
            history.append({"iter": it, "status": "NO_NEW_CLAUSES", "elapsed": time.time() - t0})
            return {"status": "STUCK_NO_NEW_CLAUSES", "host": best_host, "best_alpha_seen": best_alpha, "iterations": it + 1,
                    "clauses": len(clauses), "elapsed": time.time() - t0, "history": history, "U": [min(U), max(U)], "n": n, "k": k,
                    "symmetry_restricted": symmetry, "seed": seed}
    return {"status": "MAXITER", "host": best_host, "best_alpha_seen": best_alpha, "iterations": max_iter, "clauses": len(clauses),
            "elapsed": time.time() - t0, "history": history, "U": [min(U), max(U)], "n": n, "k": k, "symmetry_restricted": symmetry, "seed": seed}

def parse_universe(name):
    if name.startswith("pos"): return list(range(1, int(name[3:]) + 1))
    if name.startswith("sym"): s = int(name[3:]); return list(range(-s, s + 1))
    raise ValueError(name)

if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument("--universe", required=True); p.add_argument("--n", type=int, required=True); p.add_argument("--k", type=int, required=True)
    p.add_argument("--total-time", type=float, default=120); p.add_argument("--per-iter", type=float, default=10)
    p.add_argument("--seed", type=int, default=1); p.add_argument("--symmetry", action="store_true")
    p.add_argument("--hint-host", default=None)
    args = p.parse_args()
    U = parse_universe(args.universe)
    hint = [int(x) for x in args.hint_host.split(",")] if args.hint_host else None
    res = cegis3(U, args.n, args.k, total_time=args.total_time, per_iter_time=args.per_iter, seed=args.seed, symmetry=args.symmetry, hint=hint)
    print(json.dumps(res, indent=2))
