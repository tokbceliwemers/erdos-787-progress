"""Round2 Task 1 (continued): annealing + 1-swap polish in bounded universes.
Scorer: alpha_fast screening (greedy lb / coloring ub; lb=ub exact; else capped
B&B node_cap=8000; if capped fails the anneal score uses ub (pessimistic) and
the candidate is NOT recorded as an exact best). Exact bests recorded only from
lb=ub or capped-B&B-exact evaluations. Symmetric mode (SYM universes): moves
swap a +-pair (and optionally toggle 0 when parity allows), keeping A symmetric.
Seeds fixed per case. Each case time-boxed; timings logged. Improvements update
results/search_results2.json bests + instance files and are logged in
results/anneal_results.json.
"""
import sys, os, json, time, hashlib, random, zlib, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped, edge_count_masks

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def sha256_obj(o):
    return hashlib.sha256(json.dumps(o, sort_keys=True).encode()).hexdigest()

def score_exactish(A, rng):
    """Return dict with lb, ub, alpha (exact or None), witness, edges, score_alpha (alpha or ub)."""
    A = sorted(A)
    adj = build_masks(A)
    lb, wit = greedy_lb(adj, A, rng, random_trials=10)
    ub = coloring_ub(adj)
    e = edge_count_masks(adj)
    if lb == ub:
        return {"alpha": lb, "witness": list(wit), "edges": e, "lb": lb, "ub": ub, "score": lb, "exact": True}
    a2, w2 = exact_alpha_capped(adj, A, node_cap=8000, incumbent=(lb, tuple(wit)))
    if a2 is None:
        return {"alpha": None, "witness": list(wit), "edges": e, "lb": lb, "ub": ub, "score": ub, "exact": False}
    return {"alpha": a2, "witness": list(w2), "edges": e, "lb": lb, "ub": ub, "score": a2, "exact": True}

def anneal(U, n, init, seed, seconds=20.0, symmetric=False):
    rng = random.Random(seed)
    U = list(U); Uset = set(U)
    cur = sorted(init)
    cur_sc = score_exactish(cur, rng)
    cur_key = (cur_sc["score"], -cur_sc["edges"])
    best_exact = None
    if cur_sc["exact"]:
        best_exact = {"host": list(cur), "alpha": cur_sc["alpha"], "witness": cur_sc["witness"], "edges": cur_sc["edges"]}
    evals = 1; t0 = time.time()
    def rand_move(host):
        host = list(host); S = set(host)
        if symmetric:
            # swap a +-pair (or 0) with a +-pair outside (or 0)
            pairs = []
            seen = set()
            for v in host:
                if v == 0: pairs.append((0,))
                elif v > 0 and -v in S and v not in seen:
                    pairs.append((v, -v)); seen.add(v); seen.add(-v)
            singles = [v for v in host if v != 0 and -v not in S]
            out_opts = pairs + [(v,) for v in singles]
            if not out_opts: return host
            out = rng.choice(out_opts)
            # candidate incoming pairs/singletons
            in_opts = []
            for v in U:
                if v > 0 and v not in S and -v not in S: in_opts.append((v, -v))
            if 0 not in S: in_opts.append((0,))
            for v in U:
                if v not in S and -v in S: in_opts.append((v,))  # would break symmetry: skip actually
            in_opts = [o for o in in_opts if len(o) == 1 and o[0] == 0 or len(o) == 2]
            if not in_opts: return host
            inn = rng.choice(in_opts)
            if len(out) != len(inn):
                # pair<->zero swap changes size by1: only allow if size stays n (it won't) -> adjust with extra single
                return host
            newS = (S - set(out)) | set(inn)
            return sorted(newS)
        else:
            swaps = 1 if rng.random() > 0.15 else 2
            newS = set(host)
            for _ in range(swaps):
                if not newS: break
                out = rng.choice(sorted(newS))
                inn = rng.choice([v for v in U if v not in newS])
                newS.remove(out); newS.add(inn)
            return sorted(newS)
    it = 0
    while time.time() - t0 < seconds:
        it += 1
        frac = (time.time() - t0) / seconds
        T = 1.2 * (1 - frac) + 0.05
        cand = rand_move(cur)
        if len(cand) != n or len(set(cand)) != n:
            continue
        sc = score_exactish(cand, rng); evals += 1
        key = (sc["score"], -sc["edges"])
        if key <= cur_key or rng.random() < math.exp(-(key[0] * 1000 + key[1] - (cur_key[0] * 1000 + cur_key[1])) / max(T * 1000, 1e-9)):
            cur = cand; cur_key = key; cur_sc = sc
        if sc["exact"]:
            rec = {"host": cand, "alpha": sc["alpha"], "witness": sc["witness"], "edges": sc["edges"]}
            if best_exact is None or (rec["alpha"], -rec["edges"]) < (best_exact["alpha"], -best_exact["edges"]):
                best_exact = rec
    return {"best_exact": best_exact, "evals": evals, "seconds": time.time() - t0, "seed": seed, "symmetric": symmetric}

def polish(U, host, max_rounds=4, symmetric=False):
    """Exhaustive 1-swap (or pair-swap if symmetric) improvement with exact scoring.
    For symmetric mode, swaps are pair<->pair (size preserving)."""
    U = list(U); rng = random.Random(999)
    best = sorted(host)
    bsc = score_exactish(best, rng)
    assert bsc["exact"], "polish start must be exact-scored"
    best_key = (bsc["alpha"], -bsc["edges"]); best_rec = {"host": best, "alpha": bsc["alpha"], "witness": bsc["witness"], "edges": bsc["edges"]}
    evals = 0; t0 = time.time()
    for r in range(max_rounds):
        improved = None; improved_key = best_key
        S = set(best)
        if symmetric:
            out_opts = []
            seen = set()
            for v in best:
                if v > 0 and -v in S and v not in seen:
                    out_opts.append((v, -v)); seen.add(v); seen.add(-v)
            in_opts = [(v, -v) for v in U if v > 0 and v not in S and -v not in S]
            moves = [(o, i) for o in out_opts for i in in_opts]
        else:
            moves = [((o,), (i,)) for o in best for i in U if i not in S]
        for out, inn in moves:
            cand = sorted((S - set(out)) | set(inn))
            if len(cand) != len(best): continue
            sc = score_exactish(cand, rng); evals += 1
            if not sc["exact"]: continue
            key = (sc["alpha"], -sc["edges"])
            if key < improved_key:
                improved_key = key; improved = {"host": cand, "alpha": sc["alpha"], "witness": sc["witness"], "edges": sc["edges"]}
        if improved is None:
            break
        best_rec = improved; best = improved["host"]; best_key = improved_key; S = set(best)
    return {"best": best_rec, "evals": evals, "seconds": time.time() - t0, "rounds_done": r + 1}

CASES = [
    # (universe, n, seconds, symmetric, seed)
    ("SYM64", 64, 25.0, True, 6464),
    ("SYM64", 63, 20.0, False, 6463),
    ("SYM48", 64, 20.0, True, 4864),
    ("SYM48", 62, 20.0, True, 4862),
    ("SYM48", 60, 20.0, True, 4860),
    ("POS128", 64, 20.0, False, 12864),
    ("POS128", 56, 20.0, False, 12856),
    ("POS128", 48, 20.0, False, 12848),
    ("POS128", 40, 20.0, False, 12840),
    ("POS128", 32, 20.0, False, 12832),
    ("POS128", 25, 20.0, False, 12825),
    ("POS64", 40, 20.0, False, 6440),
    ("POS64", 32, 20.0, False, 6432),
    ("POS64", 25, 20.0, False, 6425),
    ("SYM32", 64, 20.0, False, 3264),
    ("SYM32", 52, 20.0, False, 3252),
    ("SYM32", 44, 20.0, False, 3244),
    ("POS96", 64, 20.0, False, 9664),
    ("POS96", 48, 20.0, False, 9648),
]

def universe_list(uname):
    if uname.startswith("POS"): return list(range(1, int(uname[3:]) + 1))
    if uname.startswith("SYM"): s = int(uname[3:]); return list(range(-s, s + 1))
    raise ValueError(uname)

def main():
    with open(os.path.join(BASE, "results", "search_results2.json")) as f: S = json.load(f)
    out = {"cases": [], "protocol": "anneal (seeded from current best) + exhaustive 1-swap polish; exact-only bests recorded"}
    outpath = os.path.join(BASE, "results", "anneal_results.json")
    if os.path.exists(outpath):
        try: out = json.load(open(outpath))
        except Exception: pass
    done = {(c["universe"], c["n"]) for c in out.get("cases", [])}
    t_global = time.time()
    for uname, n, secs, sym, seed in CASES:
        if (uname, n) in done:
            print(f"skip {uname} n={n}", flush=True); continue
        U = universe_list(uname)
        cur_best = S["universes"][uname]["per_n"][str(n)]["best"]
        init = cur_best["host"]
        print(f"anneal {uname} n={n} sym={sym} seed={seed} init_alpha={cur_best['alpha']} init={init}", flush=True)
        t0 = time.time()
        res = anneal(U, n, init, seed=seed, seconds=secs, symmetric=sym)
        print(f" anneal best_exact={res['best_exact']['alpha'] if res['best_exact'] else None} evals={res['evals']} {time.time()-t0:.1f}s", flush=True)
        start_host = res["best_exact"]["host"] if res["best_exact"] else init
        pol = polish(U, start_host, max_rounds=4, symmetric=sym)
        print(f" polish best={pol['best']['alpha']} evals={pol['evals']} {pol['seconds']:.1f}s host={pol['best']['host']}", flush=True)
        rec_case = {"universe": uname, "n": n, "symmetric": sym, "seed": seed, "anneal_seconds_budget": secs,
                    "anneal_evals": res["evals"], "anneal_best": res["best_exact"], "polish": pol,
                    "init_alpha": cur_best["alpha"], "elapsed_sec": time.time() - t0}
        # compare candidates
        for label, cand in [("anneal", res["best_exact"]), ("polish", pol["best"])]:
            if cand and (cand["alpha"], -cand["edges"]) < (cur_best["alpha"], -cur_best["edges"]):
                newbest = {"host": cand["host"], "alpha": cand["alpha"], "witness": cand["witness"], "edges": cand["edges"],
                           "method": f"anneal2-{label} (sym={sym}, seed={seed})"}
                S["universes"][uname]["per_n"][str(n)]["best"] = newbest
                inst = {"universe": uname, "U_min": min(U), "U_max": max(U), "n": n, "A": cand["host"],
                        "M_alpha_exact_screened": cand["alpha"], "witness_B": cand["witness"], "edges": cand["edges"], "method": newbest["method"]}
                inst["sha256"] = sha256_obj({k: v for k, v in inst.items() if k != "sha256"})
                json.dump(inst, open(os.path.join(BASE, "instances", f"best_{uname}_n{n:02d}.json"), "w"), indent=2)
                print(f"  IMPROVED {uname} n={n}: {cur_best['alpha']}->{cand['alpha']} via {label}", flush=True)
                cur_best = newbest
        out["cases"].append(rec_case)
        with open(os.path.join(BASE, "results", "search_results2.json"), "w") as f: json.dump(S, f, indent=2)
        with open(outpath, "w") as f: json.dump(out, f, indent=2)
    out["total_seconds"] = time.time() - t_global
    with open(outpath, "w") as f: json.dump(out, f, indent=2)
    print("DONE", out["total_seconds"], flush=True)
    for uname in sorted(S["universes"]):
        vals = []
        for n in range(25, 65):
            b = S["universes"][uname]["per_n"].get(str(n), {}).get("best")
            vals.append(b["alpha"] if b else None)
        print(uname, vals, flush=True)

if __name__ == "__main__":
    main()
