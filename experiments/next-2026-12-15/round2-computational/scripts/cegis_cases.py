"""Targeted CEGIS v3 decision attempts on remaining gaps (time-boxed).
Each case: exists A in U, |A|=n, M(A)<=k ? with k = current_best-1 (or g-1).
SAT adds a verified host (exact alpha rechecked) and updates search_results2.
INFEASIBLE proves no such host in that universe (symmetry-restricted if flagged).
TIMEOUT/NOT_SOLVED is inconclusive (never a refutation).
"""
import sys, os, json, time, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cegis3 import cegis3, parse_universe
from alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped, edge_count_masks
import random, zlib

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def sha256_obj(o):
    return hashlib.sha256(json.dumps(o, sort_keys=True).encode()).hexdigest()

def exact_alpha(A):
    A = sorted(A); adj = build_masks(A)
    rng = random.Random(zlib.crc32(str(A).encode()) & 0xffffffff)
    lb, wit = greedy_lb(adj, A, rng, random_trials=24); ub = coloring_ub(adj); e = edge_count_masks(adj)
    if lb == ub: return lb, list(wit), e
    a2, w2 = exact_alpha_capped(adj, A, node_cap=300000, incumbent=(lb, tuple(wit)))
    if a2 is None: return None, list(wit), e
    return a2, list(w2), e

CASES = [
    # (universe_label, U_name, n, k_target, total_time, symmetry, seed)
    ("SYM64", "sym64", 64, 9, 150.0, False, 101),
    ("SYM48", "sym48", 64, 9, 120.0, False, 102),
    ("SYM48", "sym48", 60, 8, 90.0, True, 103),
    ("POS128", "pos128", 25, 6, 90.0, False, 104),
    ("SYM32", "sym32", 44, 7, 90.0, False, 105),
    ("SYM64", "sym64", 60, 7, 90.0, True, 106),
]

def main():
    with open(os.path.join(BASE, "results", "search_results2.json")) as f: S = json.load(f)
    out = {"cases": []}
    outpath = os.path.join(BASE, "results", "cegis_cases.json")
    if os.path.exists(outpath):
        try: out = json.load(open(outpath))
        except Exception: pass
    done = {(c["universe"], c["n"], c["k"]) for c in out.get("cases", [])}
    t_global = time.time()
    for uname, uname_cli, n, k, tot, sym, seed in CASES:
        if (uname, n, k) in done:
            print(f"skip {uname} n={n} k={k}", flush=True); continue
        U = parse_universe(uname_cli)
        cur = S["universes"][uname]["per_n"][str(n)]["best"]
        print(f"CEGIS {uname} n={n} k={k} (current best {cur['alpha']}) sym={sym} tot={tot}s seed={seed}", flush=True)
        t0 = time.time()
        res = cegis3(U, n, k, total_time=tot, per_iter_time=12.0, seed=seed, hint=cur["host"], symmetry=sym, log=True)
        rec = {"universe": uname, "U": [min(U), max(U)], "n": n, "k": k, "symmetry_restricted": sym, "seed": seed,
               "status": res["status"], "iterations": res.get("iterations"), "clauses": res.get("clauses"),
               "elapsed_sec": time.time() - t0, "best_alpha_seen": res.get("best_alpha_seen"), "host": res.get("host"),
               "current_best_before": cur["alpha"], "hint_host": cur["host"]}
        print(f" -> {res['status']} best_seen={res.get('best_alpha_seen')} host={res.get('host')} elapsed={time.time()-t0:.1f}s", flush=True)
        if res["status"] == "SAT" and res.get("host"):
            a, w, e = exact_alpha(res["host"])
            rec["alpha_verified"] = a; rec["witness"] = w; rec["edges"] = e
            if a is not None and a < cur["alpha"]:
                newbest = {"host": res["host"], "alpha": a, "witness": w, "edges": e,
                           "method": f"CEGIS3 decision k={k} sym={sym} seed={seed} (alpha verified exact)"}
                S["universes"][uname]["per_n"][str(n)]["best"] = newbest
                inst = {"universe": uname, "U_min": min(U), "U_max": max(U), "n": n, "A": res["host"],
                        "M_alpha_exact_screened": a, "witness_B": w, "edges": e, "method": newbest["method"]}
                inst["sha256"] = sha256_obj({kk: vv for kk, vv in inst.items() if kk != "sha256"})
                json.dump(inst, open(os.path.join(BASE, "instances", f"best_{uname}_n{n:02d}.json"), "w"), indent=2)
                print(f"  IMPROVED {uname} n={n}: {cur['alpha']}->{a}", flush=True)
        out["cases"].append(rec)
        with open(os.path.join(BASE, "results", "search_results2.json"), "w") as f: json.dump(S, f, indent=2)
        with open(outpath, "w") as f: json.dump(out, f, indent=2)
    out["total_seconds"] = time.time() - t_global
    with open(outpath, "w") as f: json.dump(out, f, indent=2)
    print("DONE", out["total_seconds"], flush=True)

if __name__ == "__main__":
    main()
