"""Toy sweeps for Round5 R5-A. Toy A_cap is free, NOT literal A=C log^3(2N).
Heuristic greedy cover search; rho for each stated cover is exact Fraction.
Run from this folder: python scripts/run_toy.py
"""
import json, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mixcover import *

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "toy.json")
SEED = 20261215

def grouped_intervals(blocks, g):
    iv = []
    for i in range(0, len(blocks), g):
        grp = blocks[i:i+g]
        iv.append((grp[0][0], grp[-1][1]))
    return iv

def evaluate_config(cfg):
    N = cfg["N"]; primes = cfg["orig_primes"]; L = cfg["L"]; b = cfg["b"]
    mode = cfg["mode"]; A_cap = cfg["A_cap"]
    F, blocks, Delta = build_family(N, primes, L, b, mode=mode, seed=SEED)
    met = metrics(F)
    en = uniform_energy(F)
    assert en["sum_r_check"] == en["n2_check"]
    orig_aps = [(p, 1) for p in primes]
    res = {"cfg": cfg, "Delta": Delta, "metrics": met, "energy": en, "covers": {}}
    # natural and grouped
    for g in [1, 2, 4, 8, 16]:
        if g > b: continue
        iv = grouped_intervals(blocks, g)
        st = cover_stats(N, F, orig_aps, iv, A_cap)
        res["covers"][f"natural_group{g}"] = st
    # APs only (invalid cover expected: blocks uncovered)
    st = cover_stats(N, F, orig_aps, [], A_cap)
    # coverage fraction
    U = cover_union(N, orig_aps, [])
    st["frac_F_covered"] = float((F & U).sum() / F.sum())
    res["covers"]["orig_APs_only_invalid"] = st
    # greedy AP completion (forced orig APs, r=0 target)
    cand = [p for p in primes_upto(997) if p >= 3]
    t0 = time.time()
    aps2, iv2, info2 = greedy_ap_completion(N, F, orig_aps, [], cand, max_add=250)
    st2 = cover_stats(N, F, aps2, iv2, A_cap)
    st2["greedy_info"] = info2; st2["greedy_seconds"] = round(time.time()-t0, 2)
    res["covers"]["greedy_AP_completion"] = st2
    # greedy mixed, eff and abs scoring
    for score in ["eff", "abs"]:
        t0 = time.time()
        aps3, iv3, info3 = greedy_mixed(N, F, orig_aps, blocks, cand, score=score)
        st3 = cover_stats(N, F, aps3, iv3, A_cap)
        st3["greedy_info"] = info3; st3["greedy_seconds"] = round(time.time()-t0, 2)
        st3["added_AP_moduli_sample"] = [m for m, a in aps3[len(orig_aps):]][:20]
        res["covers"][f"greedy_mixed_{score}"] = st3
    # heuristic minimum rho among valid completed covers found
    rhos = []
    for name, st in res["covers"].items():
        if st.get("covered") and st.get("rho") is not None:
            rhos.append((st["rho"], name))
    res["heuristic_min_rho"] = (min(rhos)[0] if rhos else None)
    res["heuristic_min_rho_cover"] = (min(rhos)[1] if rhos else None)
    return res

def main():
    base = {"N": 240000, "orig_primes": [101, 103, 107, 109], "L": 32, "b": 120,
            "mode": "random", "A_cap": 10}
    configs = []
    for b in [10, 30, 60, 120, 240]:
        c = dict(base); c["b"] = b; configs.append(c)
    for L in [8, 128]:
        c = dict(base); c["L"] = L; configs.append(c)
    c = dict(base); c["mode"] = "periodic"; configs.append(c)
    out = []
    for c in configs:
        print("config", c, flush=True)
        r = evaluate_config(c)
        print("  n=", r["metrics"]["n"], "D_unif=", round(r["energy"]["D_unif"], 3),
              "heur_min_rho=", r["heuristic_min_rho"], r["heuristic_min_rho_cover"], flush=True)
        out.append(r)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        json.dump({"seed": SEED, "toy_note": "A_cap free parameter (10), NOT literal C*log(2N)^3; greedy search heuristic; rho exact Fraction per stated cover; literal asymptotic regime infeasible at toy N (see analytic_scaling.py).",
                   "configs": out}, f, indent=2)
    print("wrote", OUT)

if __name__ == "__main__":
    main()
