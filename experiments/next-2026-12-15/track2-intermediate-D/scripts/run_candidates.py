"""Candidate mechanisms for intermediate D* (Track 2, experiment 02).

All finite/toy scale (lambda~9-10): scaling and mechanism evidence only.
alpha_lb values are rigorous lower bounds (found independent sets,
re-verified); D_uniform/W_lb are exact-formula computations for the
exhibited uniform candidate on the finite set; optimizer D_cand is a
heuristic candidate value, NOT D*.
"""
import json, math, os, sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capacity_core import (E_uniform, D_uniform, Rmax_ordered, sumset_size,
                           alpha_lb_fast, int_midpoint_pool, W_bracket)

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "results")
os.makedirs(OUT, exist_ok=True)
SEED = 20261215


def metrics(F, label):
    F = sorted(F)
    n = len(F)
    L = F[-1] - F[0] + 1
    ss = sumset_size(F)
    return {"label": label, "n": n, "span": L,
            "sumset": ss, "sumset_over_n": ss / n,
            "D_uniform": D_uniform(F), "Wlb_uniform": 1.0 / E_uniform(F),
            "Wlb_over_span": (1.0 / E_uniform(F)) / L,
            "Rmax_ordered": Rmax_ordered(F), "Rmax_over_n": Rmax_ordered(F) / n,
            "span_density_n/L": n / L}


def greedy_sidon(lo, hi):
    S = []
    sums = set()
    for x in range(lo, hi + 1):
        cand = {2 * x} | {x + s for s in S}
        if len(cand) == len(S) + 1 and not (cand & sums):
            S.append(x)
            sums |= cand
    return S


def main():
    rng = np.random.default_rng(SEED)
    results = {"random_density": [], "inhomogeneous": [],
               "mesoscopic": [], "few_blocks": [], "ap": []}
    md = ["# Candidate mechanisms (toy scale) [Numerical]",
          "", "D_uniform/Wlb are for uniform candidate p on the finite set (exact formulas).",
          "alpha_lb is a rigorous lower bound only. D_cand from optimizer is heuristic."]

    # 1. random density scaling: D_unif ~ 1.5/delta ?
    L = 8000
    md.append("\n## 1. Bernoulli(delta) subsets of [8000]: D_unif vs 1.5/delta")
    md.append("| delta | n | D_unif | 1.5/delta | Rmax/n | Wlb/span |")
    md.append("|---|---|---|---|---|---|")
    for delta in [0.5, 0.25, 0.1, 0.03, 0.01]:
        F = [x for x in range(L) if rng.random() < delta]
        m = metrics(F, f"bern{delta}")
        m["delta"] = delta
        results["random_density"].append(m)
        md.append(f"| {delta} | {m['n']} | {m['D_uniform']:.2f} | {1.5/delta:.1f} | {m['Rmax_over_n']:.3f} | {m['Wlb_over_span']:.3f} |")

    # 2. inhomogeneous vs homogeneous at same total density
    md.append("\n## 2. Inhomogeneous density vs homogeneous (same n approx)")
    md.append("| case | n | D_unif | sumset/n | Rmax/n |")
    md.append("|---|---|---|---|---|")
    base = [x for x in range(L) if rng.random() < 0.0545]
    cases = [("homogeneous q=0.0545", base)]
    inh = []
    for x in range(L):
        q = 0.5 if x < L // 10 else 0.005
        if rng.random() < q:
            inh.append(x)
    cases.append(("inhomogeneous q=0.5 on 10% + 0.005 else", inh))
    inh2 = []
    for x in range(L):
        q = 0.2 if x < L // 2 else 0.02
        if rng.random() < q:
            inh2.append(x)
    cases.append(("inhomogeneous q=0.2/0.02 halves", inh2))
    for label, F in cases:
        m = metrics(F, label)
        results["inhomogeneous"].append(m)
        md.append(f"| {label} | {m['n']} | {m['D_uniform']:.2f} | {m['sumset_over_n']:.2f} | {m['Rmax_over_n']:.3f} |")

    # 3. mesoscopic blocks: periodic aligned vs random positions
    md.append("\n## 3. Mesoscopic blocks (span 8000): periodic vs random positions")
    md.append("| case | n | D_unif | sumset/n | Rmax/n | Wlb/span |")
    md.append("|---|---|---|---|---|---|")
    for (ell, P) in [(16, 64), (4, 64), (1, 64)]:
        k = L // P
        per = [x for x in range(L) if (x % P) < ell]
        m = metrics(per, f"periodic ell={ell} P={P}")
        results["mesoscopic"].append(m)
        md.append(f"| periodic ell={ell} P={P} k={k} | {m['n']} | {m['D_uniform']:.2f} | {m['sumset_over_n']:.2f} | {m['Rmax_over_n']:.3f} | {m['Wlb_over_span']:.3f} |")
        # random positions: k blocks, starts sampled with min gap ell (rejection)
        starts = []
        tries = 0
        occupied = np.zeros(L, bool)
        while len(starts) < k and tries < 200000:
            tries += 1
            s = int(rng.integers(0, L - ell))
            if not occupied[s:s + ell].any():
                occupied[s:s + ell] = True
                starts.append(s)
        rndset = [x for x in range(L) if occupied[x]]
        m2 = metrics(rndset, f"randompos ell={ell} P~{P}")
        results["mesoscopic"].append(m2)
        md.append(f"| randompos ell={ell} k~{len(starts)} | {m2['n']} | {m2['D_uniform']:.2f} | {m2['sumset_over_n']:.2f} | {m2['Rmax_over_n']:.3f} | {m2['Wlb_over_span']:.3f} |")

    # 3b. mesoscopic transition alpha_lb: aligned nested vs +backbone
    md.append("\n## 3b. Mesoscopic source -> nested central target: alpha_lb")
    P, ell_in, ell_out = 64, 32, 10
    X = [x for x in range(L) if (x % P) < ell_in]
    starts = [x for x in range(L) if (x % P) == 0]
    Ydet = []
    for s0 in starts:
        Ydet += list(range(s0 + (ell_in - ell_out) // 2, s0 + (ell_in - ell_out) // 2 + ell_out))
    poolX = int_midpoint_pool(X)
    bb = [x for x in range(L) if rng.random() < 0.08]
    trans = {}
    for label, Y in [("nested blocks only", sorted(set(Ydet) & poolX)),
                     ("nested + Bernoulli(0.08) backbone (in pool)", sorted((set(Ydet) | set(bb)) & poolX))]:
        sz, how, _ = alpha_lb_fast(X, Y, seed=SEED, n_trials=6)
        trans[label] = {"|X|": len(X), "|Y|": len(Y), "alpha_lb": sz, "how": how,
                        "n_blocks_k": len(starts)}
        md.append(f"- {label}: |X|={len(X)}, |Y|={len(Y)}, k={len(starts)} blocks, alpha_lb={sz} ({how})")
    results["mesoscopic_transitions"] = trans

    # 4. few blocks: D_unif <= |F+F|/n <= 2k check
    md.append("\n## 4. Few interval blocks: |F+F|/n <= 2k bound check")
    md.append("| k | n | D_unif | sumset/n | 2k |")
    md.append("|---|---|---|---|---|")
    for k in [2, 4, 8]:
        F = []
        pos = 0
        for j in range(k):
            ln = 300
            F += list(range(pos, pos + ln))
            pos += ln + 700
        m = metrics(F, f"{k} blocks len300")
        results["few_blocks"].append(m)
        md.append(f"| {k} | {m['n']} | {m['D_uniform']:.2f} | {m['sumset_over_n']:.2f} | {2*k} |")

    # 5. Sidon
    md.append("\n## 5. Sidon sets")
    S = greedy_sidon(0, 4000)
    mS = metrics(S, "greedy Sidon in [0,4000]")
    results["sidon"] = {"greedy_in_[0,4000]": mS}
    md.append(f"- greedy Sidon in [0,4000]: |S|={len(S)}, D_unif={mS['D_uniform']:.2f} (s/2={len(S)/2:.1f}), Rmax={mS['Rmax_ordered']}, sumset={mS['sumset']}")
    # Sidon source -> sparse target: alpha_lb fraction
    poolS = int_midpoint_pool(S)
    rng2 = np.random.default_rng(SEED + 7)
    Yt = sorted(rng2.choice(sorted(poolS), size=max(2, len(S) // 3), replace=False).tolist())
    sz, how, _ = alpha_lb_fast(S, Yt, seed=SEED, n_trials=8)
    results["sidon"]["source_to_sparse_target"] = {"|S|": len(S), "|Y|": len(Yt), "alpha_lb": sz, "how": how}
    md.append(f"- Sidon source -> random target |Y|=|S|/3 from pool: alpha_lb={sz} of |S|={len(S)} ({how})")
    # Sidon decoration of a block: W/D with optimizer (heuristic candidate)
    for blen in [200, 1000]:
        F = list(range(blen)) + [x + 2000 for x in S]
        wb = W_bracket(F, do_optimize=True, seed=SEED)
        results["sidon"][f"block{blen}+Sidon"] = {kk: wb[kk] for kk in
            ["n", "span", "sumset_size_|F+F|", "D_uniform", "W_lower_uniform(=1/E_unif)", "W_lower_best", "D_cand"]}
        md.append(f"- block[{blen}] + shifted Sidon({len(S)} pts): n={wb['n']}, D_unif={wb['D_uniform']:.2f}, "
                  f"Wlb_unif={wb['W_lower_uniform(=1/E_unif)']:.0f}, Wlb_best(heur)={wb['W_lower_best']:.0f}, D_cand(heur)={wb['D_cand']:.2f}, |F+F|={wb['sumset_size_|F+F|']}")
        wb0 = W_bracket(list(range(blen)), do_optimize=False)
        md.append(f"  - block alone: D_unif={wb0['D_uniform']:.2f}, Wlb_unif={wb0['W_lower_uniform(=1/E_unif)']:.0f}")

    # 6. APs
    md.append("\n## 6. Arithmetic progressions")
    for (step, Nx) in [(3, 600), (8, 8000)]:
        F = list(range(0, Nx, step))
        m = metrics(F, f"AP step{step} in [0,{Nx})")
        results["ap"].append(m)
        md.append(f"- AP step={step} in [0,{Nx}): n={m['n']}, D_unif={m['D_uniform']:.2f}, Rmax/n={m['Rmax_over_n']:.2f}")
    # residue alpha exact for AP target step3 from interval, small check
    X6 = list(range(600))
    Y6 = list(range(0, 600, 3))
    sz, how, _ = alpha_lb_fast(X6, Y6, seed=SEED, n_trials=4)
    results["ap_residue_check"] = {"X": 600, "APstep3_target": len(Y6), "alpha_lb": sz, "how": how,
                                   "nonmain_residue_class_size": 200}
    md.append(f"- interval[600] -> AP(step3) target: alpha_lb={sz} ({how}); non-main residue class (independent, proved) size=200")
    # periodic union residues mod15 {0,1,2}
    F15 = [x for x in range(8000) if (x % 15) < 3]
    m15 = metrics(F15, "periodic residues mod15<3")
    results["ap"].append(m15)
    md.append(f"- periodic residues mod15 in {{0,1,2}} (duty 0.2): n={m15['n']}, D_unif={m15['D_uniform']:.2f}, sumset/n={m15['sumset_over_n']:.2f}, Rmax/n={m15['Rmax_over_n']:.3f}")

    with open(os.path.join(OUT, "candidates.json"), "w") as fh:
        json.dump(results, fh, indent=1)
    with open(os.path.join(OUT, "candidates.md"), "w") as fh:
        fh.write("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()
