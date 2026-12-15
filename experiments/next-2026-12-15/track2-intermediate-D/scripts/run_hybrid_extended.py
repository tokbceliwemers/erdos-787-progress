"""Toy-scale extended hybrid schedules (Track 2, experiment 01).

Feasible-N caveat (labelled in every output): N=8000 gives
lambda=log(2N)=9.68, A=lambda^3~=907 comparable to layer sizes, and the
literal retention threshold N/(8A^2) < 1 <= W. Finite runs therefore
test SCALING (W_i/N constant vs decaying, D_i, alpha_lb growth, ratios,
uncovered midpoints), never a literal finite defeat of retention (R).
All alpha values are FOUND independent sets (rigorous lower bounds) or
exact gap-lemma counts; no alpha upper bound is claimed for toys.
Definitional layers are trimmed to the realised integer-midpoint pool.
"""
import json, math, os, sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capacity_core import (E_of_p, W_bracket, alpha_lb_fast,
                           int_midpoint_pool)

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "results")
os.makedirs(OUT, exist_ok=True)
SEED = 20261215


def gap_lb(X, Y):
    X = np.asarray(sorted(X)); Y = np.asarray(sorted(Y))
    edges = [int(X[0]) - 1] + [int(y) for y in Y] + [int(X[-1]) + 1]
    best, how = 0, None
    for a, b in zip(edges[:-1], edges[1:]):
        cnt = int(np.sum((X > a) & (X < b)))
        if cnt > best:
            best, how = cnt, f"gap_between({a},{b})"
    return best, how


def layer_metrics(F, Bset, Rset):
    F = sorted(F)
    idx = {v: i for i, v in enumerate(F)}
    out = W_bracket(F, do_optimize=False)
    out["W_over_N"] = None  # filled by caller
    def subset_unif_lb(S):
        S = [v for v in sorted(S) if v in idx]
        if len(S) < 2:
            return None
        p = np.zeros(len(F))
        for v in S:
            p[idx[v]] = 1.0 / len(S)
        E = E_of_p(F, p)
        P2 = float(np.sum(p ** 2))
        return {"m": len(S), "W_lb": 1.0 / E, "D_cand": P2 / E}
    out["backbone_unif"] = subset_unif_lb(Rset)
    out["blocks_unif"] = subset_unif_lb(Bset)
    # mixture scan backbone vs blocks (heuristic candidate scan, Phase2 S6 method)
    Sb = [v for v in sorted(Rset) if v in idx]
    Sk = [v for v in sorted(Bset) if v in idx]
    if len(Sb) >= 2 and len(Sk) >= 2:
        pb = np.zeros(len(F)); pk = np.zeros(len(F))
        for v in Sb: pb[idx[v]] = 1.0 / len(Sb)
        for v in Sk: pk[idx[v]] = 1.0 / len(Sk)
        best = None
        for beta in np.linspace(0, 1, 21):
            p = beta * pb + (1 - beta) * pk
            E = E_of_p(F, p)
            if best is None or E < best["E"]:
                best = {"beta_backbone": float(beta), "E": E, "W_lb": 1.0 / E,
                        "D_cand": float(np.sum(p ** 2) / E)}
        out["mixture_best"] = best
    return out


def build_schedule(name, N, rho, thin_from, thin_factor, Bw, max_i, rng):
    # shared backbone R0 Bernoulli(q0); nested thinning if thin_factor<1
    q0 = 0.08
    inR0 = rng.random(N + 1) < q0
    inR0[0] = False
    layers = []  # (Fsorted list, Bset, Rset)
    layers.append((list(range(1, N + 1)), set(range(1, N + 1)), set()))
    # nested backbone sets per layer (sets of labels)
    Rcur = set(np.where(inR0)[0].tolist())
    for i in range(1, max_i + 1):
        Ii = set(range(1 + i * Bw, N - i * Bw + 1))
        if i >= 2 and thin_factor is not None and i >= thin_from:
            Rcur = {v for v in Rcur if rng.random() < thin_factor}
        Ri = Rcur & Ii
        ell = int(N // (2 * rho ** i))
        blocks = set()
        for c in (N // 4, 3 * N // 4):
            lo = c - ell // 2
            blocks.update(range(lo, lo + ell))
        Fi = sorted(blocks | Ri)
        layers.append((Fi, blocks & set(Fi), Ri & set(Fi)))
    return layers


def run_schedule(name, N, rho, thin_from, thin_factor, Bw=150, max_i=5):
    rng = np.random.default_rng(SEED)
    layers = build_schedule(name, N, rho, thin_from, thin_factor, Bw, max_i, rng)
    lam = math.log(2 * N)
    A = lam ** 3
    thresh = N / (8 * A * A)
    real = [layers[0][0]]
    recs = []
    for i, (Fdef, Bset, Rset) in enumerate(layers):
        if i == 0:
            Freal = Fdef
        else:
            pool = int_midpoint_pool(real[-1])
            Freal = sorted(set(Fdef) & pool)
            real.append(Freal)
        rec = {"i": i, "n_def": len(Fdef), "n_real": len(Freal),
               "uncovered_def_not_in_pool": (len(Fdef) - len(Freal)) if i > 0 else 0,
               "ratio_real_prev": (len(Freal) / len(real[-2])) if i > 0 else None,
               "n_block_def": len(Bset), "n_backbone_def_in_F": len(Rset)}
        if len(Freal) >= 2:
            m = layer_metrics(Freal, Bset, Rset)
            m["W_over_N"] = m["W_lower_uniform(=1/E_unif)"] / N
            # scaled retention comparison (literal threshold is <1 at toy lambda)
            rec["metrics"] = m
            rec["Wlb_unif_over_threshold_literal"] = m["W_lower_uniform(=1/E_unif)"] / thresh
        recs.append(rec)
    # alpha lower bounds per step
    for i in range(len(real) - 1):
        X, Y = real[i], real[i + 1]
        glb, ghow = gap_lb(X, Y)
        rec = {"step": i, "alpha_lb_gap_exact": glb, "gap_how": ghow}
        if len(X) <= 3000:
            sz, how, _ = alpha_lb_fast(X, Y, seed=SEED + i, n_trials=6)
            rec["alpha_lb_greedy"] = sz
            rec["alpha_lb_greedy_how"] = how
            rec["alpha_lb_rigorous"] = max(glb, sz)
        else:
            rec["alpha_lb_rigorous"] = glb
            rec["alpha_lb_greedy"] = None
        recs[i]["alpha_next_step"] = rec
    return {"schedule": name, "N": N, "rho_blocks": rho, "thin_from": thin_from,
            "thin_factor": thin_factor, "lambda_toy": lam, "A_toy_C1": A,
            "retention_threshold_literal": thresh,
            "caveat": "lambda~9.7: A comparable to n_i, threshold<1; scaling evidence only",
            "layers": recs}


def main():
    N = 8000
    schedules = [
        ("HYB3-fixedq", 3, None, None),
        ("HYB3-thin2from2", 3, 2, 0.5),
        ("HYB3-thin3from2", 3, 2, 1.0 / 3.0),
        ("HYB2-fixedq", 2, None, None),
        ("HYB2-thin2from2", 2, 2, 0.5),
    ]
    results = []
    md = ["# Extended hybrid toys (N=8000, q0=0.08, seed 20261215) [Numerical; lambda~9.7 caveat in script]",
          "", "alpha_lb = rigorous lower bound (found set / gap lemma) only. W_lb = 1/E(candidate) lower bounds."]
    for (name, rho, tf, fac) in schedules:
        r = run_schedule(name, N, rho, tf, fac)
        results.append(r)
        md.append(f"\n## {name} (rho={rho}, thin_from={tf}, factor={fac})")
        md.append("| i | n_real | ratio | blocks | backbone | Wlb_unif/N | Wlb_backbone/N | Wlb_mix/N (beta) | D_unif | D_backbone_cand | alpha_lb(next step) |")
        md.append("|---|---|---|---|---|---|---|---|---|---|---|")
        for rec in r["layers"]:
            m = rec.get("metrics", {})
            bb = m.get("backbone_unif") or {}
            mx = m.get("mixture_best") or {}
            a = rec.get("alpha_next_step", {})
            md.append(f"| {rec['i']} | {rec['n_real']} | {rec['ratio_real_prev'] if rec['ratio_real_prev'] is None else round(rec['ratio_real_prev'],3)} | {rec['n_block_def']} | {rec['n_backbone_def_in_F']} | {round(m.get('W_over_N') or -1,3)} | {round((bb.get('W_lb') or 0)/N,3)} | {round((mx.get('W_lb') or 0)/N,3)} ({mx.get('beta_backbone')}) | {round(m.get('D_uniform') or -1,2)} | {round(bb.get('D_cand') or -1,2)} | {a.get('alpha_lb_rigorous')} |")
    with open(os.path.join(OUT, "hybrid_extended.json"), "w") as fh:
        json.dump(results, fh, indent=1)
    with open(os.path.join(OUT, "hybrid_extended.md"), "w") as fh:
        fh.write("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()
