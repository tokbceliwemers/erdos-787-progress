"""Stress test (task 6): Phase-1 hybrid family (REFUTATION.md) vs capacity retention.

Two labelled regimes (they are NOT the same; see CAPACITY.md §6):

A) Toy exact-optimizer sequence at N=1024, q=0.02, B=24, i=1,2,3
   (two concentric blocks of length floor(N/2*3^i) + one Bernoulli(q) backbone
   reused across layers, as in Phase-1 §1, scaled down).  Here N*q^2 = 0.41:
   the backbone is in the sparse/Sidon-like regime, unlike the literal
   asymptotic regime (N*q^2 = N/lambda -> infinity).  Toy numbers must not
   be extrapolated to the literal regime without the scaling discussion.

B) Literal-regime analogue at N=8192, q=1/16 (N*q^2=32), blocks of length
   128 at N/4, 3N/4: energy scan over component mixtures
   p_beta = beta * Uniform(backbone) + (1-beta) * (interval-optimal on blocks).
   This is a restricted candidate family (a lower bound on W via 1/E), used
   to estimate where the minimizer mass goes in the regime N*q^2 >> 1,
   ell/N << 1.  psi profiles are for the best restricted candidate.

C) Backbone-only uniform energy scaling: E(uniform on Bernoulli(q) subset of
   [N]) * N for q = N^{-1/4} (so N*q^2 = sqrt(N) -> infinity), N=4096, 65536.
   Expected limit 2/3 (triangular convolution of a uniform interval density).

Writes results/stress_phase1.json and results/stress_phase1.md.
Float values are heuristic/numerical; candidate energies give lower bounds
on W (1/E(p) <= W) up to float rounding.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import capacity as C  # noqa: E402

HERE = Path(__file__).resolve().parent.parent
RESULTS = HERE / "results"


def conv_array(p):
    """(p*p) for p supported on [0, len(p)), via FFT with zero padding."""
    n = len(p)
    size = 1
    while size < 2 * n:
        size *= 2
    F = np.fft.rfft(p, size)
    q = np.fft.irfft(F * F, size)[: 2 * n - 1]
    return np.maximum(q, 0.0)


def energy_array(p):
    q = conv_array(p)
    return float(q @ q)


# ------------------------------------------------------------------ part A
def part_A():
    N, Bw, q, seed = 1024, 24, 0.02, 12345
    rng = np.random.default_rng(seed)
    R = set(int(i) for i in np.nonzero(rng.random(N) < q)[0])
    centres = [N // 4, 3 * N // 4]
    rows = []
    for i in (1, 2, 3):
        ell = N // (2 * 3 ** i)
        blocks = []
        for c in centres:
            lo = c - ell // 2
            blocks.append(list(range(lo, lo + ell)))
        Ii = list(range(1 + i * Bw, N - i * Bw))
        backbone_in = [v for v in Ii if v in R]
        F = sorted(set(blocks[0]) | set(blocks[1]) | set(backbone_in))
        blockset = set(blocks[0]) | set(blocks[1])
        backbone_only = [v for v in F if v not in blockset]
        prob, p, E, infos = C.optimize(F, seed=700 + i)
        psi = prob.psi_F(p)
        eb = C.exact_bounds(F, p, M=10000)
        idx = {v: k for k, v in enumerate(F)}
        def stats(vals):
            if not vals:
                return None
            ii = [idx[v] for v in vals]
            return {"count": len(vals),
                    "mass": float(p[ii].sum()),
                    "support_gt_1e-6": int((p[ii] > 1e-6).sum()),
                    "psi_min": float(psi[ii].min()),
                    "psi_mean": float(psi[ii].mean()),
                    "psi_max": float(psi[ii].max())}
        row = {
            "i": i, "ell_block": ell, "N": N, "q": q, "B_width": Bw,
            "n_F": len(F), "n_block1": len(blocks[0]), "n_block2": len(blocks[1]),
            "n_backbone_only_points": len(backbone_only),
            "nsums": prob.nsums,
            "W_candidate": 1.0 / E,
            "bracket_lower_exact": eb["W_lower_rational"],
            "bracket_upper": min([float(prob.nsums)] + ([eb["W_upper_dual"]] if eb["W_upper_dual"] else [])),
            "c_exact": eb["c_min_float"],
            "block1": stats(blocks[0]), "block2": stats(blocks[1]),
            "backbone_only": stats(backbone_only),
            "psi_F_sum": float(psi.sum()),
            "psi_F_sum_over_Wcand": float(psi.sum() * E),
            "psi_min_all_F": float(psi.min()), "psi_max_all_F": float(psi.max()),
            "vals": F, "p_candidate": [float(x) for x in p],
        }
        rows.append(row)
        print(f"A i={i}: ell={ell} n={len(F)} (backbone-only {len(backbone_only)}) "
              f"W={1/E:.2f} mass b1={row['block1']['mass']:.3f} b2={row['block2']['mass']:.3f} "
              f"backbone={row['backbone_only']['mass']:.3f} psi_min={psi.min():.4f} "
              f"sum_F psi/W={row['psi_F_sum_over_Wcand']:.3f}", flush=True)
    return {"parameters": {"N": N, "B_width": Bw, "q": q, "seed": seed,
                            "note": "toy scaled analogue; N*q^2=0.41 (sparse regime), NOT literal regime"},
            "layers": rows}


# ------------------------------------------------------------------ part B
def part_B():
    N, q, seed, ell = 8192, 1 / 16, 999, 128
    rng = np.random.default_rng(seed)
    R = [int(i) for i in np.nonzero(rng.random(N) < q)[0]]
    centres = [N // 4, 3 * N // 4]
    blocks = []
    for c in centres:
        lo = c - ell // 2
        blocks.append(list(range(lo, lo + ell)))
    F = sorted(set(R) | set(blocks[0]) | set(blocks[1]))
    # interval-optimal shape on a block of length ell, from calibration results
    res = json.loads((RESULTS / "results.json").read_text(encoding="utf-8"))
    shape = None
    for case in res["cases"]:
        if case["id"] == f"interval_N{ell}":
            shape = np.array(case["p_candidate_float"], dtype=float)
            break
    assert shape is not None and len(shape) == ell
    shape = shape / shape.sum()

    def build(beta):
        p = np.zeros(N)
        p[R] += beta / len(R)
        each = (1.0 - beta) / 2.0
        for blk in blocks:
            p[blk] += each * shape
        return p

    betas = [round(0.05 * k, 2) for k in range(21)]
    scan = []
    for beta in betas:
        E = energy_array(build(beta))
        scan.append({"beta_backbone_mass": beta, "E": E, "W_lower_1_over_E": 1.0 / E})
    best = min(scan, key=lambda r: r["E"])
    p_best = build(best["beta_backbone_mass"])
    qarr = conv_array(p_best)
    E_best = float(qarr @ qarr)
    # psi_F for the best restricted candidate: triple(t) = sum_v p(v) q(v+t)
    def psi_at(t):
        # sum over v in [0,N) with 0<=v+t<len(qarr)
        lo = max(0, -t)
        hi = min(N, len(qarr) - t)
        if hi <= lo:
            return 0.0
        return float(p_best[lo:hi] @ qarr[lo + t:hi + t]) / E_best
    blockset = set(blocks[0]) | set(blocks[1])
    groups = {"block1": blocks[0], "block2": blocks[1],
              "backbone_only": [v for v in F if v not in blockset],
              "backbone_anywhere": R}
    gstats = {}
    for name, vals in groups.items():
        psis = np.array([psi_at(v) for v in vals])
        gstats[name] = {"count": len(vals), "mass": float(p_best[vals].sum()),
                        "psi_min": float(psis.min()), "psi_mean": float(psis.mean()),
                        "psi_max": float(psis.max())}
    # uniform on all of F for comparison
    pu = np.zeros(N); pu[F] = 1.0 / len(F)
    E_unifF = energy_array(pu)
    print(f"B: N={N} q={q} |R|={len(R)} ell={ell} |F|={len(F)} best beta={best['beta_backbone_mass']} "
          f"E={E_best:.3e} W_lb={1/E_best:.1f}; beta=0 W_lb={1/scan[0]['E']:.1f}; "
          f"beta=1 W_lb={1/scan[-1]['E']:.1f}; uniformF W_lb={1/E_unifF:.1f}", flush=True)
    for name, st in gstats.items():
        print(f"   {name}: count={st['count']} mass={st['mass']:.3f} psi[min,mean,max]="
              f"[{st['psi_min']:.3f},{st['psi_mean']:.3f},{st['psi_max']:.3f}]", flush=True)
    return {
        "parameters": {"N": N, "q": q, "seed": seed, "ell_block": ell,
                       "n_backbone": len(R), "n_F": len(F),
                       "note": "restricted candidate family; N*q^2=32, ell/N=1/64"},
        "scan": scan, "best_beta": best["beta_backbone_mass"],
        "E_best": E_best, "W_lower_best": 1.0 / E_best,
        "E_uniform_F": E_unifF, "W_lower_uniform_F": 1.0 / E_unifF,
        "group_stats_best_candidate": gstats,
        "vals_F": F, "backbone_R": R, "blocks": blocks,
    }


# ------------------------------------------------------------------ part C
def part_C():
    rows = []
    for (N, seed) in [(4096, 1), (65536, 2)]:
        q = N ** -0.25
        rng = np.random.default_rng(seed)
        R = [int(i) for i in np.nonzero(rng.random(N) < q)[0]]
        p = np.zeros(N); p[R] = 1.0 / len(R)
        E = energy_array(p)
        rows.append({"N": N, "q": q, "Nq2": N * q * q, "m_backbone": len(R),
                     "E_uniform_backbone": E, "E_times_N": E * N,
                     "W_lower_times_check": 1.0 / E})
        print(f"C: N={N} q={q:.4f} m={len(R)} E*N={E*N:.4f} (uniform-on-interval limit 2/3)", flush=True)
    return {"rows": rows,
            "note": "q=N^{-1/4}; expected E*N -> 2/3 for uniform backbone (triangular limit)"}


def main():
    RESULTS.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    doc = {"date": "2026-12-15",
           "purpose": "Phase-1 hybrid family stress test for capacity retention (task 6)",
           "partA_toy_exact_optimizer": part_A(),
           "partB_literal_regime_candidate_scan": part_B(),
           "partC_backbone_scaling": part_C(),
           "runtime_sec": time.time() - t0}
    (RESULTS / "stress_phase1.json").write_text(json.dumps(doc, indent=1), encoding="utf-8")

    A = doc["partA_toy_exact_optimizer"]["layers"]
    B = doc["partB_literal_regime_candidate_scan"]
    lines = [
        "# Phase-1 family stress test for capacity (generated; interpretation in CAPACITY.md §6)",
        "",
        "## A. Toy exact optimizer (N=1024, q=0.02, Nq²=0.41 — sparse regime, distorted vs literal)",
        "",
        "| i | ell | |F_i| | backbone-only pts | Wcand | mass block1 | mass block2 | mass backbone-only | psi range on F_i | Σ_F ψ / W |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ]
    for r in A:
        lines.append(f"| {r['i']} | {r['ell_block']} | {r['n_F']} | {r['n_backbone_only_points']} | "
                     f"{r['W_candidate']:.2f} | {r['block1']['mass']:.3f} | {r['block2']['mass']:.3f} | "
                     f"{r['backbone_only']['mass']:.3f} | [{r['psi_min_all_F']:.4f},{r['psi_max_all_F']:.4f}] | "
                     f"{r['psi_F_sum_over_Wcand']:.3f} |")
    lines += [
        "",
        "## B. Literal-regime analogue candidate scan (N=8192, q=1/16, ell=128; restricted family)",
        "",
        f"|F|={B['parameters']['n_F']}, |R|={B['parameters']['n_backbone']}. "
        f"Best backbone mass beta={B['best_beta']} (scan min E), E={B['E_best']:.4e}, "
        f"W ≥ 1/E = {B['W_lower_best']:.1f} (candidate lower bound, float). "
        f"Blocks-only (beta=0): 1/E={B['scan'][0]['W_lower_1_over_E']:.1f}; "
        f"backbone-only (beta=1): 1/E={B['scan'][-1]['W_lower_1_over_E']:.1f}; "
        f"uniform-on-F: 1/E={B['W_lower_uniform_F']:.1f}.",
        "",
        "| group (best candidate) | count | mass | psi min | psi mean | psi max |",
        "|---|---|---|---|---|---|",
    ]
    for name, st in B["group_stats_best_candidate"].items():
        lines.append(f"| {name} | {st['count']} | {st['mass']:.3f} | {st['psi_min']:.3f} | {st['psi_mean']:.3f} | {st['psi_max']:.3f} |")
    lines += ["", "Full beta scan in stress_phase1.json.", "",
              "## C. Backbone-only uniform energy scaling (q=N^{-1/4})", "",
              "| N | q | m=|R| | Nq² | E(uniform_R)·N |", "|---|---|---|---|---|"]
    for r in doc["partC_backbone_scaling"]["rows"]:
        lines.append(f"| {r['N']} | {r['q']:.4f} | {r['m_backbone']} | {r['Nq2']:.0f} | {r['E_times_N']:.4f} |")
    lines += ["", f"Runtime {doc['runtime_sec']:.1f}s. Generated by scripts/stress_phase1_family.py.", ""]
    (RESULTS / "stress_phase1.md").write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {RESULTS/'stress_phase1.json'} and stress_phase1.md in {doc['runtime_sec']:.1f}s")


if __name__ == "__main__":
    main()
