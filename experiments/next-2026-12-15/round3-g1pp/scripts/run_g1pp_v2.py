"""G1'' toy v2: Y with block-hitting (gap condition) + top + column/base.
Tests whether adding the proved-necessary block-hitting and column
allocations drops alpha_lb at toy scale (distortion labelled).
Also: phase2 exact W bracket on the small case (uniform candidate).
"""
import json, sys, time
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from g1pp_families import make_X, sigma_list, pool_interval, multiplicity
from g1pp_alpha import gap_alpha_lb, column_search, tile_search, parity_transversal_search
import capacity_core as cc

SEED = 20261215

def build_Y_v2(ks, Ps, ell, starts, target, rng, mode):
    sig = sigma_list(ks)
    sig_vals = sig @ np.array(Ps, dtype=np.int64)
    mult = multiplicity(sig, ks)
    Y = set()
    if mode in ("blockhit+top+col", "blockhit+col+rand", "blockhit_only+rand"):
        # Rotating block-hit: interval of length ell//4 (min 1) in each
        # centre block at a random offset (v2 first version used offset 0
        # for all blocks, leaving r>0 columns with f_col=0 -- see toys.md).
        bl = max(1, ell // 4)
        for s in starts:
            off = int(rng.integers(0, ell - bl + 1)) if ell > bl else 0
            for z in range(int(s) + off, int(s) + off + bl):
                Y.add(z)
    if mode == "blockhit+top+col":
        # top global intervals until +target/6 points
        order = np.argsort(-mult)
        budget_top = target // 6
        added = 0
        for idx in order:
            if added >= budget_top:
                break
            lo, hi = pool_interval(int(sig_vals[int(idx)]), ell)
            for z in range(lo, hi + 1):
                if z not in Y:
                    Y.add(z); added += 1
    # column + random point-level fill to target (expected, then trim/extend)
    # pool points list
    pool_pts = []
    sigma_of_pt = []
    for idx, v in enumerate(sig_vals):
        lo, hi = pool_interval(int(v), ell)
        for z in range(lo, hi + 1):
            pool_pts.append(z); sigma_of_pt.append(sig[int(idx)])
    pool_pts = np.array(pool_pts); sigma_of_pt = np.array(sigma_of_pt)
    d = len(ks)
    oddcount = np.sum(sigma_of_pt % 2, axis=1)
    col_mask = oddcount <= 1
    # probabilities: col points get expected target/6 points, base fills rest
    remaining = target - len(Y)
    base_pts = int(np.sum(~col_mask & np.array([z not in Y for z in pool_pts], dtype=bool))) if False else int(np.sum(~col_mask))
    col_pts = int(np.sum(col_mask))
    exp_col = (target // 6) if "col" in mode else 0.0
    p_col = exp_col / max(1, col_pts)
    p_base = max(0.0, min(1.0, (remaining - exp_col) / max(1, base_pts)))
    probs = np.where(col_mask, p_col, p_base)
    keep = rng.random(len(pool_pts)) < probs
    for z in pool_pts[keep]:
        Y.add(int(z))
    # No trimming (trimming destroyed block-hitting in v2 first run):
    # accept |Y| up to ~n/2 (mesoscopic range [n/4,n/2] is respected a
    # posteriori in the record; p_base was chosen for expected target).
    Y = sorted(Y)
    return Y, {"mode": mode, "p_col": p_col, "p_base": float(p_base)}

CASES = [
    ("GAP2", (12, 48), (24, 1200), 4),
]

def main():
    rng = np.random.default_rng(SEED)
    out = []
    lines = ["# G1'' toys v2 (block-hitting + top/column allocations)", "",
             "ell is A-proxy; alpha_lb verified independent sets only.", ""]
    for name, ks, Ps, ell in CASES:
        X, digits, starts = make_X(ks, Ps, ell)
        n = len(X)
        case = {"case": name, "ks": ks, "Ps": Ps, "ell": ell, "nX": n, "D_unif_X": cc.D_uniform(X)}
        lines.append(f"## {name} ks={ks} ell={ell} nX={n} D_unif(X)={case['D_unif_X']:.2f}")
        for mode in ["blockhit+top+col", "blockhit+col+rand"]:
            t0 = time.time()
            Y, info = build_Y_v2(ks, Ps, ell, starts, n // 3, rng, mode)
            DY = cc.D_uniform(Y)
            WY = cc.W_bracket(Y)
            gap_lb, gap_range = gap_alpha_lb(X, Y)
            cols = column_search(ks, Ps, ell, (starts, digits), Y, rng)
            col_best = max(cols, key=lambda r: r["alpha_lb"])
            tile_best = tile_search(ks, Ps, ell, (starts, digits), Y, rng)
            par_best = parity_transversal_search(starts, digits, ell, Y, rng, trials=20)
            alb = max(gap_lb, col_best["alpha_lb"], tile_best["alpha_lb"], par_best)
            rec = {"mode": mode, "info": info, "nY": len(Y), "D_unif_Y": DY,
                   "W_bracket_uniform": [WY["W_lower_uniform(=1/E_unif)"], WY["W_upper_sumset"]],
                   "gap_alpha_lb": gap_lb, "columns": cols, "tile": tile_best,
                   "parity_alpha_lb": par_best, "alpha_lb": alb,
                   "alpha_lb_over_ell": alb / ell, "seconds": round(time.time() - t0, 1)}
            case.setdefault("modes", []).append(rec)
            lines.append(f"- **{mode}**: |Y|={len(Y)} D_unif(Y)={DY:.2f} "
                         f"W_unif_lb={WY['W_lower_uniform(=1/E_unif)']:.1f} |Y+Y|={WY['sumset_size_|F+F|']} "
                         f"alpha_lb={alb} (/ell={alb/ell:.2f}) gap={gap_lb} col={col_best['alpha_lb']} tile={tile_best['alpha_lb']} par={par_best}")
            print(lines[-1], flush=True)
        out.append(case)
    (ROOT / "results" / "toys_v2.json").write_text(json.dumps(out, indent=2, default=str))
    (ROOT / "results" / "toys_v2.md").write_text("\n".join(lines) + "\n")
    print("wrote results/toys_v2.json")

if __name__ == "__main__":
    main()
