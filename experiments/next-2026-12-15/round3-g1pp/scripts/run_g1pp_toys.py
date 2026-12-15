"""G1'' toy numerics (Round3 R3-D). GAP2 and GAP3 top-heavy instantiations.
Distortion disclaimer: toy ell=4 plays role of A (mesoscopic proxy
alpha_lb/ell), d=2 or 3 (literal d~2.16 ln A with A=lambda^3 huge).
No literal threshold is tested; scaling/structural obstructions only.
Outputs results/toys.json and results/toys.md.
"""
import json, sys, time
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from g1pp_families import make_X, gap_centres, build_Y
from g1pp_alpha import gap_alpha_lb, column_search, tile_search, parity_transversal_search
import capacity_core as cc

SEED = 20261215

CASES = [
    # name, ks, Ps, ell
    ("GAP2", (12, 48), (24, 1200), 4),
    ("GAP3", (6, 6, 32), (24, 600, 14000), 4),
    ("GAP2small", (8, 32), (20, 420), 2),
]

def main():
    rng = np.random.default_rng(SEED)
    results = []
    lines = ["# G1'' toys (Round3 R3-D)", "",
             "Toy distortion: ell=4 (or 2) is the A-proxy (alpha_lb/ell reported);",
             "d=2,3 (literal d~2.16 ln A, A=lambda^3). alpha_lb are verified",
             "independent sets (lower bounds only). W bracket = [1/E_unif, |F+F|]",
             "plus phase2 exact uniform-candidate bracket where run.", ""]
    for name, ks, Ps, ell in CASES:
        X, digits, starts = make_X(ks, Ps, ell)
        n = len(X)
        DX = cc.D_uniform(X)
        lines.append(f"## {name}: ks={ks} Ps={Ps} ell={ell} nX={n} D_unif(X)={DX:.3f}")
        lines.append(f"4^d={4**len(ks)}  (A_proxy^3 = ell^3 = {ell**3})")
        case = {"case": name, "ks": ks, "Ps": Ps, "ell": ell, "nX": n, "D_unif_X": DX}
        ws = cc.W_bracket(X)
        case["X_W"] = {k: ws[k] for k in ("sumset_size_|F+F|", "W_lower_uniform(=1/E_unif)", "W_upper_sumset")}
        for profile in ["top", "random", "fractal_cube", "fractal_rect"]:
            t0 = time.time()
            target = n // 3
            Y, info = build_Y(ks, Ps, ell, profile, target, rng)
            if len(Y) == 0:
                continue
            DY = cc.D_uniform(Y)
            WY = cc.W_bracket(Y)
            gap_lb, gap_range = gap_alpha_lb(X, Y)
            cols = column_search(ks, Ps, ell, (starts, digits), Y, rng)
            col_best = max(cols, key=lambda r: r["alpha_lb"]) if cols else None
            turan_best = max(cols, key=lambda r: r["turan_lb"]) if cols else None
            tile_best = tile_search(ks, Ps, ell, (starts, digits), Y, rng)
            par_best = parity_transversal_search(starts, digits, ell, Y, rng, trials=20)
            alb = max(gap_lb, col_best["alpha_lb"] if col_best else 0, tile_best["alpha_lb"], par_best)
            rec = {"profile": profile, "info": info, "nY": len(Y),
                   "D_unif_Y": DY, "W_Y_bracket_uniform": [WY["W_lower_uniform(=1/E_unif)"], WY["W_upper_sumset"]],
                   "W_Y_over_nY": WY["W_lower_uniform(=1/E_unif)"] / len(Y),
                   "gap_alpha_lb": gap_lb, "gap_range": gap_range,
                   "columns": cols, "tile_alpha_lb": tile_best, "parity_alpha_lb": par_best,
                   "alpha_lb": alb, "alpha_lb_over_ell": alb / ell,
                   "seconds": round(time.time() - t0, 1)}
            case.setdefault("profiles", []).append(rec)
            lines.append(f"- **{profile}**: |Y|={len(Y)} D_unif(Y)={DY:.2f} "
                         f"W_unif_lb={WY['W_lower_uniform(=1/E_unif)']:.1f} |Y+Y|={WY['sumset_size_|F+F|']} "
                         f"alpha_lb={alb} (alpha_lb/ell={alb/ell:.2f}) gap={gap_lb} "
                         f"col_best={col_best} turan_best={turan_best} tile={tile_best['alpha_lb']} par={par_best}")
            print(lines[-1], flush=True)
        results.append(case)
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results" / "toys.json").write_text(json.dumps(results, indent=2, default=str))
    (ROOT / "results" / "toys.md").write_text("\n".join(lines) + "\n")
    print("wrote results/toys.json, results/toys.md")

if __name__ == "__main__":
    main()
