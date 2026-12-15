"""W brackets for toy Y via capacity_phase2 copy (exact rational bounds
from uniform candidate + float optimizer on small case only).
GAP2small ell=2, Y=random pool intervals (from toys v1 construction,
rebuilt here deterministically) and GAP2 ell=4 top Y (uniform exact only).
"""
import json, sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from g1pp_families import make_X, build_Y
import capacity_phase2 as cap2
import capacity_core as cc

SEED = 20261215

def bracket(Y, label, do_opt):
    n = len(Y)
    p_unif = np.full(n, 1.0 / n)
    ex = cap2.exact_bounds(Y, p_unif, M=10000)
    out = {"label": label, "n": n, "D_unif": cc.D_uniform(Y),
           "uniform_exact_W_lower": ex["W_lower_rational"],
           "uniform_exact_c_min": ex["c_min_float"],
           "uniform_exact_W_upper_dual": ex["W_upper_dual"],
           "W_upper_sumset": float(cc.sumset_size(Y))}
    if do_opt:
        prob, p_best, E_best, infos = cap2.optimize(Y, seed=SEED)
        ex2 = cap2.exact_bounds(Y, p_best, M=10000)
        out["optimizer_E_best"] = float(E_best)
        out["optimizer_exact_W_lower"] = ex2["W_lower_rational"]
        out["optimizer_exact_c_min"] = ex2["c_min_float"]
        out["optimizer_exact_W_upper_dual"] = ex2["W_upper_dual"]
        out["optimizer_starts"] = infos
    return out

def main():
    rng = np.random.default_rng(SEED)
    results = []
    # small case with optimizer
    X, digits, starts = make_X((8, 32), (20, 420), 2)
    Y, info = build_Y((8, 32), (20, 420), 2, "random", len(X) // 3, rng)
    r = bracket(Y, "GAP2small_random", do_opt=True)
    r["info"] = info; results.append(r); print(r)
    # GAP2 top (uniform exact bracket only; nY=768 triple loop may be slow but try)
    X2, _, _ = make_X((12, 48), (24, 1200), 4)
    Y2, info2 = build_Y((12, 48), (24, 1200), 4, "top", len(X2) // 3, rng)
    r2 = bracket(Y2, "GAP2_top_uniformonly", do_opt=False)
    r2["info"] = info2; results.append(r2); print(r2)
    (ROOT / "results" / "w_bracket.json").write_text(json.dumps(results, indent=2, default=str))
    print("wrote results/w_bracket.json")

if __name__ == "__main__":
    main()
