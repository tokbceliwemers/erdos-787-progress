"""G3: D* vs D_unif on small families.
Uses copied Phase-2 capacity.py (as capacity_phase2) SLSQP optimizer +
exact rational W-bracket (W_lower_rational, c_min, W_upper_dual).
D_cand is heuristic unless c_min~1 (then E within c^-4 of optimal).
D*>=D_unif always (minimiser E<=E_unif, P2>=1/n) -- proved in note.
"""
import json, sys
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import capacity_core as cc
import capacity_phase2 as cap2
from meso_families import blocks_from_starts, nested_Y

OUT = HERE.parent / "results"
SEED = 20261215


def sidon_set(start, span, size, rng):
    """Greedy Sidon subset of [start, start+span) of given size (points)."""
    chosen = []
    sums = set()
    cand = list(range(start, start+span))
    rng.shuffle(cand)
    for x in cand:
        if all((x + y) not in sums for y in chosen) and (2*x) not in sums:
            # also need x+x distinct from chosen+chosen (covered: 2x in sums check)
            chosen.append(x)
            for y in chosen:
                sums.add(x + y)
            if len(chosen) >= size:
                break
    return sorted(chosen)


def analyse(name, F):
    F = sorted(set(int(x) for x in F))
    n = len(F)
    rec = {"name": name, "n": n, "span": int(F[-1]-F[0]+1)}
    rec["D_unif"] = round(cc.D_uniform(F), 4)
    rec["Rmax_over_n"] = round(cc.Rmax_ordered(F)/n, 4)
    if n <= 160:
        prob, pbest, Ebest, infos = cap2.optimize(F, seed=SEED)
        P2 = float(np.sum(pbest**2))
        rec["D_cand_phase2"] = round(P2/Ebest, 4)
        rec["E_cand"] = Ebest
        rec["P2_cand"] = P2
        rec["eff_support_cand"] = round(1.0/P2, 2)
        eb = cap2.exact_bounds(F, pbest, M=2000)
        rec["W_lower_rational"] = eb["W_lower_rational"]
        rec["c_min"] = eb["c_min_float"]
        rec["W_upper_dual"] = eb["W_upper_dual"]
        rec["W_upper_sumset"] = float(cc.sumset_size(F))
        rec["D_cand_over_D_unif"] = round(rec["D_cand_phase2"]/rec["D_unif"], 3)
        # mass distribution summary: top-10 points mass, mass on largest block run
        top10 = float(np.sum(np.sort(pbest)[-10:]))
        rec["mass_top10"] = round(top10, 3)
        print(f"{name:28s} n={n:4d} D_unif={rec['D_unif']:.3f} D_cand={rec['D_cand_phase2']:.3f} "
              f"ratio={rec['D_cand_over_D_unif']:.2f} c_min={rec['c_min']:.3f} effsupp={rec['eff_support_cand']:.1f}", flush=True)
    else:
        opt = cc.optimize_minE(F, n_random=1, seed=SEED, mult_iters=120, pg_iters=50)
        rec["D_cand_core"] = round(opt["D_cand"], 4)
        rec["how"] = opt["how"]
        rec["eff_support_cand"] = round(opt["effective_support_1_over_sump2"], 2)
        rec["D_cand_over_D_unif"] = round(opt["D_cand"]/rec["D_unif"], 3)
        print(f"{name:28s} n={n:4d} D_unif={rec['D_unif']:.3f} D_cand={rec['D_cand_core']:.3f} "
              f"ratio={rec['D_cand_over_D_unif']:.2f} how={opt['how']}", flush=True)
    return rec


def main():
    rng = np.random.default_rng(SEED)
    results = []
    # S1 periodic blocks
    starts = [a*48 for a in range(8)]
    results.append(analyse("S1-periodic-k8-ell12", blocks_from_starts(starts, 12)))
    # S2 random-position blocks (full-cell jitter)
    eps = rng.integers(0, 96-12+1, size=8)
    starts2 = [a*96+int(eps[a]) for a in range(8)]
    results.append(analyse("S2-randpos-k8-ell12", blocks_from_starts(starts2, 12)))
    # S3 block+Sidon crossover: vary block size b vs Sidon size s (b << s^2 regime?)
    for b, s in ((30, 25), (60, 25), (120, 25), (60, 15)):
        S = sidon_set(10000, 6000, s, rng)
        F = sorted(set(range(b)) | set(S))
        results.append(analyse(f"S3-block{b}+Sidon{s}", F))
    # S4 clustered periodic
    starts4 = []
    for o in (0, 5000, 20000):
        starts4.extend([o+a*32 for a in range(3)])
    results.append(analyse("S4-cluster3x3-ell8", blocks_from_starts(starts4, 8)))
    # S5 unequal blocks 100 + 10
    F5 = sorted(set(range(100)) | set(range(10000, 10010)))
    results.append(analyse("S5-blocks100+10", F5))
    # S6 GAP2 small
    starts6 = [i*30 + j*500 for j in range(3) for i in range(3)]
    results.append(analyse("S6-GAP2-3x3-ell8", blocks_from_starts(starts6, 8)))
    # S7 nested Y of periodic source (as a set itself): periodic blocks k=16 ell=5 P=64
    starts7 = [a*64 for a in range(16)]
    Y7 = nested_Y(starts7, 16, 5, "randint", rng)
    results.append(analyse("S7-PERrandintY-n80", Y7))
    # S8 medium: PER-randint Y with n~240 (capacity_core optimizer)
    starts8 = [a*64 for a in range(48)]
    Y8 = nested_Y(starts8, 16, 5, "randint", rng)
    results.append(analyse("S8-PERrandintY-n240", Y8))
    # S9 medium: random-position blocks n=192
    eps9 = rng.integers(0, 256-16+1, size=12)
    starts9 = [a*256+int(eps9[a]) for a in range(12)]
    results.append(analyse("S9-randpos-n192", blocks_from_starts(starts9, 16)))

    (OUT/"dstar.json").write_text(json.dumps(results, indent=2))
    lines = ["# D* vs D_unif small families (Phase-2 optimizer + exact W bracket)", "",
             "D_cand heuristic; c_min from exact dual certificate (W_upper=W_lower/c^4). D*>=D_unif proved.",
             "", "| family | n | D_unif | D_cand | ratio | c_min | eff.support |",
             "|---|---|---|---|---|---|---|"]
    for r in results:
        dc = r.get("D_cand_phase2", r.get("D_cand_core"))
        lines.append(f"| {r['name']} | {r['n']} | {r['D_unif']} | {dc} | {r.get('D_cand_over_D_unif')} | {r.get('c_min')} | {r.get('eff_support_cand')} |")
    (OUT/"dstar.md").write_text("\n".join(lines)+"\n")
    print("wrote dstar.json/md")


if __name__ == "__main__":
    main()
