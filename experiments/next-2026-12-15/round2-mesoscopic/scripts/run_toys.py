"""Round2 R2-D mesoscopic toys: D_unif, Rmax, rigorous alpha lower bounds.
Toy scale only: lambda=log2(span)~12, literal A=lambda^3>>n, so absolute
thresholds are meaningless; we report scaling ratios alpha_lb/ell,
alpha_lb/log2(n), D values. Seeds fixed.
"""
import json, sys, math
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import capacity_core as cc
from meso_families import blocks_from_starts, nested_Y, random_pool_Y, top_pool_Y, cluster_offsets
from alpha_search import transversal_search, sequential_groups_search

SEED = 20261215
OUT = HERE.parent / "results"
OUT.mkdir(parents=True, exist_ok=True)


def measures(name, X, Y, ell_ref, blocks_starts=None, ell=None, groups_pts=None, rng=None):
    X = sorted(set(X)); Y = sorted(set(Y))
    n = len(X)
    rec = {"name": name, "n_X": n, "n_Y": len(Y), "ratio_Y_X": round(len(Y)/n, 4) if n else None,
           "span_X": int(X[-1]-X[0]+1) if X else 0, "span_Y": int(Y[-1]-Y[0]+1) if Y else 0}
    try:
        rec["D_unif_X"] = round(cc.D_uniform(X), 4)
        rec["Rmax_X_over_n"] = round(cc.Rmax_ordered(X)/n, 4)
    except Exception as e:
        rec["D_unif_X"] = f"err:{e}"
    if Y:
        try:
            rec["D_unif_Y"] = round(cc.D_uniform(Y), 4)
            rec["Rmax_Y_over_nY"] = round(cc.Rmax_ordered(Y)/len(Y), 4)
        except Exception as e:
            rec["D_unif_Y"] = f"err:{e}"
    # alpha lower bounds
    a1, how1, _ = cc.alpha_lb_fast(X, Y, seed=SEED, n_trials=12)
    rec["alpha_lb_fast"] = a1; rec["alpha_lb_fast_how"] = how1
    best = a1; how = how1
    if blocks_starts is not None and ell is not None:
        a2, how2 = transversal_search(blocks_starts, ell, Y, rng, trials_per_r=10)
        rec["alpha_lb_transversal"] = a2; rec["alpha_lb_transversal_how"] = how2
        if a2 > best: best, how = a2, how2
    if groups_pts is not None:
        a3 = sequential_groups_search(groups_pts, Y, rng, tries=120)
        rec["alpha_lb_seqgroups"] = a3
        if a3 > best: best, how = a3, "seq_groups"
    rec["alpha_lb_best"] = best; rec["alpha_lb_best_how"] = how
    rec["alpha_lb_over_ell"] = round(best/ell_ref, 3)
    rec["alpha_lb_over_log2n"] = round(best/math.log2(max(n,2)), 3)
    print(f"{name:28s} n={n:5d} |Y|={len(Y):5d} D_X={rec.get('D_unif_X')} D_Y={rec.get('D_unif_Y')} "
          f"alpha_lb={best} ({how}) alpha/ell={rec['alpha_lb_over_ell']} alpha/log2n={rec['alpha_lb_over_log2n']}", flush=True)
    return rec


def main():
    rng = np.random.default_rng(SEED)
    results = []
    ell, P, k = 16, 64, 48
    starts_per = [a*P for a in range(k)]
    X_per = blocks_from_starts(starts_per, ell)
    blocks_per = [(s, ell) for s in starts_per]

    # 1 periodic aligned nested
    Y = nested_Y(starts_per, ell, 5, "align", rng)
    results.append(measures("PER-align-nested", X_per, Y, ell, starts_per, ell, rng=rng))
    # 2 periodic random-interval nested
    Y = nested_Y(starts_per, ell, 5, "randint", rng)
    results.append(measures("PER-randint-nested", X_per, Y, ell, starts_per, ell, rng=rng))
    # 3 periodic random-subset nested (micro)
    Y = nested_Y(starts_per, ell, 5, "randsub", rng)
    results.append(measures("PER-randsub-nested(micro)", X_per, Y, ell, starts_per, ell, rng=rng))
    # 3b periodic pool-random Y (blocks in pool intervals anywhere)
    Y = random_pool_Y(blocks_per, len(X_per)//3, 5, rng)
    results.append(measures("PER-poolrandom", X_per, Y, ell, starts_per, ell, rng=rng))

    # 4 jittered sources
    for J in (16, 48):
        eps = rng.integers(0, J+1, size=k)
        starts_j = [a*P+int(eps[a]) for a in range(k)]
        X_j = blocks_from_starts(starts_j, ell)
        blocks_j = [(s, ell) for s in starts_j]
        Y = random_pool_Y(blocks_j, len(X_j)//3, 5, rng)
        results.append(measures(f"JIT{J}-poolrandom", X_j, Y, ell, starts_j, ell, rng=rng))
        Y2 = nested_Y(starts_j, ell, 5, "randint", rng)
        results.append(measures(f"JIT{J}-nestedrandint", X_j, Y2, ell, starts_j, ell, rng=rng))

    # 5 random-position (full-cell jitter, larger period)
    P2 = 256
    eps = rng.integers(0, P2-ell+1, size=k)
    starts_r = [a*P2+int(eps[a]) for a in range(k)]
    X_r = blocks_from_starts(starts_r, ell)
    blocks_r = [(s, ell) for s in starts_r]
    Y = random_pool_Y(blocks_r, len(X_r)//3, 5, rng)
    results.append(measures("RANDPOS-poolrandom", X_r, Y, ell, starts_r, ell, rng=rng))

    # 6 clustered: C=2 and C=4 dissociated-ish clusters
    kc = 24
    span_c = kc*P
    for C in (2, 4):
        offs = cluster_offsets(C, span_c, 120000, rng)
        if offs is None:
            print(f"cluster_offsets failed C={C}"); continue
        starts_c = []
        cluster_blocks = []
        groups_pts = []
        for o in offs:
            cs = [o + a*P for a in range(kc)]
            cluster_blocks.append([(s, ell) for s in cs])
            groups_pts.append(blocks_from_starts(cs, ell))
            starts_c.extend(cs)
        X_c = blocks_from_starts(starts_c, ell)
        # Y: intra nested randint (fraction phi of budget realised by construction)
        # Build intra Y with length 5 intervals in each block, then subsample blocks to phi.
        Y_intra_all = nested_Y(starts_c, ell, 5, "randint", rng)
        # cross pool Y: pool intervals between different clusters
        all_blocks = [(s, ell) for s in starts_c]
        # cross intervals manually: pairs from different clusters
        # use random_pool_Y on cross block pairs via explicit interval list
        from meso_families import pool_intervals
        # build cross intervals by filtering pool_intervals of whole set is messy;
        # instead: take all pool intervals, keep those whose centre is not in any cluster intra span
        ivs_all = pool_intervals(all_blocks)
        intra_spans = [(o, o+span_c) for o in offs]
        def in_intra(c):
            return any(lo <= c <= hi for lo, hi in intra_spans)
        cross_ivs = [(lo, hi) for lo, hi in ivs_all if not in_intra((lo+hi)/2)]
        target_total = len(X_c)//3
        for phi_name, phi in (("phi50", 0.5), ("phi15", 0.15)):
            # intra: take random subset of Y_intra_all points (blocks) approx phi fraction:
            # simpler: take first phi fraction of blocks' intervals is biased; use rng choice on sorted unique intervals:
            # reconstruct per-block intervals is overkill; subsample points then trim to target_intra by keeping whole intervals:
            # Y_intra_all is union of length-5 intervals; split into runs
            runs = []
            s0 = Y_intra_all[0]; prev = Y_intra_all[0]
            for z in Y_intra_all[1:]:
                if z == prev+1: prev = z
                else: runs.append((s0, prev)); s0 = prev = z
            runs.append((s0, prev))
            rng.shuffle(runs)
            want_intra = int(target_total*phi)
            Y = set()
            for lo, hi in runs:
                if len(Y) >= want_intra: break
                Y.update(range(lo, hi+1))
            # cross: random intervals from cross_ivs
            order = rng.permutation(len(cross_ivs))
            for idx in order:
                if len(Y) >= target_total: break
                lo, hi = cross_ivs[int(idx)]
                L = min(5, hi-lo+1)
                st = int(rng.integers(lo, hi-L+2))
                Y.update(range(st, st+L))
            Y = sorted(Y)
            results.append(measures(f"CLUSTER{C}-{phi_name}", X_c, Y, ell, starts_c, ell, groups_pts=groups_pts, rng=rng))

    # 7 GAP2 toy
    ellg = 16; P1 = 64; k1, k2 = 6, 8
    diam1 = k1*P1; P2g = 5*diam1
    starts_g = [i*P1 + j*P2g for j in range(k2) for i in range(k1)]
    X_g = blocks_from_starts(starts_g, ellg)
    blocks_g = [(s, ellg) for s in starts_g]
    Y = random_pool_Y(blocks_g, len(X_g)//3, 5, rng)
    results.append(measures("GAP2-poolrandom", X_g, Y, ellg, starts_g, ellg, rng=rng))
    Y = top_pool_Y(blocks_g, len(X_g)//3, 5, rng)
    results.append(measures("GAP2-poolTOP", X_g, Y, ellg, starts_g, ellg, rng=rng))
    Y = nested_Y(starts_g, ellg, 5, "randint", rng)
    results.append(measures("GAP2-nestedrandint", X_g, Y, ellg, starts_g, ellg, rng=rng))

    # 8 multiscale: scales 8 / 32 / 128, separated offsets
    starts_ms = []
    blocks_ms = []
    # scale A: ell=8 P=32 k=96 span3072
    sa = [a*32 for a in range(96)]
    # scale B: ell=32 P=128 k=12 span1536 offset 20000
    sb = [20000 + a*128 for a in range(12)]
    # scale C: ell=128 P=512 k=2? use k=3 span1536 offset 40000
    sc = [40000 + a*512 for a in range(3)]
    X_ms = sorted(set(blocks_from_starts(sa, 8)) | set(blocks_from_starts(sb, 32)) | set(blocks_from_starts(sc, 128)))
    Y_ms = sorted(set(nested_Y(sa, 8, 3, "randint", rng)) | set(nested_Y(sb, 32, 11, "randint", rng)) | set(nested_Y(sc, 128, 43, "randint", rng)))
    results.append(measures("MULTISCALE-nested", X_ms, Y_ms, 32, None, None, rng=rng))
    # D_unif per scale sub-unions for Lemma S discussion
    for nm, XX in (("scale8", blocks_from_starts(sa,8)), ("scale32", blocks_from_starts(sb,32)), ("scale128", blocks_from_starts(sc,128))):
        results.append({"name": f"MS-{nm}-alone", "n": len(XX), "D_unif": round(cc.D_uniform(XX),4), "Rmax_over_n": round(cc.Rmax_ordered(XX)/len(XX),4)})

    (OUT/"toys.json").write_text(json.dumps(results, indent=2))
    lines = ["# Mesoscopic toys (Round2 R2-D) — scaling only, lambda~12 caveat", "",
             "| family | n_X | |Y| | D_unif(X) | D_unif(Y) | Rmax_X/n | alpha_lb | how | alpha/ell | alpha/log2n |",
             "|---|---|---|---|---|---|---|---|---|---|"]
    for r in results:
        if "alpha_lb_best" in r:
            lines.append(f"| {r['name']} | {r['n_X']} | {r['n_Y']} | {r.get('D_unif_X')} | {r.get('D_unif_Y')} | {r.get('Rmax_X_over_n')} | {r['alpha_lb_best']} | {r['alpha_lb_best_how']} | {r['alpha_lb_over_ell']} | {r['alpha_lb_over_log2n']} |")
        else:
            lines.append(f"| {r['name']} | {r.get('n')} | - | {r.get('D_unif')} | - | {r.get('Rmax_over_n')} | - | scale-alone | - | - |")
    (OUT/"toys.md").write_text("\n".join(lines)+"\n")
    print("wrote", OUT/"toys.json")


if __name__ == "__main__":
    main()
