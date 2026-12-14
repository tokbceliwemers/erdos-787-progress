"""Phase5 adversarial capacity constructions: runs all families, writes results.json.

Honesty labels:
- W_lower_* : rigorous lower bound on W(F) (exhibited p, exact E by convolution).
- W_upper_sumset : rigorous upper bound on W(F) (=|F+F|, Cauchy-Schwarz).
- optimizer E_best_found : numerical upper bound on min E (heuristic search).
- alpha_lb / alpha_lb_fast : FOUND independent set size (rigorous LOWER bound on alpha).
- exact alpha: CP-SAT status reported verbatim where computed.
No alpha upper bound is claimed from heuristics anywhere in this script.
"""
import sys, os, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from capacity_core import (W_bracket, alpha_lb_fast, int_midpoint_pool, sum_counts,
                           E_uniform, sumset_size, exact_alpha_cpsat, E_of_p)

SEED = 20261215
RESULTS = {"seed": SEED, "families": {}, "analytic_table": [], "exact_alpha_small": []}
T0 = time.time()


def log(*a):
    print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)


def layer_record(F, do_opt=False, seed=0):
    b = W_bracket(sorted(F), do_optimize=do_opt, seed=seed)
    b["W_over_n_lower_uniform"] = b["W_lower_uniform(=1/E_unif)"] / b["n"]
    return b


def genuine_check(X, Y):
    """Y subset of integer distinct-pair midpoint pool of X? Returns uncovered count."""
    pool = int_midpoint_pool(sorted(X))
    Yset = set(Y)
    return len(Yset - pool), pool


# ---------------------------------------------------------------- FAM-HYB
def fam_hybrid():
    log("FAM-HYB (Phase1 toy design scaled): N=20000 q=0.08 shared backbone")
    N, q, B = 20000, 0.08, 400
    rng = np.random.default_rng(SEED)
    R = rng.random(N + 1) < q
    R[0] = False

    def layer(i):
        ind = np.zeros(N + 1, dtype=bool)
        if i == 0:
            ind[1:] = True
            return sorted(np.where(ind)[0].tolist()), []
        ivs = []
        ell = N // (2 * 3 ** i)
        for c in (N // 4, 3 * N // 4):
            lo = c - ell // 2
            ind[lo:lo + ell] = True
            ivs.append((int(lo), int(lo + ell - 1), int(ell)))
        Ii = np.zeros(N + 1, dtype=bool)
        Ii[1 + i * B:N - i * B + 1] = True
        backbone = sorted(np.where(R & Ii)[0].tolist())
        ind |= (R & Ii)
        return sorted(np.where(ind)[0].tolist()), {"blocks": ivs, "backbone_n": len(backbone),
                                                    "backbone": backbone}
    layers, meta = {}, {}
    for i in range(4):
        F, mm = layer(i)
        layers[i] = F
        meta[i] = mm
    steps = []
    realized = {0: layers[0]}
    for i in range(3):
        # realized chain recursed properly: F_{i+1}^real = definitional F_{i+1} ∩ pool(F_i^real)
        X, Y = realized[i], layers[i + 1]
        unc, pool = genuine_check(X, Y)
        Yreal = sorted(set(Y) & pool)
        realized[i + 1] = Yreal
        steps.append({"step": i, "n_X_realized": len(X), "n_Y_definition": len(Y),
                      "uncovered_by_pool_of_realized_X": unc, "n_Y_realized": len(Yreal),
                      "ratio_realized": len(Yreal) / len(X),
                      "ratio_in_[1/4,1/2]": bool(0.25 <= len(Yreal) / len(X) <= 0.5)})
        log(f" HYB step{i}: |X|={len(X)} |Y|={len(Y)} uncovered={unc} realized_ratio={len(Yreal)/len(X):.3f}")
    # NOTE: realized F_{i+1} may differ from definitional F_{i+1}; W computed on BOTH
    # definitional layers (capacity of the Phase1-described sets) and realized chain.
    rec = {"design": "Phase1 toy: two blocks centers N/4,3N/4 ell_i=N/(2*3^i), shared Bernoulli(q=0.08) backbone, I_i shrink B=400/step",
           "N": N, "q": q, "B": B, "steps": steps, "layers": {}}
    for i in range(4):
        F = layers[i]
        do_opt = i <= 2
        b = layer_record(F, do_opt=do_opt, seed=SEED + i)
        bb = meta[i].get("backbone") if isinstance(meta[i], dict) else None
        b["backbone_n"] = (len(bb) if bb else (len(F) if i == 0 else None))
        if bb:
            bback = layer_record(bb, do_opt=False)
            b["backbone_W_lower_uniform"] = bback["W_lower_uniform(=1/E_unif)"]
            b["note_backbone"] = "W(F_i) >= W(backbone) by monotonicity (p supported on subset)"
        rec["layers"][f"F{i}_definitional"] = b
        log(f" HYB F{i}: n={b['n']} W_lb_unif={b['W_lower_uniform(=1/E_unif)']:.1f} W_ub={b['W_upper_sumset']:.0f} backbone_lb={b.get('backbone_W_lower_uniform')}")
    for i in range(3):
        X = realized[i]
        Y = realized[i + 1]
        sz, how, U = alpha_lb_fast(X, Y, seed=SEED + 100 + i, n_trials=8)
        steps[i]["alpha_lb_realized"] = sz
        steps[i]["alpha_lb_how"] = how
        log(f" HYB step{i} alpha_lb={sz} ({how})")
    RESULTS["families"]["HYB_phase1_toy_scaled"] = rec


# ---------------------------------------------------------------- FAM-RAND
def fam_rand():
    log("FAM-RAND uniform thinning N=6000")
    N = 6000
    rng = np.random.default_rng(SEED + 7)
    X = list(range(N))
    rec = {"layers": [], "steps": []}
    for i in range(6):
        b = layer_record(X, do_opt=(i <= 3), seed=SEED + i)
        rec["layers"].append({"i": i, **b})
        log(f" RAND F{i}: n={b['n']} W_lb_unif={b['W_lower_uniform(=1/E_unif)']:.1f} W_ub={b['W_upper_sumset']:.0f}")
        if i == 5:
            break
        pool = sorted(int_midpoint_pool(X))
        m = max(2, round(len(X) / 3))
        Y = sorted(rng.choice(pool, size=min(m, len(pool)), replace=False).tolist())
        sz, how, U = alpha_lb_fast(X, Y, seed=SEED + i, n_trials=8)
        rec["steps"].append({"step": i, "nX": len(X), "nY": len(Y), "ratio": len(Y) / len(X),
                             "pool_size": len(pool), "alpha_lb": sz, "alpha_lb_how": how})
        log(f" RAND step{i}: alpha_lb={sz} ({how})")
        X = Y
    RESULTS["families"]["RAND_uniform_control"] = rec


# ---------------------------------------------------------------- FAM-INT
def fam_int():
    log("FAM-INT central interval chain N=6000")
    N = 6000
    X = list(range(N))
    rec = {"layers": [], "steps": []}
    for i in range(7):
        b = layer_record(X, do_opt=(i <= 3), seed=SEED + i)
        rec["layers"].append({"i": i, **b})
        log(f" INT F{i}: n={b['n']} W_lb_unif={b['W_lower_uniform(=1/E_unif)']:.1f} W_ub={b['W_upper_sumset']:.0f}")
        if i == 6:
            break
        pool = sorted(int_midpoint_pool(X))
        m = max(2, round(len(X) / 3))
        c = N // 2
        cand = [z for z in pool if abs(z - c) < m]
        cand.sort(key=lambda z: abs(z - c))
        Y = sorted(cand[:m])
        sz, how, U = alpha_lb_fast(X, Y, seed=SEED + i, n_trials=6)
        # exact slab size (rigorous alpha lower bound, gap lemma)
        Yset_lo, Yset_hi = (min(Y), max(Y)) if Y else (None, None)
        slab_below = sum(1 for x in X if x < Yset_lo) if Y else 0
        slab_above = sum(1 for x in X if x > Yset_hi) if Y else 0
        rec["steps"].append({"step": i, "nX": len(X), "nY": len(Y), "ratio": len(Y) / len(X),
                             "alpha_lb": sz, "alpha_lb_how": how,
                             "slab_below_exact": slab_below, "slab_above_exact": slab_above,
                             "slab_max_rigorous": max(slab_below, slab_above)})
        log(f" INT step{i}: alpha_lb={sz} slab_max={max(slab_below, slab_above)} ({how})")
        X = Y
    RESULTS["families"]["INT_central_interval"] = rec


# ---------------------------------------------------------------- FAM-BLOCKAP
def fam_blockap():
    log("FAM-BLOCKAP periodic blocks mod48 N=6000")
    N, P, BW = 6000, 48, 16
    rng = np.random.default_rng(SEED + 11)
    X = list(range(N))
    rec = {"layers": [], "steps": [], "pattern_period": P, "pattern_width": BW}
    for i in range(4):
        b = layer_record(X, do_opt=(i <= 2), seed=SEED + i)
        rec["layers"].append({"i": i, **b})
        log(f" BLOCKAP F{i}: n={b['n']} W_lb_unif={b['W_lower_uniform(=1/E_unif)']:.1f} W_ub={b['W_upper_sumset']:.0f}")
        if i == 3:
            break
        pool = sorted(int_midpoint_pool(X))
        m = max(2, round(len(X) / 3))
        pat = [z for z in pool if (z % P) < BW]
        added = removed = 0
        if len(pat) > m:
            keep = sorted(rng.choice(pat, size=m, replace=False).tolist())
            removed = len(pat) - m
        else:
            keep = list(pat)
            rest = [z for z in pool if z not in set(pat)]
            need = m - len(keep)
            if need > 0:
                keep += rng.choice(rest, size=min(need, len(rest)), replace=False).tolist()
                added = min(need, len(rest))
        Y = sorted(keep)
        sz, how, U = alpha_lb_fast(X, Y, seed=SEED + i, n_trials=8)
        rec["steps"].append({"step": i, "nX": len(X), "nY": len(Y), "ratio": len(Y) / len(X),
                             "pattern_in_pool": len(pat), "removed_to_fit": removed, "added_fill": added,
                             "alpha_lb": sz, "alpha_lb_how": how})
        log(f" BLOCKAP step{i}: alpha_lb={sz} ({how}) fill_added={added}")
        X = Y
    RESULTS["families"]["BLOCKAP_periodic48"] = rec


# ---------------------------------------------------------------- FAM-APSTEP
def residue_class_verified(X, Y, D, r):
    """Is X_r independent in G(X,Y)? Verified via distinct-pair sums of X_r vs 2Y."""
    U = [x for x in X if x % D == r]
    if len(U) < 2:
        return len(U), True
    rr, lo = sum_counts(U)
    Uset = set(U)
    Y2 = set(2 * y for y in Y)
    for i in np.where(rr > 0)[0]:
        s = 2 * lo + int(i)
        distinct = int(rr[i]) - (1 if (s % 2 == 0 and (s // 2) in Uset) else 0)
        if distinct > 0 and s in Y2:
            return len(U), False
    return len(U), True


def fam_apstep():
    log("FAM-APSTEP nested AP steps D=3,9,27 N=6000")
    N = 6000
    rng = np.random.default_rng(SEED + 13)
    X = list(range(N))
    rec = {"layers": [], "steps": []}
    for i in range(4):
        b = layer_record(X, do_opt=(i <= 2), seed=SEED + i)
        rec["layers"].append({"i": i, **b})
        log(f" APSTEP F{i}: n={b['n']} W_lb_unif={b['W_lower_uniform(=1/E_unif)']:.1f} W_ub={b['W_upper_sumset']:.0f}")
        if i == 3:
            break
        D = 3 ** (i + 1)
        pool = sorted(int_midpoint_pool(X))
        ap = [z for z in pool if z % D == 0]
        m = max(2, round(len(X) / 3))
        take = min(m, len(ap))
        Y = sorted(rng.choice(ap, size=take, replace=False).tolist()) if take else []
        fill = 0
        if len(Y) < m:
            rest = [z for z in pool if z % D != 0]
            need = m - len(Y)
            Y = sorted(Y + rng.choice(rest, size=min(need, len(rest)), replace=False).tolist())
            fill = need
        # largest non-main residue class of X mod D, verified independent?
        cls_info = []
        for r in range(D):
            sz_r, indep = residue_class_verified(X, Y, D, r)
            cls_info.append({"r": r, "size": sz_r, "verified_independent": bool(indep)})
        nonmain = [c for c in cls_info if c["r"] != 0]
        max_nonmain = max((c["size"] for c in nonmain if c["verified_independent"]), default=0)
        sz, how, U = alpha_lb_fast(X, Y, seed=SEED + i, n_trials=6)
        rec["steps"].append({"step": i, "D_next": D, "nX": len(X), "nY": len(Y), "ratio": len(Y) / len(X),
                             "ap_pool_size": len(ap), "fill_off_AP": fill,
                             "largest_verified_independent_nonmain_class": max_nonmain,
                             "alpha_lb": sz, "alpha_lb_how": how})
        log(f" APSTEP step{i} D={D}: alpha_lb={sz} max_nonmain_class={max_nonmain} fill={fill} ({how})")
        X = Y
    RESULTS["families"]["APSTEP_nested"] = rec


# ---------------------------------------------------------------- FAM-GREEDY
def greedy_candidates(X, seed):
    rng = np.random.default_rng(seed)
    Nspan = max(X) - min(X) + 1
    pool = sorted(int_midpoint_pool(X))
    m = max(2, round(len(X) / 3))
    cands = {}

    def pick_from(pop, tag):
        pop = list(pop)
        if len(pop) >= m:
            return sorted(rng.choice(pop, size=m, replace=False).tolist())
        rest = [z for z in pool if z not in set(pop)]
        need = m - len(pop)
        extra = rng.choice(rest, size=min(need, len(rest)), replace=False).tolist() if rest else []
        return sorted(pop + extra)

    cands["uniform"] = pick_from(pool, "uniform")
    cen = (min(X) + max(X)) // 2
    cands["interval"] = sorted(sorted([z for z in pool if abs(z - cen) < m], key=lambda z: abs(z - cen))[:m])
    cands["AP_step3"] = pick_from([z for z in pool if z % 3 == 0], "ap3")
    # hybrid: two blocks + backbone fill
    lo_, hi_ = min(X), max(X)
    blocks = []
    for cen_b in (lo_ + Nspan // 4, lo_ + 3 * Nspan // 4):
        ell = max(4, m // 4)
        blocks += [z for z in pool if cen_b - ell // 2 <= z < cen_b - ell // 2 + ell]
    cands["hybrid_blocks"] = pick_from(sorted(set(blocks)), "hybrid")
    for ell in (6, 18):
        bl = []
        step = max(ell + 2, Nspan // max(1, (m // ell)))
        s = lo_
        while s <= hi_ and len(bl) < m:
            bl += [z for z in pool if s <= z < s + ell]
            s += step
        cands[f"manyblocks_ell{ell}"] = pick_from(sorted(set(bl)), f"mb{ell}")
    cands["periodic48"] = pick_from([z for z in pool if (z % 48) < 16], "per48")
    return pool, m, cands


def fam_greedy():
    log("FAM-GREEDY small-N capacity descent N=900")
    N = 900
    rec = {"trajectories": {}}
    for traj in ("uniform_choice", "greedy_minW_among_alpha_lb_acceptable"):
        X = list(range(N))
        steps = []
        for i in range(4):
            if len(X) < 40:
                break
            pool, m, cands = greedy_candidates(X, SEED + 1000 + i)
            evals = {}
            for name, Y in cands.items():
                sz, how, U = alpha_lb_fast(X, Y, seed=SEED + 2000 + i, n_trials=8)
                b = layer_record(Y, do_opt=True, seed=SEED + i)
                evals[name] = {"nY": len(Y), "alpha_lb": sz, "alpha_lb_how": how,
                               "W_lower_uniform": b["W_lower_uniform(=1/E_unif)"],
                               "W_lower_best": b.get("W_lower_best"),
                               "W_upper_sumset": b["W_upper_sumset"]}
            a_unif = evals["uniform"]["alpha_lb"]
            eligible = {k: v for k, v in evals.items() if v["alpha_lb"] <= max(1.3 * a_unif, a_unif + 5)}
            chosen = "uniform" if traj == "uniform_choice" else min(
                eligible, key=lambda k: (evals[k]["W_upper_sumset"], evals[k]["W_lower_best"] or 1e18))
            steps.append({"step": i, "nX": len(X), "m_target": m, "alpha_lb_uniform": a_unif,
                          "eligible": sorted(eligible.keys()), "chosen": chosen,
                          "candidates": evals})
            log(f" GREEDY[{traj}] step{i}: nX={len(X)} chosen={chosen} " +
                " ".join(f"{k}:a{v['alpha_lb']}/Wub{v['W_upper_sumset']:.0f}" for k, v in evals.items()))
            X = sorted(cands[chosen])
        rec["trajectories"][traj] = {"steps": steps}
    rec["caveat"] = ("Eligibility uses alpha_lb (lower bound) only: a candidate accepted here may have "
                     "true alpha >> A. Greedy-minW uses rigorous W_upper_sumset plus heuristic W_lower_best. "
                     "Numerical experiment only; no cheapness is proved.")
    RESULTS["families"]["GREEDY_capacity_descent_small"] = rec


# ---------------------------------------------------------------- FAM-2D
def fam_2d():
    log("FAM-2D grid embedding L=48")
    L, M2 = 48, 4 * 96
    grid = [(a, b) for a in range(L) for b in range(L)]

    def pool2(Xpts):
        # integer midpoints in both coords via 2D FFT indicator on [0,2L)^2 scaled coords as-is (values 0..L-1)
        arr = np.zeros((2 * L, 2 * L))
        for (a, b) in Xpts:
            arr[a, b] = 1.0
        F = np.fft.rfft2(arr, s=(4 * L, 4 * L))
        conv = np.fft.irfft2(F * F, s=(4 * L, 4 * L))
        cnt = np.rint(conv).astype(int)
        mp = set()
        Xset = set(Xpts)
        for sa in range(0, 2 * L - 1):
            for sb in range(0, 2 * L - 1):
                if cnt[sa, sb] <= 0 or sa % 2 or sb % 2:
                    continue
                z = (sa // 2, sb // 2)
                distinct = int(cnt[sa, sb]) - (1 if z in Xset else 0)
                if distinct > 0:
                    mp.add(z)
        return mp

    def W_bracket_2d(pts):
        arr = np.zeros((2 * L, 2 * L))
        for (a, b) in pts:
            arr[a, b] = 1.0
        F = np.fft.rfft2(arr, s=(4 * L, 4 * L))
        conv = np.fft.irfft2(F * F, s=(4 * L, 4 * L))
        cnt = np.rint(conv).astype(np.int64)
        ss = int(np.sum(cnt > 0))
        E_unif = float(np.sum(cnt.astype(np.float64) ** 2) / len(pts) ** 4)
        return {"n": len(pts), "sumset_size": ss, "E_uniform": E_unif,
                "W_lower_uniform": 1.0 / E_unif, "W_upper_sumset": float(ss)}

    def alpha_lb_2d(Xpts, Ypts, seed=0, trials=8):
        Xidx = {p: i for i, p in enumerate(sorted(Xpts))}
        Yl = sorted(Ypts)
        n = len(Xidx)
        rng = np.random.default_rng(seed)
        neighbors = []
        for p in sorted(Xpts):
            nb = []
            for (y1, y2) in Yl:
                q = (2 * y1 - p[0], 2 * y2 - p[1])
                if q in Xidx and q != p:
                    nb.append(Xidx[q])
            neighbors.append(nb)

        def greedy(order):
            forb = np.zeros(n, bool)
            sel = []
            for v in order:
                if not forb[v]:
                    sel.append(int(v))
                    forb[v] = True
                    forb[neighbors[v]] = True
            return sel

        best, how = [], "none"
        for t in range(trials):
            sel = greedy(rng.permutation(n))
            if len(sel) > len(best):
                best, how = sel, f"random_{t}"
        # slices: fixed row / column (candidate sets, verified by caller if needed)
        for coord in (0, 1):
            vals = sorted(set(p[coord] for p in Xpts))
            for val in vals:
                idxs = [Xidx[p] for p in Xpts if p[coord] == val]
                sel = greedy(rng.permutation(idxs)) if False else None
                # greedy restricted:
                forb = np.ones(n, bool)
                for i in idxs:
                    forb[i] = False
                sel = []
                for v in rng.permutation(idxs):
                    if not forb[int(v)]:
                        sel.append(int(v)); forb[int(v)] = True; forb[neighbors[int(v)]] = True
                if len(sel) > len(best):
                    best, how = sel, f"slice_coord{coord}={val}_greedy"
        U = [sorted(Xpts)[i] for i in best]
        return len(best), how, U

    def verify_indep_2d(U, Ypts):
        Ys = set(Ypts)
        for i in range(len(U)):
            for j in range(i + 1, len(U)):
                s = (U[i][0] + U[j][0], U[i][1] + U[j][1])
                if s[0] % 2 == 0 and s[1] % 2 == 0 and (s[0] // 2, s[1] // 2) in Ys:
                    return False
        return True

    pool = pool2(grid)
    m = len(grid) // 3
    rng = np.random.default_rng(SEED + 21)
    cands = {}
    cands["prod_random"] = sorted(rng.choice(sorted(pool), size=m, replace=False).tolist())
    rows = sorted(rng.choice(L, size=L // 3, replace=False).tolist())
    cands["strip_rows"] = sorted([p for p in pool if p[1] in set(rows)])[:m]
    if len(cands["strip_rows"]) < m:
        rest = [p for p in pool if p not in set(cands["strip_rows"])]
        cands["strip_rows"] = sorted(cands["strip_rows"] + rng.choice(rest, size=m - len(cands["strip_rows"]), replace=False).tolist())
    cols = sorted(rng.choice(L, size=L // 3, replace=False).tolist())
    cands["strip_cols_rotated"] = sorted([p for p in pool if p[0] in set(cols)])[:m]
    if len(cands["strip_cols_rotated"]) < m:
        rest = [p for p in pool if p not in set(cands["strip_cols_rotated"])]
        cands["strip_cols_rotated"] = sorted(cands["strip_cols_rotated"] + rng.choice(rest, size=m - len(cands["strip_cols_rotated"]), replace=False).tolist())
    d = 9
    X1 = sorted(rng.choice(L, size=d, replace=False).tolist())
    Y1 = sorted(rng.choice(L, size=d, replace=False).tolist())
    slab = sorted([p for p in pool if p[0] in set(X1) or p[1] in set(Y1)])
    cands["slab_union"] = slab[:m] if len(slab) >= m else slab + rng.choice([p for p in pool if p not in set(slab)], size=m - len(slab), replace=False).tolist()
    cands["interval_x_slab"] = sorted([p for p in pool if L // 3 <= p[0] < 2 * L // 3])[:m]
    if len(cands["interval_x_slab"]) < m:
        rest = [p for p in pool if p not in set(cands["interval_x_slab"])]
        cands["interval_x_slab"] = sorted(cands["interval_x_slab"] + rng.choice(rest, size=m - len(cands["interval_x_slab"]), replace=False).tolist())
    rec = {"L": L, "n0": len(grid), "pool_size": len(pool), "candidates": {}}
    for name, Ypts in cands.items():
        Ypts = [tuple(p) for p in Ypts]
        sz, how, U = alpha_lb_2d(grid, Ypts, seed=SEED)
        ver = verify_indep_2d(U, Ypts) if len(U) <= 600 else None
        wb = W_bracket_2d(Ypts)
        rec["candidates"][name] = {"nY": len(Ypts), "alpha_lb": sz, "alpha_lb_how": how,
                                    "verified_independent": ver, **wb}
        log(f" 2D {name}: alpha_lb={sz} ({how}) W_lb={wb['W_lower_uniform']:.1f} W_ub={wb['W_upper_sumset']}")
    # one extra step from slab_union: random F2
    F1 = [tuple(p) for p in cands["slab_union"]]
    pool1 = pool2(F1)
    m2 = len(F1) // 3
    F2 = sorted(rng.choice(sorted(pool1), size=min(m2, len(pool1)), replace=False).tolist())
    sz, how, U = alpha_lb_2d(F1, F2, seed=SEED + 1)
    rec["slab_union_step2"] = {"nF1": len(F1), "pool1_size": len(pool1), "nF2": len(F2),
                               "alpha_lb": sz, "alpha_lb_how": how, **W_bracket_2d([tuple(p) for p in F2])}
    log(f" 2D slab step2: alpha_lb={sz} ({how})")
    RESULTS["families"]["TWOD_strips_slabunion"] = rec


# ---------------------------------------------------------------- exact small
def exact_small():
    log("EXACT small CP-SAT instances N=320")
    N = 320
    rng = np.random.default_rng(SEED + 31)
    X = list(range(N))
    pool = sorted(int_midpoint_pool(X))
    m = round(N / 3)
    ap_pool = [z for z in pool if z % 3 == 0]
    insts = {
        "uniform": sorted(rng.choice(pool, size=m, replace=False).tolist()),
        "AP_step3": sorted(rng.choice(ap_pool, size=min(m, len(ap_pool)), replace=False).tolist()),
        "interval": list(range(N // 3, N // 3 + m)),
    }
    for name, Y in insts.items():
        out = exact_alpha_cpsat(X, Y, time_limit_s=20.0)
        out["instance"] = name
        RESULTS["exact_alpha_small"].append(out)
        log(f" EXACT {name}: {out}")


# ---------------------------------------------------------------- analytic
def analytic():
    rows = []
    for lam in [12.0, 50.0, 200.0, 1000.0, 1e4, 1e6, 1e8]:
        for C in (1.0, 1152.0):
            A = C * lam ** 3
            t_tgt = math.ceil(4 * math.log2(2 * A))
            hB = math.floor(math.log(lam) / (2 * math.log(3)))
            hP1 = math.floor(math.log(lam) / (4 * math.log(3)))
            hC = math.floor(3 * math.log(lam) / math.log(3))
            t_cross_int = math.log(8 * A * A) / math.log(3)
            rows.append({
                "lambda": lam, "C": C, "A": A, "t_target_ceil(4log2(2A))": t_tgt,
                "h_B(p>=lam^-1/2)": hB, "h_Phase1toy(floor(loglam/4log3))": hP1,
                "h_randC(p>=lam^-3)": hC, "h_B/t_target": hB / t_tgt,
                "h_Phase1_over_t_target": hP1 / t_tgt,
                "h_randC_over_t_target": hC / t_tgt,
                "cap_rho2_q>=lam^-3_over_t_target": (3 * math.log2(lam)) / t_tgt,
                "cap_rho3_q>=lam^-3_over_t_target": (3 * math.log(lam) / math.log(3)) / t_tgt,
                "t_cross_WHERE_N*3^-t=N/(8A^2)": t_cross_int,
                "D_needed_for_AP_W<=N/(8A^2)_via_|F+F|<=2N/D": 16 * A * A,
                "log10_trim_totalUpper_t*pminlam-1/2_over_N": (
                    math.log10(t_tgt * 2 * A * lam ** 0.5) - lam / math.log(10) + math.log10(2)),
            })
    RESULTS["analytic_table"] = rows
    for r in rows:
        log(f" ANALYTIC lam={r['lambda']:g} C={r['C']:g} t_tgt={r['t_target_ceil(4log2(2A))']} hB={r['h_B(p>=lam^-1/2)']} hC={r['h_randC(p>=lam^-3)']} t_cross_int={r['t_cross_WHERE_N*3^-t=N/(8A^2)']:.2f}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "hybrid"):
        fam_hybrid()
    if which in ("all", "rand"):
        fam_rand()
    if which in ("all", "int"):
        fam_int()
    if which in ("all", "blockap"):
        fam_blockap()
    if which in ("all", "apstep"):
        fam_apstep()
    if which in ("all", "greedy"):
        fam_greedy()
    if which in ("all", "twod"):
        fam_2d()
    if which in ("all", "exact"):
        exact_small()
    if which in ("all", "analytic"):
        analytic()
    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "results.json")
    with open(outpath, "w") as f:
        json.dump(RESULTS, f, indent=1)
    log("wrote", outpath, f"elapsed {time.time()-T0:.1f}s")
