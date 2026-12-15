"""Round7 R7-A toy numerics: sum of D-degrees over candidate pools P.

[Toy] N=120000, A_cap=10 free (NOT literal C log^3(2N)); primes ~101 (R6 toy),
S=4096, Lc=512, Lf=64 (R6 two-level toy). Asymptotic literal N/A^7 at A_cap=10
is 0.012 and meaningless at toy density; diagnostics are scale-free ratios:
  avg_deg_D / (|P|/A_cap)   [Turán threshold ratio; <1 => avg bound holds]
  avg_deg_D / |D|           [trivial-bound ratio; <=1 always]
deg_D(x) = #{x' in P, x'!=x : (x+x')/2 in D} computed exactly by reflection
lookup in a boolean array (partners 2y-x for y in D, in-range, in P, !=x).
Greedy alpha_lb are verified independent sets (lower bounds only).
Seed 20261215. Python 3.11.9, NumPy 2.4.6.
"""
import json, math
import numpy as np

SEED = 20261215
N = 120000
A_CAP = 10
PRIMES = [101, 103, 107, 109]
S_COARSE, LC, LF = 4096, 512, 64

rng = np.random.default_rng(SEED)

F_AP = sorted({x for p in PRIMES for x in range(1, N + 1, p)})
F_AP_set = set(F_AP)

# two-level fine blocks (R6 construction)
def two_level_blocks(N, S, Lc, Lf, seed):
    r = np.random.default_rng(seed)
    blocks = []
    t = 0
    while (t + 1) * S <= N:
        base = t * S
        lo = base + Lc // 4
        hi = base + 3 * Lc // 4 - Lf
        if hi > lo:
            s = int(r.integers(lo, hi))
            blocks.append((s, s + Lf - 1))
        t += 1
    return blocks

blocks = two_level_blocks(N, S_COARSE, LC, LF, SEED)
b_c = len(blocks)
D = sorted({x for a, b in blocks for x in range(a, b + 1)})
D_set = set(D)
D_arr = np.array(D, dtype=int)
F = sorted(set(F_AP) | D_set)
n = len(F)

# gaps between D blocks (partition of [1,N]\D)
gaps = []
prev_end = 0
for a, b in blocks:
    if a - 1 >= prev_end + 1:
        gaps.append((prev_end + 1, a - 1))
    prev_end = b
if prev_end + 1 <= N:
    gaps.append((prev_end + 1, N))

def degD_stats(P, name):
    P = sorted(set(int(x) for x in P))
    m = len(P)
    if m == 0:
        return {"name": name, "m": 0}
    isP = np.zeros(N + 2, dtype=bool)
    isP[np.array(P)] = True
    total = 0
    mx = 0
    cnt_positive = 0
    for x in P:
        partners = 2 * D_arr - x
        mask = (partners >= 1) & (partners <= N)
        nb = partners[mask]
        d = int(isP[nb].sum()) - (1 if x in D_set else 0)  # exclude self x'=x iff x in D (y=x)
        # note: if x in D, partner x'=x counted once (y=x); distinct-neighbour deg excludes it.
        total += d
        mx = max(mx, d)
        if d > 0:
            cnt_positive += 1
    avg = total / m
    thr = m / A_CAP
    return {
        "name": name, "m": m, "sum_degD": int(total), "avg_degD": avg,
        "max_degD": int(mx), "frac_x_with_degD>0": cnt_positive / m,
        "turan_threshold_|P|/A_cap": thr,
        "ratio_avg_over_threshold": avg / thr if thr else None,
        "ratio_avg_over_|D|": avg / len(D),
        "literal_|P|*N/A_cap^7": m * N / A_CAP**7,
        "ratio_sum_over_literal_bound": total / (m * N / A_CAP**7) if m else None,
    }

def greedy_alpha_lb(X, Yarr, trials=6, seed=SEED):
    """Verified greedy independent-set lower bound for G(X,Y)."""
    X = sorted(set(int(x) for x in X))
    isX = np.zeros(N + 2, dtype=bool); isX[np.array(X)] = True
    r = np.random.default_rng(seed)
    best = []
    Yarr = np.asarray(sorted(Yarr), dtype=int)
    for _ in range(trials):
        order = r.permutation(len(X))
        blocked = np.zeros(N + 2, dtype=bool)
        chosen = []
        for idx in order:
            x = X[idx]
            if blocked[x]:
                continue
            chosen.append(x)
            partners = 2 * Yarr - x
            mask = (partners >= 1) & (partners <= N)
            nb = partners[mask]
            nb = nb[isX[nb]]
            blocked[nb] = True
            blocked[x] = True
        if len(chosen) > len(best):
            best = chosen
    # verify
    Ys = set(int(y) for y in Yarr)
    for i, a in enumerate(best):
        for b in best[i+1:]:
            if (a + b) % 2 == 0:
                assert (a + b) // 2 not in Ys
    return len(best)

candidates = {}

# 1. random P (size ~n, disjoint from F_AP): X = random 2n then P=X\F_AP
Xrand = sorted(rng.choice(np.arange(1, N + 1), size=2 * n, replace=False).tolist())
P_rand = [x for x in Xrand if x not in F_AP_set]
candidates["P_random_from_Xrand2n"] = P_rand

# 2. interval P: X=[1,2n]
Xint = list(range(1, 2 * n + 1))
P_int = [x for x in Xint if x not in F_AP_set]
candidates["P_interval_[1,2n]"] = P_int

# 3. backbone points themselves as pool: P = F_AP (deg_D inside backbone)
candidates["P_equals_F_AP_backbone"] = list(F_AP)

# 4. block points: P = D \ F_AP
candidates["P_equals_D_minus_AP"] = [x for x in D if x not in F_AP_set]

# 5. D union F_AP = F as pool
candidates["P_equals_F"] = list(F)

# 6. per-slot clusters centred on fine blocks, total size ~n (before AP removal adjust)
target = n
ell = max(2, target // max(b_c, 1))
cluster = []
for a, b in blocks:
    c = (a + b) // 2
    lo = max(1, c - ell // 2); hi = min(N, lo + ell - 1)
    cluster.extend(range(lo, hi + 1))
P_clust = sorted({x for x in cluster if x not in F_AP_set})
candidates[f"P_slot_clusters_centred_on_blocks_ell={ell}"] = P_clust

# 7. per-slot clusters at fixed relative offset (left edge of coarse block) - periodic alignment
cluster2 = []
for t in range(b_c):
    base = t * S_COARSE
    lo = base + LC // 4 + 1
    cluster2.extend(range(lo, min(N, lo + ell - 1) + 1))
P_clust2 = sorted({x for x in cluster2 if x not in F_AP_set})
candidates[f"P_slot_clusters_fixed_offset_ell={ell}"] = P_clust2

# 8. arithmetic progression pool step ~N/n (AP-spread-ish structured)
step = max(1, round(N / n))
P_ap = [x for x in range(1, N + 1, step) if x not in F_AP_set]
candidates[f"P_arthmetic_step={step}"] = P_ap

results = []
for name, P in candidates.items():
    st = degD_stats(P, name)
    results.append(st)
    print(st)

# gap-local diagnostics for random and interval pools
gap_diag = {}
for name, P in [("random", P_rand), ("interval", P_int), ("cluster_centred", P_clust)]:
    per_gap = []
    for (ga, gb) in gaps:
        cnt = sum(1 for x in P if ga <= x <= gb)
        per_gap.append(cnt)
    maxgap_len = max(gb - ga + 1 for ga, gb in gaps)
    # local thresholds for max gap (by pool count)
    ag, bg = gaps[int(np.argmax(per_gap))]
    glen = bg - ag + 1
    Ti = []
    for i, pi in enumerate(PRIMES):
        s = sum(glen / (2 * pi * pj) + 1 for j, pj in enumerate(PRIMES) if j != i)
        Ti.append(A_CAP * (1 + s))
    sumTi = sum(Ti)
    gap_diag[name] = {
        "n_gaps": len(gaps), "max_gap_length": maxgap_len,
        "max_pool_in_one_gap": int(max(per_gap)), "avg_pool_per_gap": float(np.mean(per_gap)),
        "best_gap": [int(ag), int(bg)], "best_gap_len": int(glen),
        "local_Ti": Ti, "local_sum_Ti": float(sumTi),
        "local_turan_ratio_pool_over_sumTi": float(max(per_gap) / (sumTi + 1)),
    }
    print(name, gap_diag[name])

# global alpha_lb for X candidates (lower bounds only)
alpha_diag = {}
Farr = np.array(F)
for name, X in [("X_random_2n", Xrand), ("X_interval_2n", Xint)]:
    lb = greedy_alpha_lb(X, Farr)
    alpha_diag[name] = {"alpha_lb_greedy": lb, "A_cap": A_CAP, "certified_not_cheap_by_lb": lb > A_CAP}
    print(name, alpha_diag[name])

out = {
    "meta": {"N": N, "A_cap_toy": A_CAP, "seed": SEED, "primes": PRIMES,
             "S_coarse": S_COARSE, "Lc": LC, "Lf": LF, "b_c": b_c,
             "n_AP": len(F_AP), "n_D": len(D), "n_F": n,
             "eps_toy_|D|/n": len(D) / n,
             "note": "Toy distortion: literal N/A_cap^7=0.012; use ratio_avg_over_threshold. "
                     "Toy primes/gaps do NOT satisfy asymptotic exponent relations (p_i << A^6.4, gap << A^11)."},
    "degD": results,
    "gap_local": gap_diag,
    "alpha_lb": alpha_diag,
    "blocks_first_few": blocks[:5],
    "gaps_count": len(gaps),
}
with open("results/toy_degrees.json", "w") as f:
    json.dump(out, f, indent=2)
print("wrote results/toy_degrees.json")
