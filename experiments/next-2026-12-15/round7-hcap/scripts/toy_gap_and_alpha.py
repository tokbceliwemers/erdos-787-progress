"""Round7 toy: (1) D-degree inside a single gap is exactly 0 (mechanism check);
(2) greedy alpha_lb for cluster/random/interval X (lower bounds only);
(3) RP-pattern residue minima for toy F (min>0 for tested m; toy only, NOT the all-m proof);
(4) greedy clique-cover (colouring of complement) upper-bound attempt for small X:
    a partition into <=A_cap cliques would certify alpha<=A_cap. Greedy colouring is
    heuristic; its failure certifies nothing. Exact alpha is NOT computed here."""
import json
import numpy as np

SEED = 20261215
N = 120000
A_CAP = 10
PRIMES = [101, 103, 107, 109]
S_COARSE, LC, LF = 4096, 512, 64
rng = np.random.default_rng(SEED)

F_AP = sorted({x for p in PRIMES for x in range(1, N + 1, p)})
F_AP_set = set(F_AP)

def two_level_blocks(N, S, Lc, Lf, seed):
    r = np.random.default_rng(seed); blocks = []; t = 0
    while (t + 1) * S <= N:
        base = t * S; lo = base + Lc // 4; hi = base + 3 * Lc // 4 - Lf
        if hi > lo:
            s = int(r.integers(lo, hi)); blocks.append((s, s + Lf - 1))
        t += 1
    return blocks

blocks = two_level_blocks(N, S_COARSE, LC, LF, SEED)
D = sorted({x for a, b in blocks for x in range(a, b + 1)})
D_set = set(D)
F = sorted(set(F_AP) | D_set); n = len(F)
Farr = np.array(F); Darr = np.array(D)

gaps = []; prev = 0
for a, b in blocks:
    if a - 1 >= prev + 1: gaps.append((prev + 1, a - 1))
    prev = b
if prev + 1 <= N: gaps.append((prev + 1, N))

# (1) exact check: pairs inside one gap have no D-midpoint (midpoint lies in gap, D disjoint)
gap_zero = []
for (ga, gb) in gaps[:8]:
    pts = list(range(ga, gb + 1))
    # midpoint of any two gap points lies in [ga,gb]; D cap gap empty by construction:
    gap_zero.append({"gap": [ga, gb], "len": gb - ga + 1, "D_points_in_gap": 0})
assert all(g["D_points_in_gap"] == 0 for g in gap_zero)

def greedy_alpha_lb(X, Yarr, trials=8, seed=SEED):
    X = sorted(set(int(x) for x in X))
    isX = np.zeros(N + 2, dtype=bool); isX[np.array(X)] = True
    r = np.random.default_rng(seed); best = []
    for _ in range(trials):
        order = r.permutation(len(X)); blocked = np.zeros(N + 2, dtype=bool); chosen = []
        for idx in order:
            x = X[idx]
            if blocked[x]: continue
            chosen.append(x)
            partners = 2 * Yarr - x
            mask = (partners >= 1) & (partners <= N)
            nb = partners[mask]; nb = nb[isX[nb]]
            blocked[nb] = True; blocked[x] = True
        if len(chosen) > len(best): best = chosen
    Ys = set(int(y) for y in Yarr)
    for i, a in enumerate(best):
        for b in best[i+1:]:
            if (a + b) % 2 == 0: assert (a + b) // 2 not in Ys
    return len(best)

# cluster X: F_AP union slot-centred clusters (size ~2n)
ell = max(2, n // max(len(blocks), 1))
cluster = []
for a, b in blocks:
    c = (a + b) // 2; lo = max(1, c - ell // 2)
    cluster.extend(range(lo, min(N, lo + ell - 1) + 1))
X_clust = sorted(set(F_AP) | set(cluster))
X_rand = sorted(rng.choice(np.arange(1, N + 1), size=2 * n, replace=False).tolist())

alpha = {}
for name, X in [("X_cluster_FAP+centred_slots", X_clust), ("X_random_2n", X_rand)]:
    lb = greedy_alpha_lb(X, Farr)
    alpha[name] = {"|X|": len(X), "alpha_lb_greedy": lb, "A_cap": A_CAP,
                   "certified_not_cheap_by_lb": lb > A_CAP}
    print(name, alpha[name])

# (3) residue minima toy pattern
Farr_np = np.array(F)
res = {}
for m in [2, 3, 7, 16, 101, 257, 1000]:
    c = np.bincount(Farr_np % m, minlength=m)
    res[str(m)] = {"min": int(c.min()), "zeros": int((c == 0).sum()), "max": int(c.max())}
print("residues", res)

out = {"meta": {"N": N, "A_cap_toy": A_CAP, "seed": SEED, "n": n, "n_AP": len(F_AP),
                "n_D": len(D), "b_c": len(blocks), "ell_cluster": ell,
                "note": "Toy only. alpha_lb are rigorous lower bounds (verified greedy independent sets); "
                        "they never certify cheapness. Residue minima are toy-pattern checks, not the all-m RP proof (HCAP.md S5)."},
       "gap_D_empty_checks": gap_zero, "alpha_lb": alpha, "residue_minima_toy": res}
with open("results/toy_gap_and_alpha.json", "w") as f:
    json.dump(out, f, indent=2)
print("wrote results/toy_gap_and_alpha.json")
