"""Heavy/spread multi-modulus pool mechanism (Theorem B in MULTIMODULUS.md), toy scale.

F = union of k prime-step APs (residue 1 mod p_i) in [1,N].
For candidate sources X (|X|>=2|F|) and a free A_cap:
  B_i = A_cap * (1 + sum_{j!=i} (N/(2 p_i p_j)+1))   [proof thresholds]
  heavy: some non-self class mod 2p_i has occupancy > B_i  -> pool = that class
  spread: otherwise -> pool = X \\ F
Inside the pool we (a) verify zero edges via the heavy component i (heavy case),
(b) compute exact average degree in G(pool,F) by neighbour enumeration via F,
(c) report Turan/Caro-Wei lower bound |pool|/(dbar+1) and a greedy
    (random-order) independent set size. Both are rigorous lower bounds on alpha.
Toy scaling: A_cap is free; proof inequalities (pool > A*sum B_i etc.) are
checked and reported, and are NOT expected to hold at large A_cap at this N.
"""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "heavy_spread.json")

N = 120000
primes = [997, 1009, 1013, 1019]
k = len(primes)

def ap_points(p, residue=1):
    r = residue % p
    return list(range(r if r >= 1 else p, N + 1, p))

def union_ap(primes):
    F = set()
    for p in primes: F.update(ap_points(p, 1))
    return sorted(F)

F = union_ap(primes); Fset = set(F); n = len(F)
print("N", N, "primes", primes, "n=|F|", n)

def complement_class(r, p):
    # r* mod 2p: r* = 2-r (mod p), r* = r (mod 2); p odd
    base = (2 - r) % p
    for cand in (base, base + p):
        if cand % 2 == r % 2:
            return cand
    raise AssertionError

def class_counts(X, p):
    counts = {}
    for x in X:
        counts[x % (2*p)] = counts.get(x % (2*p), 0) + 1
    return counts

def thresholds(A):
    B = []
    for i, pi in enumerate(primes):
        s = sum(N/(2*pi*pj) + 1 for j, pj in enumerate(primes) if j != i)
        B.append(A * (1 + s))
    return B

def neighbour_counts(pool):
    # deg_P(x) = #{y in P, y!=x : (x+y)/2 in F}; enumerate via f in F: y=2f-x in Pset
    Pset = set(pool); degs = []
    for x in pool:
        d = 0
        for f in F:
            y = 2*f - x
            if y != x and y in Pset:
                d += 1
        degs.append(d)
    return degs

def greedy_independent(pool, seed=7):
    rng = np.random.default_rng(seed)
    order = list(pool); rng.shuffle(order)
    chosen = []
    chosen_set = set()
    for x in order:
        ok = True
        for y in chosen:
            if (x + y) % 2 == 0 and ((x + y)//2) in Fset:
                ok = False; break
        if ok:
            chosen.append(x); chosen_set.add(x)
    # verify
    for i in range(len(chosen)):
        for j in range(i+1, len(chosen)):
            assert not ((chosen[i]+chosen[j]) % 2 == 0 and ((chosen[i]+chosen[j])//2) in Fset)
    return chosen

def analyse_X(label, X, A_list=(4, 6, 10, 20)):
    X = sorted(set(X)); m = len(X)
    rec = {"label": label, "m": m, "m_over_n": m/n}
    for A in A_list:
        B = thresholds(A)
        heavy = None
        for i, p in enumerate(primes):
            counts = class_counts(X, p)
            for r, c in counts.items():
                if r % p != 1 % p and c > B[i]:  # non-self and heavy
                    if heavy is None or c > heavy[3]:
                        heavy = (i, p, r, c)
        if heavy is not None:
            i, p, r, c = heavy
            pool = [x for x in X if x % (2*p) == r]
            case = "heavy"
        else:
            pool = [x for x in X if x not in Fset]
            case = "spread"
            i = p = r = c = None
        degs = neighbour_counts(pool)
        dbar = sum(degs)/len(pool) if pool else 0.0
        turan = len(pool)/(dbar+1) if pool else 0.0
        greedy = greedy_independent(pool)
        entry = {"A_cap": A, "B_thresholds": [round(b,2) for b in B],
                 "case": case, "heavy_index": i, "heavy_prime": p, "heavy_class_mod2p": r,
                 "heavy_count": c, "pool_size": len(pool), "dbar_pool_exact": dbar,
                 "maxdeg_pool_exact": max(degs) if degs else 0,
                 "turan_lb_alpha": turan, "greedy_alpha_lb": len(greedy),
                 "proof_pool_condition": bool(len(pool) > A*(sum(B)+1)) if case=="spread" else None}
        rec.setdefault("by_A", []).append(entry)
        print(f"{label} A={A} case={case} pool={len(pool)} dbar={dbar:.2f} turan={turan:.1f} greedy={len(greedy)} heavy={heavy}")
    return rec

results = {"N": N, "primes": primes, "n_F": n, "cases": []}

rng = np.random.default_rng(20261215)
# random spread source, |X| ~ 2n
X_rand = sorted(rng.choice(np.arange(1, N+1), size=2*n, replace=False).tolist())
results["cases"].append(analyse_X("X_random_2n", X_rand))
# interval source [1,2n]
results["cases"].append(analyse_X("X_interval_2n", list(range(1, 2*n+1))))
# concentrated mod p1: union of complementary-pair classes mod 2p1 until >=2n
p1 = primes[0]
X_conc = []
pairs_used = []
r = 0
while len(set(X_conc)) < 2*n and r < 2*p1:
    rs = complement_class(r, p1)
    if rs != r:
        cls = [x for x in range(1, N+1) if x % (2*p1) in (r, rs)]
        # take exactly the two classes (full)
        X_conc.extend([x for x in range(r if r>=1 else 2*p1, N+1, 2*p1)])
        rr = rs if rs>=1 else 2*p1
        X_conc.extend([x for x in range(rr, N+1, 2*p1)])
        pairs_used.append((r, rs))
    r += 1
results["cases"].append(analyse_X("X_concentrated_mod_p1_pairs", sorted(set(X_conc))))
results["cases"][-1]["pairs_used_first"] = pairs_used[:3]
# F plus shift by 1 (concentrated-ish mod every p_i in residues {1,2})
X_shift = sorted(set(F).union(x+1 for x in F if x+1 <= N))
results["cases"].append(analyse_X("X_F_union_Fplus1", X_shift))
# interval [1, 20000] (larger source)
results["cases"].append(analyse_X("X_interval_20000", list(range(1, 20001))))

# verify heavy-pool zero-edge-via-i property on the concentrated case explicitly
p = primes[0]
pool_test = [x for x in sorted(set(X_conc)) if x % (2*p) == pairs_used[0][0]]
bad = 0
for a_idx in range(len(pool_test)):
    for b_idx in range(a_idx+1, len(pool_test)):
        x, y = pool_test[a_idx], pool_test[b_idx]
        if (x+y) % 2 == 0 and ((x+y)//2) % p == 1 % p and ((x+y)//2) in Fset:
            bad += 1
results["heavy_zero_edge_via_p1_check"] = {"prime": p, "class": pairs_used[0][0],
    "pool_size": len(pool_test), "edges_via_p1_inside_pool": bad, "note": "midpoints in pool are = class mod p != 1, so 0 by residue; verified by enumeration"}
print(results["heavy_zero_edge_via_p1_check"])

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f:
    json.dump(results, f, indent=2)
print("wrote", OUT)
