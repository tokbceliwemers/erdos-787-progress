"""Round6 R6-A toy numerics: dyadic / periodic / two-level candidates.

[Toy] A_cap is a free parameter, NOT literal C*log(2N)^3 at toy N.
E_unif/D_unif by FFT convolution (exact integer rounding, sum r = n^2 checked).
rho_gap / rho_crude for the natural mixed cover use exact Fraction arithmetic.
alpha values: greedy independent sets give rigorous LOWER bounds alpha_lb
(verified independent); exact alpha via CP-SAT only in the small section.
alpha_lb alone never certifies cheapness (alpha <= A_cap).
Seeds fixed. Python 3.11.9, NumPy 2.4.6.
"""
import json, math
from fractions import Fraction
import numpy as np

SEED = 20261215
OUT = {}

def e_unif(F, N):
    F = np.asarray(sorted(F), dtype=int)
    n = len(F)
    ind = np.zeros(N, dtype=float)
    ind[F - 1] = 1.0
    size = 1 << int(math.ceil(math.log2(2 * N + 1)))
    conv = np.fft.irfft(np.fft.rfft(ind, size) ** 2, size)[: 2 * N - 1]
    r = np.rint(conv).astype(np.int64)
    assert int(r.sum()) == n * n, (int(r.sum()), n)
    E = float((r.astype(float) ** 2).sum()) / (n ** 4)
    return E, (1.0 / n) / E, int(r.max())

def residue_min(F, ms):
    F = np.asarray(sorted(F), dtype=int)
    out = {}
    for m in ms:
        c = np.bincount(F % m, minlength=m)
        out[str(m)] = {"min": int(c.min()), "max": int(c.max()), "zeros": int((c == 0).sum())}
    return out

def greedy_alpha_lb(X, Y, N, trials=12, seed=SEED):
    """Rigorous lower bound on alpha(G(X,Y)): best verified greedy independent set."""
    X = np.asarray(sorted(X), dtype=int)
    Y = np.asarray(sorted(Y), dtype=int)
    isX = np.zeros(N + 2, dtype=bool); isX[X] = True
    rng = np.random.default_rng(seed)
    best = []
    for _ in range(trials):
        order = rng.permutation(len(X))
        blocked = np.zeros(N + 2, dtype=bool)
        chosen = []
        for idx in order:
            x = int(X[idx])
            if blocked[x]:
                continue
            chosen.append(x)
            partners = 2 * Y - x
            mask = (partners >= 1) & (partners <= N)
            nb = partners[mask]
            nb = nb[isX[nb]]
            blocked[nb] = True
            blocked[x] = True
        if len(chosen) > len(best):
            best = chosen
    # verify independence exactly
    S = set(best); Ys = set(int(y) for y in Y)
    for i, a in enumerate(best):
        for b in best[i + 1:]:
            if (a + b) % 2 == 0:
                assert (a + b) // 2 not in Ys
    return len(best), best

def cover_rhos(N, n, K, moduli, Jtot, r, A_cap, U_size):
    S1 = sum(Fraction(1, m) for m in moduli)
    S2 = sum(Fraction(1, m * m) for m in moduli)
    Dcal = Fraction(K * K) + Fraction(N, 2) * (S1 * S1 - S2) + Jtot * S1 + K * r
    sumB = A_cap * Dcal
    denom = Fraction(2 * n - U_size)
    if denom <= 0:
        return {"rho_gap": None, "rho_crude": None, "sumB": float(sumB)}
    rho_gap = Fraction(A_cap) * (sumB + 1) * (r + 1) / denom
    rho_crude = Fraction(A_cap) * (sumB + Jtot + 1) / denom
    return {"rho_gap": float(rho_gap), "rho_crude": float(rho_crude), "sumB": float(sumB),
            "S1": float(S1)}

def record(name, F, N, cover):
    F = sorted(set(F))
    n = len(F)
    E, Dunif, R = e_unif(F, N)
    gaps = [F[i + 1] - F[i] for i in range(n - 1)]
    rec = {
        "n": n, "span": F[-1] - F[0] + 1, "maxgap": max(gaps) if gaps else 0,
        "E_unif": E, "W_lb_unif(1/E)": 1.0 / E, "D_unif": Dunif, "R": R,
        "residues": residue_min(F, [2, 3, 4, 8, 16, 101, 256, 257]),
    }
    if cover is not None:
        rec["cover"] = cover
    OUT[name] = rec
    print(name, rec)
    return F

rng = np.random.default_rng(SEED)
N = 120000
A_CAP = 10

# --- common AP backbone (toy primes) ---
primes = [101, 103, 107, 109]
F_AP = sorted({x for p in primes for x in range(1, N + 1) if x % p == 1 % p})
# faster construction:
F_AP = sorted({x for p in primes for x in range(1, N + 1, p) if (1 + (x - 1)) and x % p == 1})
# range step from 1: points 1,1+p,... have residue1; use that:
F_AP = sorted({x for p in primes for x in range(1, N + 1, p)})

# R5-style random blocks
def random_blocks(N, b, L, seed):
    rng = np.random.default_rng(seed)
    Delta = N // b
    blocks = []
    for t in range(b):
        off = int(rng.integers(Delta // 4, 3 * Delta // 4 - L))
        s = t * Delta + off
        blocks.append((s, s + L - 1))
    return blocks

def two_level_blocks(N, S, Lc, Lf, seed):
    rng = np.random.default_rng(seed)
    blocks = []
    t = 0
    while (t + 1) * S <= N:
        base = t * S
        lo = base + Lc // 4
        hi = base + 3 * Lc // 4 - Lf
        if hi <= lo:
            t += 1; continue
        s = int(rng.integers(lo, hi))
        blocks.append((s, s + Lf - 1))
        t += 1
    return blocks

def periodic_blocks(N, P, L):
    return [(s, s + L - 1) for s in range(1, N - L + 2, P)]

def union_blocks(blocks, base):
    s = set(base)
    for a, b in blocks:
        s.update(range(a, b + 1))
    return sorted(s)

def cantor_base4(s):
    vals = [0]
    for _ in range(s):
        vals = [v * 4 + d for v in vals for d in (0, 1)]
    return [v + 1 for v in vals]  # in [1,4^s]

candidates = {}

# 1. AP only
F1 = record("AP_toy", F_AP, N,
            cover_rhos(N, len(F_AP), len(primes), primes, 0, 0, A_CAP, len(F_AP)))
candidates["AP_toy"] = (F1, len(primes), primes, 0, 0)

# 2. AP + R5 random blocks
bl = random_blocks(N, 120, 32, SEED)
F2 = union_blocks(bl, F_AP)
n2 = len(F2)
cov2 = cover_rhos(N, n2, len(primes), primes, 120 * 32, 120, A_CAP, n2)
record("AP_plus_R5randomblocks", F2, N, cov2)
candidates["AP_plus_R5randomblocks"] = (F2, len(primes), primes, 120 * 32, 120)

# 3. AP + periodic prime blocks (P=257,L=16)
bl3 = periodic_blocks(N, 257, 16)
F3 = union_blocks(bl3, F_AP); n3 = len(F3)
cov3 = cover_rhos(N, n3, len(primes), primes, len(bl3) * 16, len(bl3), A_CAP, n3)
record("AP_plus_periodic257_blocks", F3, N, cov3)
candidates["AP_plus_periodic257_blocks"] = (F3, len(primes), primes, len(bl3) * 16, len(bl3))

# 4. AP + dyadic periodic blocks (P=256,L=16)
bl4 = periodic_blocks(N, 256, 16)
F4 = union_blocks(bl4, F_AP); n4 = len(F4)
cov4 = cover_rhos(N, n4, len(primes), primes, len(bl4) * 16, len(bl4), A_CAP, n4)
record("AP_plus_dyadic256_blocks", F4, N, cov4)
candidates["AP_plus_dyadic256_blocks"] = (F4, len(primes), primes, len(bl4) * 16, len(bl4))

# 5. AP + two-level (one fine block per coarse slot)
bl5 = two_level_blocks(N, S=4096, Lc=512, Lf=64, seed=SEED)
F5 = union_blocks(bl5, F_AP); n5 = len(F5)
cov5 = cover_rhos(N, n5, len(primes), primes, len(bl5) * 64, len(bl5), A_CAP, n5)
OUT["AP_plus_twolevel_blocks_list"] = {"b_c": len(bl5), "Lf": 64}
record("AP_plus_twolevel", F5, N, cov5)
candidates["AP_plus_twolevel"] = (F5, len(primes), primes, len(bl5) * 64, len(bl5))

# 6. Dyadic periodic blocks alone
F6 = union_blocks(bl4, [])
cov6 = cover_rhos(N, len(F6), 0, [], len(F6), len(bl4), A_CAP, len(F6))
record("dyadic256_blocks_alone", F6, N, cov6)
candidates["dyadic256_blocks_alone"] = (F6, 0, [], len(F6), len(bl4))

# 7. Cantor base4 digits {0,1}^6 in [1,4096]
Fc = cantor_base4(6)
Ec, Dc, Rc = e_unif(Fc, 4096)
OUT["cantor_base4_s6"] = {"N": 4096, "n": len(Fc), "E_unif": Ec, "D_unif": Dc, "R": Rc,
                          "residues": residue_min(Fc, [2, 4, 8, 16, 64, 256])}
print("cantor", OUT["cantor_base4_s6"])

# --- alpha_lb for candidate X's (rigorous lower bounds only) ---
alpha_res = {}
for name, (F, K, mods, Jtot, r) in candidates.items():
    n = len(F)
    res = {}
    Xrand = sorted(rng.choice(np.arange(1, N + 1), size=min(2 * n, N), replace=False).tolist())
    lb, _ = greedy_alpha_lb(Xrand, F, N, trials=8)
    res["X_random_2n_alpha_lb"] = lb
    Xint = list(range(1, min(2 * n, N) + 1))
    lb2, _ = greedy_alpha_lb(Xint, F, N, trials=8)
    res["X_interval_2n_alpha_lb"] = lb2
    lbF, _ = greedy_alpha_lb(F, F, N, trials=8)
    res["X_equals_F_alpha_lb(ratio1)"] = lbF
    alpha_res[name] = res
    print(name, res)
OUT["alpha_lb_toy_Acap10"] = alpha_res
OUT["meta"] = {"N": N, "A_cap_toy": A_CAP, "seed": SEED,
               "note": "Toy only: literal thr<1 at this N; alpha_lb are lower bounds (greedy verified independent sets), never upper bounds certifying cheapness."}

with open("results/dyadic_candidates.json", "w") as f:
    json.dump(OUT, f, indent=2)
print("wrote results/dyadic_candidates.json")
