"""k prime-step AP union: exact B_s scan + exact-FFT uniform energy.
Toy scaling analogue, NOT literal A=C log(2N)^3 (infeasible at these N).
Two parameter sets:
 (A) fixed density delta=0.01, k=2..6, N=2,000,000: tests D_uniform ~ k^2 scaling
     (self-energy domination when k^2*delta<1) and B_s/(2n) with A_cap=delta^(-1/6).
 (B) moderate crossover case k=4, primes ~31..43, N=30000, A_cap=6:
     B_s scan only (W/D premises are in crossover regime there; labelled).
B_s values are EXACT. E_uniform/D_uniform are exact-FFT (rounding checked).
D_low >= D_uniform is proved in ML3-EXTRACT.md (P2>=1/n, Emin<=E_unif).
W upper bound via component partition (proved in MD) is evaluated as a formula.
"""
import json, math, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import B_s, energy_stats

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "kap.json")

def primes_near(target, k):
    out = []
    x = target
    def is_p(n):
        if n < 2: return False
        i = 2
        while i * i <= n:
            if n % i == 0: return False
            i += 1 if i == 2 else 2
        return True
    while len(out) < k:
        if is_p(x): out.append(x)
        x += 1
    return out

def union_ap(N, primes):
    F = np.zeros(N + 1, dtype=bool)
    for p in primes:
        F[p::p] = True  # residue 0 mod p (x%p==0), plus endpoints fine; use ==1? use start=p gives p,2p...
    # F[p::p] sets p,2p,... (residue 0). Good deterministic choice.
    xs = np.nonzero(F)[0]
    xs = xs[xs >= 1]
    return xs.tolist()

results = {"A_fixed_density": [], "B_crossover": []}

# ---- (A) fixed density ----
N = 2_000_000
delta = 0.01
A_cap = delta ** (-1/6)  # ~2.154, toy only
for k in [2, 3, 4, 5, 6]:
    Ptarget = int(round(k / delta))
    primes = primes_near(Ptarget, k)
    F = union_ap(N, primes)
    n = len(F)
    budget = n / (4 * A_cap)
    prod = 1
    for p in primes: prod *= p
    # B_s scan s=2..floor(budget) capped at 3000 for runtime in print; budget~2325
    smax = int(budget)
    vals = []
    best = (None, None)
    for s in range(2, smax + 1):
        b, _ = B_s(F, N, s, A_cap)
        vals.append(b)
        if best[0] is None or b < best[0]: best = (b, s)
    stats = energy_stats(F)
    thr_toy = N / (8 * A_cap**2)
    # component-partition W upper bound (MD proof): W <= (2*max_i|AP_i|+1)*k^3 approx via minE>=...
    ni_max = max(N // p + 1 for p in primes)
    W_upper_comp = float((2 * ni_max + 1) * k**3)
    rec = {
        "k": k, "primes": primes, "N": N, "n": n, "delta_empirical": n / N,
        "A_cap(toy)=delta^-1/6": A_cap, "budget_n/(4A)": budget,
        "product_primes": prod, "product<=budget": bool(prod <= budget),
        "k^2*delta": k*k*delta,
        "min_Bs_exact_over_2..budget": best[0], "argmin_s": best[1],
        "min_Bs/(2n)": best[0] / (2 * n),
        "B_at_p1/(2n)": B_s(F, N, primes[0], A_cap)[0] / (2 * n),
        "energy_stats_exactFFT": stats,
        "D_uniform/k^2": stats["D_uniform"] / (k*k),
        "thr_toy_N/(8A_cap^2)": thr_toy,
        "W_lower_from_uniform/thr_toy": stats["W_lower_from_uniform(=1/E_unif)"] / thr_toy,
        "W_upper_component_partition_formula": W_upper_comp,
        "W_upper/thr_toy": W_upper_comp / thr_toy,
        "note": "toy crossover for W/thr at A_cap~2.15 (asymptotic proof needs A large, k^2*delta*A^2<<1); "
                "B_s>=2n and D_uniform~k^2 scaling are the tested phenomena",
    }
    results["A_fixed_density"].append(rec)
    print({kk: rec[kk] for kk in ["k","primes","n","min_Bs/(2n)","argmin_s","product<=budget"]},
          "D_unif=", stats["D_uniform"], "D/k2=", stats["D_uniform"]/(k*k))

# ---- (B) crossover B scan ----
N2 = 30000; primes2 = [31, 37, 41, 43]; A2 = 6.0
F2 = union_ap(N2, primes2); n2 = len(F2); budget2 = n2 / (4 * A2)
best = (None, None)
for s in range(2, int(budget2) + 1):
    b, _ = B_s(F2, N2, s, A2)
    if best[0] is None or b < best[0]: best = (b, s)
stats2 = energy_stats(F2)
results["B_crossover"].append({
    "k": 4, "primes": primes2, "N": N2, "n": n2, "A_cap(toy)": A2,
    "budget": budget2, "product": int(np.prod(primes2)),
    "min_Bs_exact": best[0], "argmin_s": best[1], "min_Bs/(2n)": best[0]/(2*n2),
    "B_p1/(2n)": B_s(F2, N2, primes2[0], A2)[0]/(2*n2),
    "energy_stats_exactFFT": stats2,
    "note": "crossover: delta~0.13, k^2*delta~2.1, W premise NOT expected to hold; B_s scan only",
})
print("B:", results["B_crossover"][0]["min_Bs/(2n)"], stats2["D_uniform"])

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f:
    json.dump(results, f, indent=2)
print("wrote", OUT)
