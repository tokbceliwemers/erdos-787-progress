"""Two-AP family: exact B_s at s=s1*s2 vs ML3's claimed 2n+2sA.
Labels: B_s values are EXACT integer counts (common.B_s). E/D are exact-FFT uniform values.
Toy parameters are a scaling analogue (fixed small s1,s2,A_cap), NOT literal
A=C*log(2N)^3 at feasible N; the asymptotic comparison is in ML3-EXTRACT.md.
"""
import json, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import B_s, energy_stats

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "two_ap.json")

def ap_union(N, s1, a1, s2, a2):
    xs = [x for x in range(1, N + 1) if x % s1 == a1 % s1 or x % s2 == a2 % s2]
    return xs

cases = []
# (N,s1,a1,s2,a2,A_cap)
params = [
    (10080, 8, 1, 9, 2, 3),
    (156000, 12, 1, 13, 5, 4),
    (420000, 20, 3, 21, 7, 5),
    (240000, 101, 1, 103, 1, 12),   # crossover case: s*A >> n, formula still checkable
]
for (N, s1, a1, s2, a2, A) in params:
    F = ap_union(N, s1, a1, s2, a2)
    n = len(F)
    s = s1 * s2
    Bs, counts = B_s(F, N, s, A)
    Bs1, _ = B_s(F, N, s1, A)
    Bs2, _ = B_s(F, N, s2, A)
    occ = int((counts > 0).sum())
    # idealised formula: B = (s1+s2-1)*(N/s+2) + 2*(s-s1-s2+1)*A   (cap binds on occupied)
    ideal = (s1 + s2 - 1) * (N / s + 2) + 2 * (s - s1 - s2 + 1) * A
    ml3_claim = 2 * n + 2 * s * A
    budget = n / (4 * A)
    stats = energy_stats(F) if N <= 420000 else {}
    cases.append({
        "N": N, "s1": s1, "a1": a1, "s2": s2, "a2": a2, "A_cap(toy)": A,
        "n": n, "s=s1*s2": s, "occupied_residues_mod_s": occ,
        "s1+s2-1": s1 + s2 - 1,
        "B_s_exact": Bs,
        "B_s1_exact": Bs1, "B_s2_exact": Bs2,
        "ideal_formula_(s1+s2-1)(N/s+2)+2(s-s1-s2+1)A": float(ideal),
        "approx_n+2sA": n + 2 * s * A,
        "ML3_claim_2n+2sA": ml3_claim,
        "ratio_Bs/(2n)": Bs / (2 * n),
        "ratio_Bs/(n+2sA_approx)": Bs / (n + 2 * s * A),
        "budget_n/(4A)": budget, "s<=budget": bool(s <= budget),
        "2sA<n": bool(2 * s * A < n),
        "energy_uniform_stats": stats,
    })
    print(cases[-1])

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f:
    json.dump({"cases": cases,
               "note": "B_s exact integer counts. A_cap is a toy alpha-bound parameter, not literal C*log(2N)^3. "
                       "Case 4 is the crossover regime sA>>n (formula B~n+2sA still tested, <2n fails there as expected)."},
              f, indent=2)
print("wrote", OUT)
