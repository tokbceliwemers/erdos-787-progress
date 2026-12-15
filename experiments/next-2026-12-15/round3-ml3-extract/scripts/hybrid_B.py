"""Hybrid toy (ML3 S5 form): two interval blocks + Bernoulli(q) backbone over [1,N].
Exact B_s scan (A_cap toy) + exact-FFT uniform energy. Scaling toy only:
literal thr=N/(8A^2) with A=C log(2N)^3 is <1 at this N (ML3 S6.2 caveat),
so thr comparisons use A_cap as a free toy parameter and are labelled as such.
"""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import B_s, energy_stats

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "hybrid.json")
N = 20000; q = 0.03; seed = 20261215; A_cap = 10.0
rng = np.random.default_rng(seed)
backbone = [x for x in range(1, N+1) if rng.random() < q]
blocks = list(range(100, 1100)) + list(range(15000, 16000))
F = sorted(set(backbone) | set(blocks))
n = len(F)
budget = n/(4*A_cap)
best = (None, None)
for s in range(2, int(budget)+1):
    b, _ = B_s(F, N, s, A_cap)
    if best[0] is None or b < best[0]: best = (b, s)
stats = energy_stats(F)
rec = {"N": N, "q": q, "seed": seed, "A_cap(toy)": A_cap, "n": n,
       "n_backbone_only": len(backbone), "budget": budget,
       "min_Bs_exact": best[0], "argmin_s": best[1], "min_Bs/(2n)": best[0]/(2*n),
       "energy_stats_exactFFT": stats,
       "thr_toy": N/(8*A_cap**2),
       "Wlb_uniform/thr_toy": stats["W_lower_from_uniform(=1/E_unif)"]/(N/(8*A_cap**2)),
       "note": "backbone spread => B_s inconclusive AND W_lb>>thr_toy (SparseCl fires); premises of EXT fail as in ML3 S5"}
print(rec)
os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f: json.dump(rec, f, indent=2)
print("wrote", OUT)
