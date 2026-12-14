import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction
from capacity_core import *

# 1. Interval E_uniform exact formula: sum r^2 = (2 l^3 + l)/3 (ordered counts 1..l-1,l,l-1..1)
for ell in [1, 2, 3, 5, 10, 37]:
    F = list(range(ell))
    r, lo = sum_counts(F)
    brute = {}
    for x in F:
        for y in F:
            brute[x + y] = brute.get(x + y, 0) + 1
    assert len(r) == 2 * ell - 1
    for i, c in enumerate(r):
        assert int(c) == brute[2 * lo + i], (ell, i)
    E = E_uniform(F)
    E_exact = float(Fraction(2 * ell ** 3 + ell, 3) / ell ** 4)
    assert abs(E - E_exact) < 1e-12, (ell, E, E_exact)
print("interval E_uniform formula OK; W_lb_uniform(l) =", {ell: round(1.0 / E_uniform(list(range(ell))), 3) for ell in [10, 100]})

# 2. Random small set: convolution vs brute pairs
rng = np.random.default_rng(1)
F = sorted(rng.choice(range(60), size=17, replace=False).tolist())
r, lo = sum_counts(F)
brute = {}
for x in F:
    for y in F:
        brute[x + y] = brute.get(x + y, 0) + 1
assert sumset_size(F) == len(brute)
print("random small sumset OK", F[:5], "sumset", len(brute))

# 3. Gradient vs finite differences
F = list(range(0, 30, 2)) + [31, 47]
n = len(F)
p = rng.dirichlet(np.ones(n))
g = grad_E(F, p)
eps = 1e-6
for i in [0, 3, n - 1]:
    pp = p.copy(); pp[i] += eps; pp = pp / pp.sum()
    # directional: use unnormalized perturbation derivative formula via renormalized compare approx
    pm = p.copy(); pm[i] -= eps; pm = pm / pm.sum()
    fd = (E_of_p(F, pp) - E_of_p(F, pm)) / (2 * eps)
    # gradient of E under normalization constraint: sum_j p_j g_j = 4E ; directional deriv for +e_i then renorm:
    dir_i = g[i] - 4 * E_of_p(F, p)
    print(f"grad check i={i}: fd={fd:.6f} g_i-4E={dir_i:.6f}")
    assert abs(fd - dir_i) < 1e-4
print("gradient OK")

# 4. Optimizer on interval l=200: expect E close to 2/(3l), W_lb ~ 1.5 l, bracket ratio <= |F+F|*E ~ 1.33
F = list(range(200))
opt = optimize_minE(F, n_random=1, mult_iters=150, pg_iters=60)
print("interval200 opt:", {k: opt[k] for k in ["E_best_found", "W_lower_from_best", "how"]}, "2/(3l)=", 2 / 600)
assert opt["E_best_found"] <= E_uniform(F) * 1.0001

# 5. Pool vs brute
X = [0, 1, 4, 9, 10, 25]
pool = int_midpoint_pool(X)
brute_pool = {(a + b) // 2 for i, a in enumerate(X) for b in X[i + 1:] if (a + b) % 2 == 0}
assert pool == brute_pool, (pool, brute_pool)
print("pool OK")

# 6. alpha_lb certificate sanity on interval top (slab should be found)
X = list(range(500)); Y = list(range(175, 325))
sz, how = alpha_lb(X, Y, seed=3, n_trials=6)
print("top interval alpha_lb:", sz, how, "(slab bound 175)")
assert sz >= 175
print("ALL SELF-TESTS PASS")
