"""Mixed family: k APs + interval block of length ~ n_AP (block fraction ~1/2).
Tests the asymptotic mixed example in MULTIMODULUS.md Section 6:
 D_uniform = O(1) expected (block self-energy dominates uniform),
 D_low large expected (minimiser downweights block), W ~ k^2 n.
n ~ 520, optimizer accordingly heavier; n_starts=2."""
import json, os, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capacity import optimize, exact_bounds

def union_ap(N, primes):
    F = set()
    for p in primes:
        r = 1 % p
        F.update(range(r if r >= 1 else p, N + 1, p))
    return sorted(F)

def disjoint_components(N, primes):
    comps = []; seen = set()
    for p in primes:
        r = 1 % p
        comp = [x for x in range(r if r >= 1 else p, N + 1, p) if x not in seen]
        seen.update(comp); comps.append(comp)
    return comps

def exact_uniform_stats(vals):
    vals = sorted(vals); n = len(vals); counts = {}
    for a in vals:
        for b in vals:
            counts[a+b] = counts.get(a+b, 0) + 1
    sumsq = sum(c*c for c in counts.values()); E = sumsq / n**4
    return {"n": n, "sumset_size": len(counts), "Rmax": max(counts.values()),
            "E_uniform_exact": E, "D_uniform_exact": (1.0/n)/E, "W_lo_from_uniform": 1.0/E}

def component_candidate_p(vals, comps):
    pos = {v: i for i, v in enumerate(vals)}; p = np.zeros(len(vals)); k = len(comps)
    for comp in comps:
        for v in comp:
            if v in pos: p[pos[v]] = 1.0/(k*len(comp))
    return p/p.sum()

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "mixed_big.json")

N = 40000; primes = [701, 709, 719, 727, 733]
ap_vals = union_ap(N, primes)
ap_comps = disjoint_components(N, primes)
L = len(ap_vals)  # block length ~ n_AP
block = list(range(1, L + 1))
block_comp = [x for x in block if x not in set(ap_vals)]
vals = sorted(set(ap_vals).union(block))
comps = ap_comps + [block_comp]
print("n_AP", len(ap_vals), "block_comp", len(block_comp), "n_total", len(vals), "comp sizes", [len(c) for c in comps], flush=True)

stats = exact_uniform_stats(vals)
print("uniform", stats, flush=True)
t0 = time.time()
prob, p_opt, E_opt, infos = optimize(vals, seed=2, n_starts=2, maxiter=400)
eb = exact_bounds(vals, p_opt, M=10000)
pos = {v: i for i, v in enumerate(vals)}
masses = [float(sum(p_opt[pos[v]] for v in comp)) for comp in comps]
P2 = float((p_opt**2).sum()); D_cand = P2 / E_opt
p_c = component_candidate_p(vals, comps)
eb_c = exact_bounds(vals, p_c, M=10000)
rec = {"label": "mixed_k5AP_plus_bigblock_L=nAP", "N": N, "primes": primes,
       "n_AP": len(ap_vals), "block_comp_size": len(block_comp), "n": len(vals),
       "component_sizes": [len(c) for c in comps],
       "uniform": stats, "time_s": round(time.time()-t0,2),
       "opt_E_float": E_opt, "opt_W_bracket": [eb["W_lower_rational"], eb["W_upper_dual"]],
       "opt_cmin": eb["c_min_float"], "opt_mass_per_component": masses,
       "D_cand_float": D_cand, "P2_cand": P2,
       "component_candidate_W_bracket": [eb_c["W_lower_rational"], eb_c["W_upper_dual"]]}
print(rec)
with open(OUT, "w") as f:
    json.dump(rec, f, indent=2)
print("wrote", OUT)
