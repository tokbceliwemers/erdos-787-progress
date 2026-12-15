"""Exact-bracket W computations for interleaved k-AP unions vs far-apart controls.

Methods copied from overnight phase2-capacity/scripts/capacity.py (local copy):
 float SLSQP candidate  ->  exact rational rounding (M=10000) gives
   W_lo = 1/E(k/M)   (rigorous, feasible point)
   W_hi = W_lo / c^4, c = min_F psi_{k/M} exact (W3 dual sufficiency)
Also exact integer pair-sum counts for E_uniform/D_uniform (direct dict, n<=~250).
Component candidate: equal mass per disjoint component, uniform inside component,
   evaluated with the same exact_bounds machinery (rigorous bracket for that p,
   hence W_lo for W(F) and, if its psi-min is high, a tight upper bound).
Toy scaling only: A_cap is a free parameter, NOT C*lambda^3.
"""
import json, math, os, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capacity import Problem, optimize, exact_bounds

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "union_w.json")

def union_ap(N, primes, residue=1):
    F = set()
    for p in primes:
        # numbers in [1,N] congruent to `residue` mod p; residue=1 gives 1,1+p,...
        start = residue if residue >= 1 else residue + p
        # general: smallest >=1 with %p==residue%p
        r = residue % p
        x = r if r >= 1 else p
        F.update(range(x, N + 1, p))
    return sorted(F)

def disjoint_components(N, primes):
    comps = []
    seen = set()
    for p in primes:
        r = 1 % p
        comp = [x for x in range(r if r >= 1 else p, N + 1, p) if x not in seen]
        seen.update(comp)
        comps.append(comp)
    return comps

def exact_uniform_stats(vals):
    vals = sorted(vals); n = len(vals)
    counts = {}
    for a in vals:
        for b in vals:
            s = a + b
            counts[s] = counts.get(s, 0) + 1
    sumsq = sum(c * c for c in counts.values())
    E = sumsq / n**4
    return {"n": n, "sumset_size": len(counts), "Rmax": max(counts.values()),
            "E_uniform_exact": E, "D_uniform_exact": (1.0 / n) / E,
            "W_lo_from_uniform": 1.0 / E}

def component_candidate_p(vals, comps):
    # mass 1/k per component, uniform inside (disjointified components partition vals)
    pos = {v: i for i, v in enumerate(vals)}
    p = np.zeros(len(vals))
    k = len(comps)
    for comp in comps:
        for v in comp:
            if v in pos:
                p[pos[v]] = 1.0 / (k * len(comp))
    p = p / p.sum()
    return p

def analyse(label, vals, comps=None, seed=1):
    t0 = time.time()
    vals = sorted(set(int(v) for v in vals))
    n = len(vals)
    stats = exact_uniform_stats(vals)
    prob, p_opt, E_opt, infos = optimize(vals, seed=seed, n_starts=3, maxiter=500)
    eb_opt = exact_bounds(vals, p_opt, M=10000)
    rec = {"label": label, "n": n, "vals_min": vals[0], "vals_max": vals[-1],
           "uniform": stats, "time_s": round(time.time() - t0, 2),
           "opt_E_float": E_opt, "opt_W_bracket": [eb_opt["W_lower_rational"], eb_opt["W_upper_dual"]],
           "opt_cmin": eb_opt["c_min_float"], "opt_support_rational": eb_opt["support_rational"]}
    if comps is not None:
        p_c = component_candidate_p(vals, comps)
        eb_c = exact_bounds(vals, p_c, M=10000)
        # mass per component of float optimum
        pos = {v: i for i, v in enumerate(vals)}
        masses = [float(sum(p_opt[pos[v]] for v in comp if v in pos)) for comp in comps]
        rec["component_sizes"] = [len(c) for c in comps]
        rec["component_candidate_W_bracket"] = [eb_c["W_lower_rational"], eb_c["W_upper_dual"]]
        rec["component_candidate_cmin"] = eb_c["c_min_float"]
        rec["opt_mass_per_component"] = masses
        rec["k"] = len(comps)
        rec["W_over_k2n_mid"] = ((eb_opt["W_lower_rational"] + (eb_opt["W_upper_dual"] or eb_opt["W_lower_rational"])) / 2) / (len(comps)**2 * n)
    print(label, "n=", n, "Wbracket=", rec["opt_W_bracket"], "Dunif=", round(stats["D_uniform_exact"], 3),
          ("W/k2n="+str(round(rec.get("W_over_k2n_mid", float('nan')), 3)) if comps else ""), "t=", rec["time_s"])
    return rec

results = []

# --- single AP / interval control (dilation invariance check) ---
results.append(analyse("single_interval_110", list(range(1, 111))))
results.append(analyse("single_AP_step500_len110", [1 + 500 * i for i in range(110)]))

# --- interleaved k-AP unions, fixed total-ish density ---
cases = [
    ("interleaved_k3_N20000", 20000, [499, 503, 509]),
    ("interleaved_k4_N30000", 30000, [601, 607, 613, 617]),
    ("interleaved_k5_N40000", 40000, [701, 709, 719, 727, 733]),
    ("interleaved_k6_N60000", 60000, [997, 1009, 1013, 1019, 1021, 1031]),
]
for label, N, primes in cases:
    vals = union_ap(N, primes)
    comps = disjoint_components(N, primes)
    rec = analyse(label, vals, comps=comps)
    rec["N"] = N; rec["primes"] = primes
    results.append(rec)

# --- far-apart interval controls: k intervals, separated by large gaps ---
far_vals = []
far_comps = []
base = 0
for j, L in enumerate([40, 40, 40]):
    comp = list(range(base + 1, base + L + 1))
    far_comps.append(comp); far_vals.extend(comp)
    base += 100000
rec = analyse("far_intervals_3x40", far_vals, comps=far_comps)
rec["note"] = "far-apart control: cross sumsets are intervals of length ~80, NOT spread over 2N; prompt far-apart formula (sum W_j^{1/3})^3 is only an upper bound here"
results.append(rec)

far5_vals, far5_comps, base = [], [], 0
for L in [30]*5:
    comp = list(range(base + 1, base + L + 1))
    far5_comps.append(comp); far5_vals.extend(comp); base += 100000
rec = analyse("far_intervals_5x30", far5_vals, comps=far5_comps)
results.append(rec)

# --- mixed: k APs + one interval block ---
N = 40000; primes = [701, 709, 719, 727, 733]
vals_set = set(union_ap(N, primes))
L = 55  # interval block [1,L] (size comparable to one AP component ~57)
block = list(range(1, L + 1))
ap_comps = disjoint_components(N, primes)
block_comp = [x for x in block if x not in vals_set]
comps_mix = ap_comps + [block_comp]
vals_mix = sorted(vals_set.union(block))
rec = analyse("mixed_k5AP_plus_block55", vals_mix, comps=comps_mix)
rec["N"] = N; rec["primes"] = primes; rec["block_len"] = L
results.append(rec)

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f:
    json.dump(results, f, indent=2)
print("wrote", OUT)
