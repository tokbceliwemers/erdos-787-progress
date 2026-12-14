"""Toy sanity simulation for Phase-1 Lemma M verification. HEURISTIC ONLY.

Two parts:
1. Literal-formula asymptotic table at large lambda (sets not constructed:
   N = exp(lambda)/2 is astronomically large; all quantities are computed
   from the closed formulas in log/scaled form).
2. A small toy set simulation with hand-chosen parameters (NOT the literal
   regime: at any feasible N the literal h = floor(log lambda/(4 log 3)) is
   0 or 1). The toy only checks the counting mechanisms: layer sizes/ratios,
   midpoint coverage via FFT convolution, and the block pigeonhole bound.
   Toy q*3^i is NOT small, so the backbone-size dichotomy of item E is not
   (and cannot be) illustrated at toy scale.
"""
import json, math
import numpy as np

out = {}

# ---- Part 1: literal formulas at large lambda (scaled quantities) ----
rows = []
for lam in [81.0, 200.0, 1000.0, 10000.0, 1e8, 1e16]:
    q = lam ** -0.5
    h = math.floor(math.log(lam) / (4 * math.log(3)))
    Bq2_over_lam = 10.0  # B=ceil(10 lam^2), B q^2 >= 10 lam exactly by construction
    rows.append({
        "lambda": lam,
        "q": q,
        "h_literal": h,
        "3^h": 3.0 ** h,
        "lambda^(1/4)": lam ** 0.25,
        "q*3^h (backbone/block ratio scale)": q * 3.0 ** h,
        "B*q^2/lambda >= ": Bq2_over_lam,
        "t=ceil(12 lam/q)": math.ceil(12 * lam / q),
        "alpha_bound/lambda^3 (8t^2+2B)/lam^3": (8 * math.ceil(12 * lam / q) ** 2 + 2 * math.ceil(10 * lam ** 2)) / lam ** 3,
        "theta^i example theta=1/2,i=h": 0.5 ** h,
    })
out["literal_formula_table"] = rows

# ---- Part 2: toy set simulation ----
rng = np.random.default_rng(20261215)
N = 120000
q = 0.08
B = 2500
steps = [1, 2]
R = rng.random(N + 1) < q
R[0] = False

def block_interval(i, center):
    ell = N // (2 * 3 ** i)  # floor(N/(2*3^i))
    lo = center - ell // 2
    hi = lo + ell - 1
    return lo, hi, ell

def layer(i):
    ind = np.zeros(N + 1, dtype=bool)
    if i == 0:
        ind[1:] = True
        return ind, []
    ivs = []
    for c in (N // 4, 3 * N // 4):
        lo, hi, ell = block_interval(i, c)
        ind[lo:hi + 1] = True
        ivs.append((lo, hi, ell))
    Ii = np.zeros(N + 1, dtype=bool)
    Ii[1 + i * B:N - i * B + 1] = True
    ind |= (R & Ii)
    return ind, ivs

def rep_array(ind):
    """unordered distinct-pair representations of integer midpoint z, per z."""
    a = ind.astype(float)
    nfft = 1 << int(math.ceil(math.log2(2 * N + 1)))
    conv = np.fft.irfft(np.fft.rfft(a, nfft) ** 2, nfft)[:2 * N + 1]
    conv = np.rint(conv).astype(int)
    # sum s=2z ordered pairs (x,y) in F^2; subtract diagonal x=y=z if present
    sums = conv[0::2][:N + 1]  # index z -> sum 2z (conv index 2z)
    distinct_ordered = sums - ind.astype(int)
    return distinct_ordered // 2

layers = {}
toy = []
prev_n = None
for i in [0, 1, 2]:
    ind, ivs = layer(i)
    layers[i] = ind
    n = int(ind.sum())
    toy.append({"i": i, "n_i": n,
                "ratio_to_prev": (n / prev_n if prev_n else None),
                "blocks": ivs})
    prev_n = n

for i in [0, 1]:
    reps = rep_array(layers[i])
    tgt = layers[i + 1]
    covered = int(((reps > 0) & tgt).sum())
    toy.append({"step": i, "target_in_F_next": int(tgt.sum()),
                "covered_by_distinct_pair_in_F_i": covered,
                "uncovered": int(tgt.sum() - covered),
                "min_rep_on_target": int(reps[tgt].min()) if tgt.any() else None})

# block pigeonhole check at i=1 -> S = F_2, one block of F_2
ind2, ivs2 = layer(2)
reps2 = rep_array(ind2)
lo, hi, ell = ivs2[0]
m = int(ind2[lo:hi + 1].sum())
pairs = m * (m - 1) // 2
labels = 2 * ell - 1
toy.append({"pigeonhole_block_check_F2": {
    "block_length_ell": ell, "m_in_block": m, "pairs": pairs,
    "labels_at_most": labels, "pairs/labels_lower_bound_maxrep": pairs / labels,
    "actual_maxrep_overall_F2": int(reps2.max()),
    "actual_maxrep_div_n2": float(reps2.max() / ind2.sum())}})

out["toy_parameters"] = {"N": N, "q_toy": q, "B_toy": B, "seed": 20261215,
                         "note": "toy only; literal h at this N would be 0"}
out["toy"] = toy
print(json.dumps(out, indent=1))
with open("sim_toy_output.json", "w") as f:
    json.dump(out, f, indent=1)
