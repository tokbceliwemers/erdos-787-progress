"""Psi-dual brackets (Phase2 CAPACITY.md S3.3): for candidate p, c=min_F psi_p,
psi_p = grad E(p)/(4E(p)) on F (since grad = 4*(p*p*ptilde)).
Rigorous form: E(q) >= c^4 E(p) for all q, so W(F) <= (1/E(p))/c^4.
Computed in float64 here -> labelled FLOAT bracket estimate (Phase2 used exact
rational rounding for certified brackets; we do not claim that level).
Also D(candidate) = sum p^2 / E(p).
"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from capacity_core import optimize_minE, grad_E, E_of_p, sumset_size, E_uniform
from scipy.signal import fftconvolve

SEED = 20261215
OUT = {"instances": []}


def psi_bracket(name, F, seed=0):
    F = np.asarray(sorted(F), dtype=np.int64)
    opt = optimize_minE(F, seed=seed, return_p=True)
    p = opt["p_best"]
    E = opt["E_best_found"]
    g = grad_E(F, p)
    psi = g / (4 * E)
    c = float(psi.min())
    ss = sumset_size(F.tolist())
    Wlo = 1.0 / E
    Wub_psi = Wlo / c ** 4 if c > 0 else float("inf")
    rec = {"instance": name, "n": int(len(F)), "E_best_found": E, "W_lower_best": Wlo,
           "c_min_psi_on_F_float": c, "W_upper_psi_float": Wub_psi,
           "W_upper_sumset_exact_count": ss,
           "W_upper_best_of_both": min(ss, Wub_psi),
           "bracket_ratio_best": min(ss, Wub_psi) / Wlo,
           "D_candidate_sump2_over_E": float(np.sum(p ** 2) / E),
           "psi_mean_on_F": float(psi.mean()), "how": opt["how"],
           "kkt_rel_spread": opt["kkt_grad_spread_rel_to_4E"]}
    OUT["instances"].append(rec)
    print(name, {k: (round(v, 4) if isinstance(v, float) else v) for k, v in rec.items() if k != "how"}, flush=True)
    return rec


def backbone_uniform_psi(name, F, subset_mask):
    F = np.asarray(sorted(F), dtype=np.int64)
    idx = np.where(subset_mask)[0]
    p = np.zeros(len(F)); p[idx] = 1.0 / len(idx)
    E = E_of_p(F, p)
    g = grad_E(F, p)
    psi = g / (4 * E)
    c = float(psi.min())
    ss = sumset_size(F.tolist())
    rec = {"instance": name, "n": int(len(F)), "subset_n": int(len(idx)),
           "E_subset_uniform": E, "W_lower_from_subset_uniform": 1.0 / E,
           "c_min_psi_on_F_float": c, "W_upper_psi_float": (1.0 / E) / c ** 4 if c > 0 else None,
           "W_upper_sumset_exact_count": ss,
           "D_subset_uniform_sump2_over_E": float(np.sum(p ** 2) / E)}
    OUT["instances"].append(rec)
    print(name, rec, flush=True)
    return rec


# --- HYB definitional layers, regenerated exactly as in run_experiments.py fam_hybrid
N, q, B = 20000, 0.08, 400
rng = np.random.default_rng(SEED)
R = rng.random(N + 1) < q
R[0] = False


def hyb_layer(i):
    ind = np.zeros(N + 1, dtype=bool)
    if i == 0:
        ind[1:] = True
        return sorted(np.where(ind)[0].tolist()), None
    ell = N // (2 * 3 ** i)
    for c in (N // 4, 3 * N // 4):
        lo = c - ell // 2
        ind[lo:lo + ell] = True
    Ii = np.zeros(N + 1, dtype=bool)
    Ii[1 + i * B:N - i * B + 1] = True
    backbone = sorted(np.where(R & Ii)[0].tolist())
    ind |= (R & Ii)
    return sorted(np.where(ind)[0].tolist()), backbone


for i in (1, 2):
    F, bb = hyb_layer(i)
    psi_bracket(f"HYB_F{i}_definitional", F, seed=SEED + i)
    Fset = set(F)
    # backbone-only points = backbone minus blocks: replicate mask via membership in bb set minus block intervals is
    # approximated by (value in bb and not in a block interval): rebuild block intervals
    ell = N // (2 * 3 ** i)
    blocks = set()
    for c in (N // 4, 3 * N // 4):
        lo = c - ell // 2
        blocks.update(range(lo, lo + ell))
    mask = np.array([(x in set(bb)) and (x not in blocks) for x in F])
    backbone_uniform_psi(f"HYB_F{i}_backboneonly_uniform_p", F, mask)

# --- INT F1 = central interval [2000,4000) subset of [6000] (as generated)
psi_bracket("INT_F1_interval2000", list(range(2000, 4000)), seed=SEED)

# --- fresh random-density instance (calibration, not a trajectory layer)
rng2 = np.random.default_rng(SEED + 99)
F_rand = sorted(rng2.choice(np.arange(6000), size=2000, replace=False).tolist())
psi_bracket("RAND_superset_fresh_n2000_in_6000", F_rand, seed=SEED)

outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "psi_brackets.json")
with open(outpath, "w") as f:
    json.dump(OUT, f, indent=1)
print("wrote", outpath)
