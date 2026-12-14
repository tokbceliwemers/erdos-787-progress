import numpy as np, sys, json, os, glob, math, time
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path: sys.path.insert(0, _HERE)
import experiments as E
RES = os.environ.get('CONSTRUCTION_RESULTS', os.path.join(_HERE, 'results'))
report = {}

# 1) verify saved failure instances (independent sets + Y subset of pool)
checked = 0; bad = []
for path in sorted(glob.glob(os.path.join(RES, "*.json"))):
    if os.path.basename(path) in ("exact_alpha.json",):
        continue
    try:
        d = json.load(open(path))
    except Exception:
        continue
    fails = d.get("failure_instances", {}) if isinstance(d, dict) else {}
    for lab, inst in fails.items():
        X = np.array(inst["X_scaled"], dtype=np.int64)
        Y = np.array(inst["Y_scaled"], dtype=np.int64)
        U = inst["U_positions"]
        ok_ind = E.verify_independent(X, Y, U) if U else True
        # Y subset of distinct pair sums (pool, unrestricted parity)
        ps, pr = E.pair_sums(X)
        poolset = set(int(v) for v in ps)
        ok_pool = all(int(y) in poolset for y in Y)
        checked += 1
        if not (ok_ind and ok_pool):
            bad.append({"file": os.path.basename(path), "label": lab, "ok_ind": bool(ok_ind), "ok_pool": bool(ok_pool)})
        print(f"{os.path.basename(path)} {lab}: |U|={len(U)} independent={ok_ind} Y_in_pool={ok_pool}", flush=True)
report["failure_instances_checked"] = checked
report["failure_instances_bad"] = bad

# 2) top-frac verification by pair enumeration for two key sources
def topfrac_check(name, X, m):
    ps_pair, pr_pair = E._pair_sums_pairs(X)
    ps_fft, pr_fft = E.pair_sums(X)  # FFT if range moderate else pairs
    same = np.array_equal(ps_pair, ps_fft) and np.array_equal(pr_pair, pr_fft)
    # int pool at step0: sums even
    mask = (ps_pair % 2) == 0
    pr_int = pr_pair[mask]
    total_pairs = len(X) * (len(X) - 1) // 2
    top_sum = int(np.sort(pr_int)[::-1][:m].sum())
    davg_max = 2 * top_sum / len(X)
    alpha_lb_turan_anyY = len(X) / (davg_max + 1)
    rec = {"n": int(len(X)), "m": int(m), "pool_int_size": int(len(pr_int)),
           "fft_matches_pairs": bool(same), "top_sum": top_sum,
           "total_pairs": int(total_pairs), "top_frac": float(top_sum/total_pairs),
           "davg_max_anyY": float(davg_max),
           "alpha_lower_bound_anyY_Turan": float(alpha_lb_turan_anyY)}
    print(name, rec, flush=True)
    return rec

rng = np.random.default_rng(12)
X = E.make_F0('random_density', 200000, rng, p=0.01)
report["randdens_p001_topfrac"] = topfrac_check("randdens_p001", X, int(round(len(X)/3)))
rng2 = np.random.default_rng(12)
X2 = E.make_F0('cantor', 0, rng2, k=11)
report["cantor_k11_topfrac"] = topfrac_check("cantor_k11", X2, int(round(len(X2)/3)))

with open(os.path.join(RES, "verification.json"), "w") as f:
    json.dump(report, f, indent=1)
print("WROTE verification.json checked=", checked, "bad=", bad)
