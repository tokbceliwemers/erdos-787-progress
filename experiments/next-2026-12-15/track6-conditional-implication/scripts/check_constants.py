"""Track 6 constant checks: retention ceiling, terminal threshold,
taper alpha (exact small), macro counterexamples, inversion numerics.
Paper-math companion to IMPLICATION.md. Deterministic, no randomness
except none. Python 3.11 stdlib only.
"""
import json, math, itertools
from fractions import Fraction
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "results" / "results.json"
res = {}

# --- 1. Ceiling arithmetic: t_R = ceil(4*log2(2A)); 2^(t+1) >= 32 A^4
ceil_rows = []
for A in [1, 2, 3, 10, 100, 1000, 10**6]:
    t = math.ceil(4 * math.log2(2 * A))
    lhs = 2.0 ** (t + 1)          # >= 32 A^4 ?
    rhs = 32 * A**4
    ceil_rows.append({"A": A, "t_R": t, "2^(t+1)/ (32 A^4)": lhs / rhs,
                      "ok": lhs >= rhs * (1 - 1e-12)})
res["ceiling"] = ceil_rows
assert all(r["ok"] for r in ceil_rows)

# --- 2. Terminal-empty exclusion: n_t >= N/4^t and n_t <= A  =>  N <= A*4^t_R
# log2 N <= log2 A + 2*t_R ; with A=C*lam^3, lam=ln(2N). Find max lam satisfying
# (necessary condition) for C in {1,10,1400}: lam <= ln2*(log2 A + 2 t_R) approx
# Use exact: lam = ln(2N) <= ln2 + ln(A) + t_R*ln4  (N<=A*4^t -> lnN<=...)
def max_lam(C):
    lam = 1.0
    for _ in range(200):
        A = C * lam**3
        t = math.ceil(4 * math.log2(2 * A)) if A >= 0.5 else 0
        bound = math.log(2) + math.log(max(A, 1e-9)) + t * math.log(4)
        if abs(bound - lam) < 1e-9:
            lam = bound; break
        lam = bound
    return lam
res["terminal_empty_max_lambda"] = {str(C): max_lam(C) for C in [1, 10, 1400]}

# --- 3. alpha=1 forces |Y| >= |Mid(X)| >= 2n-3 (distinct pair midpoints)
def distinct_midpoints(X):
    s = set()
    for x, y in itertools.combinations(X, 2):
        s.add(Fraction(x + y, 2))
    return s
mid_rows = []
for X in [[0,2,3,7], list(range(8)), [0,1,4,9,10,15]]:
    mid_rows.append({"n": len(X), "mid": len(distinct_midpoints(X)), "2n-3": 2*len(X)-3})
res["alpha1_midpoint_count"] = mid_rows
assert all(r["mid"] >= r["2n-3"] for r in mid_rows)

# --- 4. Subsequence-is-not-a-chain counterexample:
# F0={0,2,3,7}, F1={1,5} (midpoints of (0,2),(3,7)), F2={3} (midpoint of 1,5).
# 3 is NOT a distinct-pair midpoint of F0.
F0 = [0,2,3,7]; F1 = [1,5]
res["macro_counterexample"] = {
    "F0": F0, "Mid(F0)": sorted(str(x) for x in distinct_midpoints(F0)),
    "1_in_Mid(F0)": Fraction(1) in distinct_midpoints(F0),
    "5_in_Mid(F0)": Fraction(5) in distinct_midpoints(F0),
    "3_in_Mid(F1)": Fraction(3) in distinct_midpoints(F1),
    "3_in_Mid(F0)": Fraction(3) in distinct_midpoints(F0),
}
assert res["macro_counterexample"]["1_in_Mid(F0)"]
assert res["macro_counterexample"]["5_in_Mid(F0)"]
assert res["macro_counterexample"]["3_in_Mid(F1)"]
assert not res["macro_counterexample"]["3_in_Mid(F0)"]

# --- 5. Taper step exact alpha: X=[0,m] integers, Y=[1,m-1] integers.
# Graph edge x~y iff (x+y)/2 in Y (integer midpoint in range).
def alpha_exact(X, Y):
    Yset = set(Y); n = len(X); best = 0
    for mask in range(1 << n):
        idx = [i for i in range(n) if mask >> i & 1]
        if len(idx) <= best: continue
        ok = True
        for a, b in itertools.combinations(idx, 2):
            if Fraction(X[a]+X[b], 2) in Yset:
                ok = False; break
        if ok: best = len(idx)
    return best
taper = {}
for m in range(3, 13):
    taper[str(m)] = alpha_exact(list(range(m+1)), list(range(1, m)))
res["taper_alpha_exact_[0,m]->[1,m-1]"] = taper

# expansion step: Y = all distinct midpoints of [0,m] -> complete graph, alpha=1
exp_rows = {}
for m in range(2, 9):
    X = list(range(m+1)); Y = sorted(distinct_midpoints(X))
    exp_rows[str(m)] = {"|X|": len(X), "|Mid(X)|": len(Y), "alpha": alpha_exact(X, Y)}
res["expansion_alpha"] = exp_rows

# taper macro lower bound: [0,N]->[2m,N-2m]; left slab [0,2m) independent
def slab_size(N, m):
    X = list(range(N+1)); T = set(range(2*m, N-2*m+1))
    slab = [x for x in X if x < 2*m]
    indep = all(Fraction(a+b,2) not in T for a,b in itertools.combinations(slab,2))
    return len(slab), indep
res["taper_macro_slab"] = {f"N={N},m={N//8}": slab_size(N, N//8) for N in [64, 256, 1024]}

# --- 6. Inversion numerics.
# Baseline (FWD+greedy): log n <= (k^3+1)*log(1+k) + 3 log k + log2
# Solve minimal k (real) achieving bound >= L for given L=log n.
def min_k(L, bound_fn):
    # search in log-space: k = exp(u)
    lo, hi = 0.0, 1.0
    while bound_fn(math.exp(hi)) < L:
        hi *= 2
        if hi > 1e7: break
    for _ in range(100):
        mid = (lo+hi)/2
        if bound_fn(math.exp(mid)) < L: lo = mid
        else: hi = mid
    return math.exp(hi)

def baseline(k): return (k**3+1)*math.log1p(k) + 3*math.log(k) + math.log(2)
def anybudget(k):  # (t_R(k)+2)*log(1+k) + 3 log k + log2, t_R=ceil(4 log2(2k))
    t = math.ceil(4*math.log2(2*k)) if k >= 0.5 else 0
    return (t+2)*math.log1p(k) + 3*math.log(max(k,1.0)) + math.log(2)
inv = []
for L in [100, 1000, 10000, 100000, 10**6]:
    kb = min_k(L, baseline); ka = min_k(L, anybudget)
    inv.append({"log_n": L, "k_baseline": kb, "k_baseline/logn^(1/3)": kb/L**(1/3),
                "k_anybudget": ka, "log(k_any)/sqrt(logn)": math.log(ka)/math.sqrt(L),
                "k_any/logn": ka/L})
res["inversions"] = inv

# R_lambda case-2 bound: Lambda <= (t_R(C*Lambda^3)+2)*log(1+C*Lambda^3)
# max Lambda satisfying it (fixed point scan) for C=1
def case2_max(C=1.0):
    best = 0.0
    lam = 0.5
    while lam < 1e6:
        A = C*lam**3
        t = math.ceil(4*math.log2(2*A)) if A>0.5 else 0
        rhs = (t+2)*math.log1p(max(A,0)) if A>0 else 0
        if lam <= rhs: best = lam
        lam *= 1.02
    return best
res["Rlambda_case2_max_Lambda_C1"] = case2_max(1.0)

# density-route numerology: 13 -> 11
res["density_route"] = {"old_config_exp": 13, "new_config_exp_if_steps_O(logk)": 11,
                        "old_theta": 1/13, "new_theta": 1/11,
                        "note": "per-step loss assumed unchanged; bridge blocked (see IMPLICATION.md)"}

OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
print(json.dumps(res, indent=2))
print("WROTE", OUT)
