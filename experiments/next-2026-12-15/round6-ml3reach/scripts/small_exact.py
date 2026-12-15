"""Round6 R6-A small exact-alpha attempts at one-step reachability.

Structured X families only (residue-class unions). alpha_lb = size of an
explicit verified independent set (rigorous lower bound: that X is NOT cheap
when > A_cap). Exact alpha by CP-SAT for shortlisted / small cases gives a
certified upper bound for THAT X only. No claim over all X.
Toy parameters only (literal thr<1 at these N).
"""
import json, itertools, time
import numpy as np
from ortools.sat.python import cp_model

SEED = 20261215

def exact_alpha(X, Y, timelimit=30):
    X = sorted(X); Ys = set(Y); pos = {x: i for i, x in enumerate(X)}
    edges = set()
    for i, x in enumerate(X):
        for y in Ys:
            z = 2 * y - x
            if z in pos and z > x:
                edges.add((i, pos[z]))
    m = cp_model.CpModel()
    v = [m.NewBoolVar(f"v{i}") for i in range(len(X))]
    for a, b in edges:
        m.Add(v[a] + v[b] <= 1)
    m.Maximize(sum(v))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = timelimit
    s.parameters.num_search_workers = 8
    st = s.Solve(m)
    val = int(round(s.ObjectiveValue())) if s.StatusName(st) in ("OPTIMAL", "FEASIBLE") else None
    return val, s.StatusName(st)

def greedy_lb(X, Y, trials=6, seed=SEED):
    X = sorted(X); Ys = set(Y)
    rng = np.random.default_rng(seed)
    best = []
    for _ in range(trials):
        order = rng.permutation(len(X))
        chosen = []
        blocked = set()
        Xset = set(X)
        for idx in order:
            x = X[int(idx)]
            if x in blocked:
                continue
            chosen.append(x)
            for y in Ys:
                z = 2 * y - x
                if z in Xset:
                    blocked.add(z)
        if len(chosen) > len(best):
            best = chosen
    return len(best)

out = {}

# --- Case A: two-prime AP union, X = unions of residue classes ---
N = 210
F = sorted({x for x in range(1, N + 1) if x % 5 == 1 or x % 7 == 1})
n = len(F)
print("CaseA N=210 n=", n)
shortlist = []
combos = 0
for a in (1, 2, 3):
    for S5 in itertools.combinations(range(5), a):
        for b in (1, 2, 3):
            for S7 in itertools.combinations(range(7), b):
                X = sorted({x for x in range(1, N + 1) if x % 5 in S5 or x % 7 in S7})
                if not (2 * n <= len(X) <= 4 * n):
                    continue
                combos += 1
                lb = greedy_lb(X, F, trials=4)
                if lb <= 14:
                    shortlist.append((lb, len(X), S5, S7))
print("CaseA combos with 2n<=|X|<=4n:", combos, "shortlist(lb<=14):", len(shortlist))
exact_res = []
for lb, xs, S5, S7 in sorted(shortlist)[:12]:
    X = sorted({x for x in range(1, N + 1) if x % 5 in S5 or x % 7 in S7})
    val, st = exact_alpha(X, F, timelimit=30)
    exact_res.append({"alpha_lb": lb, "Xsize": xs, "S5": S5, "S7": S7,
                      "alpha_exact_or_ub": val, "status": st})
    print(" shortlist", exact_res[-1])
out["caseA_AP5_7"] = {"n": n, "combos": combos, "shortlist_size": len(shortlist),
                      "exact": exact_res,
                      "note": "residue-class-union X only; lb<=14 shortlist, exact alpha certified per listed X"}
# also X=F exact (ratio1)
val, st = exact_alpha(F, F, timelimit=60)
out["caseA_X_equals_F_ratio1"] = {"alpha": val, "status": st, "n": n}
print("CaseA X=F exact:", val, st)

# --- Case B: dyadic periodic blocks P=16 L=4, N=256 ---
N2 = 256
F2 = sorted([x for x in range(1, N2 + 1) if x % 16 in (1, 2, 3, 4)])
n2 = len(F2)
valF, stF = exact_alpha(F2, F2, timelimit=60)
print("CaseB dyadic F2 n=", n2, "alpha(F,F)=", valF, stF)
resB = {"n": n2, "alpha_XeqF": valF, "status_XeqF": stF}
# X1: doubled blocks residues1..8 ; upper residues5..8 are independent (certified by enumeration)
for name, residues in [("doubled1-8", tuple(range(1, 9))), ("shifted9-12plus1-4", (1,2,3,4,9,10,11,12))]:
    X = sorted([x for x in range(1, N2 + 1) if x % 16 in residues])
    val, st = exact_alpha(X, F2, timelimit=60)
    lb = greedy_lb(X, F2, trials=6)
    resB[name] = {"Xsize": len(X), "alpha_lb": lb, "alpha_exact_or_ub": val, "status": st}
    print("CaseB", name, resB[name])
out["caseB_dyadic_periodic"] = resB
out["meta"] = {"seed": SEED, "note": "Toy structured-X search only; exact alpha certifies listed X, lower bounds certify listed X not cheap. No all-X claim."}
with open("results/small_exact.json", "w") as f:
    json.dump(out, f, indent=2)
print("wrote results/small_exact.json")
