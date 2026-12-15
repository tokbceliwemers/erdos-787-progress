"""Round6 R6-A: numerical check of pullback recurrence (RP) on a small chain.

Chain F0=[1,N] -> F1 -> F2 by random thinning into midpoint pools.
Exact alpha for each step by CP-SAT (small sizes; OPTIMAL recorded, timeouts
labelled). The recurrence checked is Cap-PR per class:
  |F_i cap C_{rho,eps}^m| <= alpha_i * ((F_{i+1})_rho + 1)   for every m,rho,eps
which uses the EXACT alpha_i (an alpha_lb would not suffice).
Iterated form: y0(rho)+1 <= prod_i (2 alpha_i + 1) * (y_t(rho)+1).
Seeds fixed. N=240 toy (literal thr<1; scaling/mechanism check only).
"""
import json
import numpy as np
from ortools.sat.python import cp_model

SEED = 20261215

def exact_alpha(X, Y, timelimit=60):
    X = sorted(X); Ys = set(Y); pos = {x: i for i, x in enumerate(X)}
    edges = []
    for i, x in enumerate(X):
        for y in Ys:
            z = 2 * y - x
            if z in pos and z > x:
                edges.append((i, pos[z]))
    edges = sorted(set(edges))
    m = cp_model.CpModel()
    v = [m.NewBoolVar(f"v{i}") for i in range(len(X))]
    for a, b in edges:
        m.Add(v[a] + v[b] <= 1)
    m.Maximize(sum(v))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = timelimit
    s.parameters.num_search_workers = 8
    st = s.Solve(m)
    status = s.StatusName(st)
    val = int(round(s.ObjectiveValue())) if status in ("OPTIMAL", "FEASIBLE") else None
    return val, status, len(edges)

def midpoint_pool(F):
    F = sorted(F); s = set()
    for i, a in enumerate(F):
        for b in F[i + 1:]:
            if (a + b) % 2 == 0:
                s.add((a + b) // 2)
    return sorted(s)

rng = np.random.default_rng(SEED)
N = 240
F0 = list(range(1, N + 1))
pool1 = midpoint_pool(F0)
F1 = sorted(rng.choice(pool1, size=80, replace=False).tolist())
pool2 = midpoint_pool(F1)
F2 = sorted(rng.choice(pool2, size=27, replace=False).tolist())

a0, st0, e0 = exact_alpha(F0, F1, timelimit=120)
a1, st1, e1 = exact_alpha(F1, F2, timelimit=120)
print("alphas:", a0, st0, e0, "|", a1, st1, e1)

chain = [F0, F1, F2]
alphas = [a0, a1]
violations = 0; checks = 0; worst = None
for step in range(2):
    if alphas[step] is None:
        continue
    X, Y = chain[step], chain[step + 1]
    Yset = {}
    for m in [2, 3, 4, 5, 8, 16, 17, 32]:
        ycnt = {}
        for y in Y:
            ycnt[y % m] = ycnt.get(y % m, 0) + 1
        classes = {}
        for x in X:
            key = (x % m, x % (2 * m))
            classes[key] = classes.get(key, 0) + 1
        for (rho, r2), c in classes.items():
            checks += 1
            bound = alphas[step] * (ycnt.get(rho, 0) + 1)
            if c > bound:
                violations += 1
            ratio = c / bound if bound else 0
            if worst is None or ratio > worst[0]:
                worst = (ratio, step, m, rho, c, bound)
print("per-class Cap-PR checks:", checks, "violations:", violations, "worst ratio:", worst)

# iterated pullback for each m,rho
iter_viol = 0; iter_checks = 0; iter_worst = None
if a0 is not None and a1 is not None:
    prod = (2 * a0 + 1) * (2 * a1 + 1)
    for m in [2, 3, 4, 5, 8, 16, 17, 32, 64]:
        y0 = {}; yt = {}
        for x in F0: y0[x % m] = y0.get(x % m, 0) + 1
        for x in F2: yt[x % m] = yt.get(x % m, 0) + 1
        for rho in range(m):
            iter_checks += 1
            lhs = y0.get(rho, 0) + 1
            rhs = prod * (yt.get(rho, 0) + 1)
            if lhs > rhs:
                iter_viol += 1
            r_ = lhs / rhs
            if iter_worst is None or r_ > iter_worst[0]:
                iter_worst = (r_, m, rho, lhs, rhs)
print("iterated checks:", iter_checks, "violations:", iter_viol, "worst:", iter_worst)

out = {"N": N, "sizes": [len(F0), len(F1), len(F2)],
       "alpha0": a0, "status0": st0, "edges0": e0,
       "alpha1": a1, "status1": st1, "edges1": e1,
       "per_class_checks": checks, "per_class_violations": violations,
       "per_class_worst_ratio": worst,
       "iterated_checks": iter_checks, "iterated_violations": iter_viol,
       "iterated_worst": iter_worst, "seed": SEED}
with open("results/pullback_check.json", "w") as f:
    json.dump(out, f, indent=2, default=str)
print(json.dumps(out, indent=2, default=str))
