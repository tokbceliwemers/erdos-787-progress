"""AP+point exact-alpha toy (ML3 S6.2 case) + combined-class bound.
X=[0,384), Y=AP step8 from 0 plus midpoint point 196. s=8, classes mod 2s=16.
Exact alpha via CP-SAT (labelled OPTIMAL only if solver says so).
Combined bound: definition in ML3-EXTRACT.md S2. Partition of Z/16 by mod-8 residue
groups {1,2,3},{5,6,7},{0,4}. All counts exact integers.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import B_s

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "combined_small.json")

N = 384; s = 8
AP = list(range(0, N, s)); x0 = AP[len(AP)//2] + s//2
Y = sorted(AP + [x0]); X = list(range(N))
print("Y n=", len(Y), "x0=", x0, "Y residues mod8:", sorted({y % 8 for y in Y}))

# exact alpha
from ortools.sat.python import cp_model
idx = {v: i for i, v in enumerate(X)}; Xset = set(X); edges = set()
for y in Y:
    for x in X:
        p = 2*y - x
        if p in Xset and x < p: edges.add((idx[x], idx[p]))
m = cp_model.CpModel(); xs = [m.NewBoolVar(f"x{i}") for i in range(len(X))]
for a, b in edges: m.Add(xs[a] + xs[b] <= 1)
m.Maximize(sum(xs))
solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = 60.0
solver.parameters.num_search_workers = 8
st = solver.Solve(m); status = solver.StatusName(st)
alpha_val = int(round(solver.ObjectiveValue())) if status in ("OPTIMAL", "FEASIBLE") else None
indep = sorted(X[i] for i in range(len(X)) if solver.Value(xs[i])) if alpha_val else []
print("exact alpha:", alpha_val, status, "edges:", len(edges))

# combined independent construction: residues 1,2,3 mod 8
comb = [x for x in X if x % 8 in (1, 2, 3)]
# verify independence directly
cset = set(comb); bad = [(a, b) for a in comb for b in comb if a < b and ((a+b) % 2 == 0 and (a+b)//2 in set(Y))]
print("combined residues123 size:", len(comb), "violations:", len(bad))

# per-class B_8(Y,A) threshold: smallest A with B>=|X|
def thresh_B():
    for A in range(0, 500):
        b, _ = B_s(Y, N, s, float(A))
        if b >= len(X): return A, b
    return None, None
A0, B0 = thresh_B()

# combined bound for specific partition of Z/16
Yrho = [sum(1 for y in Y if y % s == rho) for rho in range(s)]
classes = list(range(2*s))  # residues mod16
groups = {
    "res123": [r for r in classes if r % s in (1, 2, 3)],
    "res567": [r for r in classes if r % s in (5, 6, 7)],
    "res04": [r for r in classes if r % s in (0, 4)],
}
def D_of(S):
    D = 0; det = {}
    Sset = set(S)
    for r in S:
        M = set()
        for rp in S:
            if (rp - r) % 2 == 0:
                M.add(((r + rp)//2) % s)
        d = sum(Yrho[rho] for rho in M)
        det[r] = (sorted(M), d); D = max(D, d)
    return D, det

cap1 = N/(2*s) + 1
def Bcomb(A):
    tot = 0.0; info = {}
    for name, S in groups.items():
        D, det = D_of(S)
        term = min(len(S)*cap1, A*(1+D))
        info[name] = {"classes": S, "D": D, "term": term}
        tot += term
    return tot, info

def thresh_comb():
    for A in range(0, 500):
        b, _ = Bcomb(float(A))
        if b >= len(X): return A, b
    return None, None
Ac, Bc = thresh_comb()
_, info_at_Ac = Bcomb(float(Ac)) if Ac is not None else (None, {})

rec = {
    "N": N, "s": s, "x0": x0, "nY": len(Y), "nX": len(X),
    "Y_rho_mod8": Yrho,
    "alpha_exact_CPSAT": alpha_val, "alpha_status": status, "n_edges": len(edges),
    "combined_residues123_size_verified_independent": len(comb),
    "single_mod16_class_size": 24,
    "perclass_B8_threshold_A0(alpha>=A0+1 forced)": A0, "B8_at_A0": B0,
    "combined_partition_threshold_Ac(alpha>=Ac+1 forced)": Ac, "Bcomb_at_Ac": Bc,
    "combined_groups_at_Ac": info_at_Ac,
    "indep_set_residues_mod16_of_CPSAT_optimum": sorted({x % 16 for x in indep}),
}
print(json.dumps(rec, indent=2))
os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w") as f: json.dump(rec, f, indent=2)
print("wrote", OUT)
