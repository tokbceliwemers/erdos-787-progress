"""Round3 POS theory utilities. Copied core.py/alpha_fast.py from round2 (unmodified).
Labels: exact = CP-SAT OPTIMAL or lb==ub (greedy LB + complement-colouring UB)
        or capped B&B completion; otherwise [lb,ub] bounds only (heuristic screening).
"""
import random, time, sys
sys.path.insert(0, __file__.rsplit('\\',1)[0].rsplit('/',1)[0] if '\\' in __file__ else __file__.rsplit('/',1)[0])
try:
    from alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped
except ImportError:
    from scripts.alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped

def masks(A):
    return build_masks(list(A))

def lb_ub(A, trials=20, seed=12345):
    A = sorted(A); adj = build_masks(A)
    rng = random.Random(seed + len(A) * 1007 + (A[0] if A else 0))
    lb, wit = greedy_lb(adj, A, rng, random_trials=trials)
    ub = coloring_ub(adj)
    return lb, wit, ub, adj

def is_independent(A, B):
    S = set(A); B = list(B)
    return all(B[i] + B[j] not in S for i in range(len(B)) for j in range(i+1, len(B)))

def cpsat_exact(A, time_limit=30.0, workers=8):
    from ortools.sat.python import cp_model
    A = sorted(A); n = len(A); S = set(A)
    m = cp_model.CpModel(); x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if A[i] + A[j] in S:
                m.Add(x[i] + x[j] <= 1)
    m.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = int(workers)
    st = solver.Solve(m)
    names = {cp_model.OPTIMAL: "OPTIMAL", cp_model.FEASIBLE: "FEASIBLE",
             cp_model.INFEASIBLE: "INFEASIBLE", cp_model.UNKNOWN: "NOT_SOLVED"}
    sname = names.get(st, str(st))
    wit = ()
    val = None
    bound = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        val = int(round(solver.ObjectiveValue()))
        bound = float(solver.BestObjectiveBound())
        wit = tuple(A[i] for i in range(n) if solver.Value(x[i]))
    return val, wit, sname, bound

def exact_alpha(A, trials=20, node_cap=400000, cpsat_time=20.0, seed=999):
    """Return dict with status exact/feasible/bounds. Exact if lb==ub, capped B&B
    completes, or CP-SAT OPTIMAL."""
    A = sorted(A)
    lb, wit, ub, adj = lb_ub(A, trials=trials)
    if lb == ub:
        return {"M": lb, "witness": list(wit), "status": "EXACT-lb=ub", "lb": lb, "ub": ub}
    ex, wit2 = exact_alpha_capped(adj, A, node_cap=node_cap, incumbent=(lb, wit))
    if ex is not None:
        return {"M": ex, "witness": list(wit2), "status": "EXACT-cappedBB", "lb": lb, "ub": ub}
    # capped failed: incumbent from it may be better lb
    if wit2 and len(wit2) > lb:
        lb = len(wit2); wit = wit2
    val, wit3, sname, bound = cpsat_exact(A, time_limit=cpsat_time)
    if sname == "OPTIMAL":
        return {"M": val, "witness": list(wit3), "status": "EXACT-CPSAT-OPTIMAL", "lb": lb, "ub": ub, "cpsat_bound": bound}
    if val is not None:
        # feasible value is a lower bound; use best ub = min(coloring, floor(cpsat bound))
        ub2 = ub
        if bound is not None:
            ub2 = min(ub2, int(bound // 1) if bound == int(bound) else int(bound) + 0)
            # BestObjectiveBound may be fractional; integer ub = floor if close? use ceil-safe: int(bound) if bound fractional could cut optimum; use int(bound+1e-6) floor is valid for integer objective? bound is valid upper bound real, floor valid.
            ub2 = min(ub, int(bound + 1e-9))
        return {"M": None, "witness": list(wit3), "status": f"BOUNDS-cpsat-{sname}",
                "lb": max(lb, val), "ub": ub2, "cpsat_bound": bound}
    return {"M": None, "witness": list(wit), "status": f"BOUNDS-cpsat-{sname}", "lb": lb, "ub": ub}

def check_clique_blocks(A, blocks):
    """Verify blocks partition A and each block is a clique in G_A. Returns True/False."""
    A = sorted(A); S = set(A)
    flat = [x for b in blocks for x in b]
    if sorted(flat) != A:
        return False
    for b in blocks:
        for i in range(len(b)):
            for j in range(i+1, len(b)):
                if b[i] + b[j] not in S:
                    return False
    return True

def baseline_family(c, t, L=None):
    """A = [1..c] U {evens in (c, c+2t]} U {L}. f = first even > c.
    E = f+2(t-1) if t>0. Default L = f+E (perfect shell matching)."""
    A = list(range(1, c+1))
    if t > 0:
        f = c+1 if (c+1) % 2 == 0 else c+2
        shell = [f + 2*i for i in range(t)]
        E = shell[-1]
        A += shell
        if L is None:
            L = f + E
    else:
        shell = []; E = c; f = None
        if L is None:
            L = c + 1
    if L not in A:
        A.append(L)
    A = sorted(set(A))
    return A, {"c": c, "t": t, "f": f, "E": E, "L": L, "n": len(A)}

def baseline_certificate(c, t, L=None):
    """Witness B, clique blocks, predicted M for tuned family (conditions checked).
    Returns dict; 'proved_exact' True iff clique blocks verified (upper) and
    witness verified independent (lower) and sizes match."""
    A, info = baseline_family(c, t, L)
    S = set(A); L = info["L"]; f = info["f"]; E = info["E"]
    core = list(range(1, c+1))
    core_even = [x for x in core if x % 2 == 0]
    core_odd = [x for x in core if x % 2 == 1]
    shell = [x for x in A if c < x < L]
    # shell complementary pairs wrt L
    pairs = []; used = set(); singles = []
    for x in shell:
        if x in used: continue
        y = L - x
        if y in shell and y != x and y not in used:
            pairs.append(sorted([x, y])); used.add(x); used.add(y)
        else:
            singles.append([x]); used.add(x)
    blocks = [core_even, core_odd] + pairs + singles + [[L]]
    blocks = [b for b in blocks if b]
    clique_ok = check_clique_blocks(A, blocks)
    # witness: largest core even, largest core odd, upper element of each pair +
    # singles, and L
    B = []
    if core_even: B.append(core_even[-1])
    if core_odd: B.append(core_odd[-1])
    for pr in pairs:
        B.append(pr[1])
    for s in singles:
        B += s
    B.append(L)
    B = sorted(set(B))
    wit_ok = is_independent(A, B) and all(x in S for x in B)
    predicted = len(blocks)
    proved = bool(clique_ok and wit_ok and len(B) == predicted)
    return {"A": A, "info": info, "witness": B, "clique_blocks": blocks,
            "clique_ok": clique_ok, "witness_ok": wit_ok,
            "predicted_M": predicted, "proved_exact": proved,
            "formula_t_over_2_plus_3": (t + 1)//2 + 3 if t > 0 else None}
