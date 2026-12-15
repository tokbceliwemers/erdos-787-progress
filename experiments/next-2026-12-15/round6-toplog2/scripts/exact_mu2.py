"""Round6 exact mu(C,B) for 1-D interval C=[0,N), N=16,32,64, B=2,3,4.

Pool Mid*(C) = {a+b: 0<=a<b<N} = [1,2N-3] (integers).
mu_count = min |Y|, Y subset of pool, s.t. every U subset of C, |U|=B+1,
has Mid(U) intersect Y != empty (equiv alpha(G(C,Y))<=B).

Two methods:
 - direct: one CP-SAT hitting constraint per (B+1)-subset U (feasible counts only)
 - constraint generation (CG): master hitting problem over generated U's;
   separation = exact max independent set (CP-SAT) in G(C,Y); if alpha>B,
   take a (B+1)-subset of a maximum independent set as new constraint.
   CG terminates with master OPTIMAL + separated alpha<=B => mu OPTIMAL
   (master is a relaxation: fewer constraints => its optimum <= mu;
    feasible Y attaining it => equality).
Every optimal/feasible Y is independently re-verified with exact_alpha.

Usage: python exact_mu2.py [case_spec ...] [time_budget_seconds]
  case_spec like 32:4   (N:B). Default: all cases below.
Writes/appends ../results/exact_mu2.json (list, merged by (N,B)).
"""
import itertools, json, math, os, sys, time
from ortools.sat.python import cp_model

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def pool_sums(N, U):
    s = set()
    for i, j in itertools.combinations(U, 2):
        s.add(i + j)
    return sorted(s)

def exact_alpha(N, Yset, tlimit=120.0):
    """max independent set in G([N],Y); returns (alpha, status, one_max_set)"""
    Y = set(Yset)
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{i}") for i in range(N)]
    for a in range(N):
        for b in range(a+1, N):
            if (a+b) in Y:
                m.Add(x[a] + x[b] <= 1)
    m.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(tlimit)
    solver.parameters.num_search_workers = 8
    st = solver.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, solver.StatusName(st), None
    U = [i for i in range(N) if solver.Value(x[i])]
    return len(U), solver.StatusName(st), U

def solve_direct(N, B, tlimit):
    t0 = time.time()
    pool = list(range(1, 2*N-2))          # 1 .. 2N-3
    pidx = {s: i for i, s in enumerate(pool)}
    model = cp_model.CpModel()
    y = [model.NewBoolVar(f"y{i}") for i in range(len(pool))]
    nU = 0
    for U in itertools.combinations(range(N), B+1):
        sums = pool_sums(N, U)
        model.Add(sum(y[pidx[s]] for s in sums) >= 1)
        nU += 1
    model.Minimize(sum(y))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(tlimit)
    solver.parameters.num_search_workers = 8
    st = solver.Solve(model)
    status = solver.StatusName(st)
    res = {"N": N, "B": B, "method": "direct", "n_U_constraints": nU,
           "solver_status": status, "seconds": round(time.time()-t0, 2)}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        Y = [pool[i] for i in range(len(pool)) if solver.Value(y[i])]
        al, ast, _ = exact_alpha(N, Y)
        res["verified_alpha"] = al; res["verify_status"] = ast
        res["Y"] = Y
        if st == cp_model.OPTIMAL:
            res["mu_count"] = len(Y)
        else:
            res["incumbent_upper"] = len(Y)
            res["solver_bound"] = float(solver.BestObjectiveBound())
    return res

def solve_cg(N, B, tlimit, master_tlimit=60.0, sep_tlimit=120.0):
    t0 = time.time()
    pool = list(range(1, 2*N-2))
    pidx = {s: i for i, s in enumerate(pool)}
    # initial constraints: all intervals and all APs of length B+1
    cons = []   # list of frozenset of pool indices (Mid(U))
    seen = set()
    def add_U(U):
        key = tuple(sorted(pool_sums(N, U)))
        if key not in seen:
            seen.add(key); cons.append(key)
    for a in range(N-B):
        add_U(tuple(range(a, a+B+1)))
    d = 1
    while d * B < N:
        for a in range(N - d*B):
            add_U(tuple(a + t*d for t in range(B+1)))
        d += 1
    init_n = len(cons)
    it = 0
    while True:
        it += 1
        if time.time() - t0 > tlimit:
            return {"N": N, "B": B, "method": "CG", "status_note": "TIME_BUDGET_EXCEEDED",
                    "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                    "seconds": round(time.time()-t0, 2)}
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"y{i}") for i in range(len(pool))]
        for sums in cons:
            model.Add(sum(y[pidx[s]] for s in sums) >= 1)
        model.Minimize(sum(y))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = float(master_tlimit)
        solver.parameters.num_search_workers = 8
        st = solver.Solve(model)
        status = solver.StatusName(st)
        if st != cp_model.OPTIMAL:
            return {"N": N, "B": B, "method": "CG", "status_note": f"MASTER_{status}",
                    "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                    "seconds": round(time.time()-t0, 2)}
        Y = [pool[i] for i in range(len(pool)) if solver.Value(y[i])]
        master_lb = len(Y)
        al, ast, Umax = exact_alpha(N, Y, tlimit=sep_tlimit)
        if al is None:
            return {"N": N, "B": B, "method": "CG", "status_note": f"SEP_{ast}",
                    "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                    "master_lb": master_lb, "seconds": round(time.time()-t0, 2)}
        if al <= B:
            return {"N": N, "B": B, "method": "CG", "status_note": "OPTIMAL_CG",
                    "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                    "mu_count": master_lb, "Y": Y, "verified_alpha": al,
                    "verify_status": ast, "seconds": round(time.time()-t0, 2)}
        # add constraint from a (B+1)-subset of the independent set, plus
        # several random (B+1)-subsets of it to speed convergence (deterministic seed)
        import random
        rng = random.Random(12345 + it)
        subs = [tuple(sorted(Umax[:B+1]))]
        for _ in range(20):
            subs.append(tuple(sorted(rng.sample(Umax, B+1))))
        added = 0
        for U in subs:
            key = tuple(sorted(pool_sums(N, U)))
            if key not in seen:
                seen.add(key); cons.append(key); added += 1
        if it % 20 == 0 or it < 5:
            print(f"  CG N={N} B={B} it={it} master_lb={master_lb} alpha={al} cons={len(cons)} "
                  f"t={time.time()-t0:.1f}s", flush=True)

CASES_DIRECT = [(16,2),(16,3),(16,4),(32,2),(32,3),(32,4),(64,2),(64,3)]
CASES_CG = [(64,4)]

def decorate(res):
    N, B = res["N"], res["B"]
    if "mu_count" in res:
        mu = res["mu_count"]; dens = mu/(2*N-3)
        res["mu_density"] = dens
        res["dens_x_B"] = dens*B
        res["dens_x_B_over_logN"] = dens*B/math.log(N)
        res["dens_over_logN_over_B"] = dens*B/math.log(N)
        res["logN_over_B"] = math.log(N)/B
    elif "incumbent_upper" in res:
        res["incumbent_density_upper"] = res["incumbent_upper"]/(2*N-3)
    return res

def singleton_control(N):
    """Y={N-1} (centre sum for [0,N), N even): matching a<->N-1-a, alpha=N/2."""
    Y = [N-1]
    al, ast, _ = exact_alpha(N, Y)
    return {"N": N, "B=|C|/2": N//2, "singleton_sigma": N-1, "mu_count": 1,
            "verified_alpha_singleton": al, "verify_status": ast,
            "note": "mu=1 optimal: alpha=N/2<=B and mu>=1 since B<N (any Y empty gives alpha=N>B)"}

def main():
    args = sys.argv[1:]
    budget = 900.0
    specs = []
    for a in args:
        if ":" in a:
            n, b = a.split(":"); specs.append((int(n), int(b)))
        else:
            budget = float(a)
    if not specs:
        specs = CASES_DIRECT + CASES_CG
    out_path = os.path.join(BASE, "results", "exact_mu2.json")
    out = []
    if os.path.exists(out_path):
        try: out = json.load(open(out_path))
        except Exception: out = []
    done = {(r.get("N"), r.get("B"), r.get("method")) for r in out
            if r.get("mu_count") is not None or r.get("status_note") == "OPTIMAL_CG"}
    for (N, B) in specs:
        direct_ok = (N, B) in CASES_DIRECT
        method = "direct" if direct_ok else "CG"
        if (N, B, method) in done:
            print(f"skip done N={N} B={B} {method}", flush=True); continue
        print(f"case N={N} B={B} method={method} budget={budget} ...", flush=True)
        if direct_ok:
            r = solve_direct(N, B, budget)
        else:
            r = solve_cg(N, B, budget)
        r = decorate(r)
        print(" ->", {k: r.get(k) for k in ("method","mu_count","mu_density","solver_status","status_note","verified_alpha","seconds")}, flush=True)
        out = [x for x in out if not (x.get("N")==N and x.get("B")==B and x.get("method")==method)]
        out.append(r)
        json.dump(out, open(out_path, "w"), indent=1)
    # singleton controls (analytic + exact alpha check)
    ctrl_path = os.path.join(BASE, "results", "singleton_control.json")
    ctrl = [singleton_control(N) for N in (16, 32, 64)]
    json.dump(ctrl, open(ctrl_path, "w"), indent=1)
    print("singleton controls:", ctrl)

if __name__ == "__main__":
    main()
