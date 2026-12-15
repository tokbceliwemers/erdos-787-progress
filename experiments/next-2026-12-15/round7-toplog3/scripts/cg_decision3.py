"""Round7 decision constraint-generation for mu(N,B) <= k ?

Master (CP-SAT feasibility): vars y_sigma (pool), sum y <= k,
one constraint sum_{sigma in Mid(U)} y_sigma >= 1 per generated U.
Separation: exact max independent set in G(C,Y) (CP-SAT, exact_mu2.exact_alpha).
- If master INFEASIBLE on generated subset -> mu > k PROVED (subset relaxation infeasible).
- If master feasible Y with exact alpha <= B -> mu <= k PROVED (Y verified).
- Else add (B+1)-subsets of a maximum independent set (random + first ones) and iterate.
Initial constraints: all APs length B+1, all (B+1)-subsets of intervals of length <= L0.
Usage: python cg_decision3.py N B k timelimit [L0] [master_tlimit]
Writes/appends ../results/cg_decision3.json keyed (N,B,k).
"""
import itertools, json, os, random, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ortools.sat.python import cp_model
from exact_mu2 import exact_alpha, pool_sums, BASE

def solve_decision(N, B, k, tlimit, L0=10, master_tlimit=60.0, hint_Y=None):
    t0 = time.time()
    pool = list(range(1, 2*N-2))
    pidx = {s: i for i, s in enumerate(pool)}
    cons = []
    seen = set()
    def add_U(U):
        key = tuple(sorted(pool_sums(N, U)))
        if key not in seen:
            seen.add(key); cons.append(key); return 1
        return 0
    # APs length B+1
    d = 1
    while d*B < N:
        for a in range(N - d*B):
            add_U(tuple(a + t*d for t in range(B+1)))
        d += 1
    # interval subsets up to length L0
    for L in range(B+1, L0+1):
        for a0 in range(N-L+1):
            for U in itertools.combinations(range(a0, a0+L), B+1):
                add_U(U)
    init_n = len(cons)
    print(f"init constraints={init_n} (L0={L0}) t={time.time()-t0:.1f}s", flush=True)
    it = 0
    while True:
        it += 1
        elapsed = time.time()-t0
        if elapsed > tlimit:
            return {"N": N, "B": B, "k": k, "method": "cg_decision3",
                    "status_note": "TIME_BUDGET_EXCEEDED", "iterations": it,
                    "n_constraints": len(cons), "init_constraints": init_n,
                    "seconds": round(elapsed, 2)}
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"y{i}") for i in range(len(pool))]
        model.Add(sum(y) <= k)
        for sums in cons:
            model.Add(sum(y[pidx[s]] for s in sums) >= 1)
        if hint_Y is not None:
            hs = set(hint_Y)
            for i, s in enumerate(pool):
                model.AddHint(y[i], 1 if s in hs else 0)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = float(max(5.0, min(master_tlimit, tlimit-elapsed)))
        solver.parameters.num_search_workers = 8
        st = solver.Solve(model)
        status = solver.StatusName(st)
        print(f" it={it} master={status} cons={len(cons)} t={time.time()-t0:.1f}s", flush=True)
        if st == cp_model.INFEASIBLE:
            return {"N": N, "B": B, "k": k, "method": "cg_decision3",
                    "status_note": "PROVED_mu_gt_k (master infeasible on generated subset)",
                    "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                    "seconds": round(time.time()-t0, 2)}
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return {"N": N, "B": B, "k": k, "method": "cg_decision3",
                    "status_note": f"MASTER_{status}", "iterations": it,
                    "n_constraints": len(cons), "init_constraints": init_n,
                    "seconds": round(time.time()-t0, 2)}
        Y = [pool[i] for i in range(len(pool)) if solver.Value(y[i])]
        al, ast, Umax = exact_alpha(N, Y, tlimit=120.0)
        print(f"   |Y|={len(Y)} alpha={al} ({ast})", flush=True)
        if al is not None and al <= B:
            return {"N": N, "B": B, "k": k, "method": "cg_decision3",
                    "status_note": "PROVED_mu_le_k (feasible Y, exact alpha verified)",
                    "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                    "Y": Y, "verified_alpha": al, "verify_status": ast,
                    "seconds": round(time.time()-t0, 2)}
        if al is None:
            return {"N": N, "B": B, "k": k, "method": "cg_decision3",
                    "status_note": f"SEP_{ast}", "iterations": it,
                    "n_constraints": len(cons), "init_constraints": init_n,
                    "master_Y_size": len(Y), "seconds": round(time.time()-t0, 2)}
        rng = random.Random(777000 + it)
        subs = [tuple(sorted(Umax[:B+1]))]
        # all (B+1)-subsets if alpha small enough to enumerate cheaply, else random sample
        allsubs = list(itertools.combinations(sorted(Umax), B+1))
        if len(allsubs) <= 3000:
            subs += [tuple(s) for s in allsubs]
        else:
            for _ in range(200):
                subs.append(tuple(sorted(rng.sample(Umax, B+1))))
        added = 0
        for U in subs:
            added += add_U(U)
        print(f"   alpha={al} added {added} constraints (from {len(allsubs)} subsets of MIS)", flush=True)
        if added == 0:
            return {"N": N, "B": B, "k": k, "method": "cg_decision3",
                    "status_note": "NO_NEW_CONSTRAINTS (should not happen)", "iterations": it,
                    "n_constraints": len(cons), "seconds": round(time.time()-t0, 2)}

def main():
    N, B, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    tlimit = float(sys.argv[4]) if len(sys.argv) > 4 else 600.0
    L0 = int(sys.argv[5]) if len(sys.argv) > 5 else 10
    mt = float(sys.argv[6]) if len(sys.argv) > 6 else 60.0
    hint = None
    # hint: greedy incumbent if exists and size<=k... (only for (64,4) k>=50 etc; kept simple: none by default)
    print(f"decision N={N} B={B} k={k} timelimit={tlimit} L0={L0} master_tlimit={mt}", flush=True)
    r = solve_decision(N, B, k, tlimit, L0=L0, master_tlimit=mt, hint_Y=hint)
    print(" ->", {kk: r.get(kk) for kk in ("status_note", "iterations", "n_constraints", "seconds", "verified_alpha")}, flush=True)
    path = os.path.join(BASE, "results", "cg_decision3.json")
    out = json.load(open(path)) if os.path.exists(path) else []
    out = [x for x in out if not (x.get("N")==N and x.get("B")==B and x.get("k")==k)]
    out.append(r)
    json.dump(out, open(path, "w"), indent=1)
    print("wrote", path)

if __name__ == "__main__":
    main()
