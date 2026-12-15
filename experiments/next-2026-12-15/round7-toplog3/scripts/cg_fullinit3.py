"""Round7 CG with strong initial constraints for mu(N,B).
Initial: all (B+1)-subsets of intervals of length <= L0 (dedup by Mid set) + all APs.
Master: CP-SAT minimize sum y (per-iteration timelimit; dual bound tracked, valid lb for mu).
Separation: exact alpha (CP-SAT). If alpha<=B and master OPTIMAL -> mu certified.
If alpha<=B but master only FEASIBLE -> incumbent upper bound (dual bound is lb).
Else add all (B+1)-subsets of a maximum independent set (if <=5000) else 300 random subsets.
Hint: incumbent Y from results/greedy_incumbent.json / greedy_incumbents2.json if matching (N,B).
Usage: python cg_fullinit3.py N B timelimit L0 master_tlimit
Writes/appends ../results/cg_fullinit3.json keyed (N,B,L0).
"""
import itertools, json, os, random, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ortools.sat.python import cp_model
from exact_mu2 import exact_alpha, pool_sums, BASE

def load_hint(N, B):
    best = None
    for fn in ("greedy_incumbent.json", "greedy_incumbents2.json"):
        p = os.path.join(BASE, "results", fn)
        if not os.path.exists(p):
            continue
        try:
            d = json.load(open(p))
        except Exception:
            continue
        items = d if isinstance(d, list) else [d]
        for r in items:
            if r.get("N") == N and r.get("B") == B and "Y" in r:
                if best is None or len(r["Y"]) < len(best):
                    best = list(r["Y"])
    # also exact_mu2 incumbents
    p = os.path.join(BASE, "results", "exact_mu2.json")
    if os.path.exists(p):
        for r in json.load(open(p)):
            if r.get("N") == N and r.get("B") == B and "Y" in r:
                if best is None or len(r["Y"]) < len(best):
                    best = list(r["Y"])
    return best

def solve(N, B, tlimit, L0, master_tlimit):
    t0 = time.time()
    pool = list(range(1, 2*N-2))
    pidx = {s: i for i, s in enumerate(pool)}
    cons = []; seen = set()
    def add_U(U):
        key = tuple(sorted(pool_sums(N, U)))
        if key not in seen:
            seen.add(key); cons.append(key); return 1
        return 0
    d = 1
    while d*B < N:
        for a in range(N - d*B):
            add_U(tuple(a + t*d for t in range(B+1)))
        d += 1
    for L in range(B+1, L0+1):
        for a0 in range(N-L+1):
            for U in itertools.combinations(range(a0, a0+L), B+1):
                add_U(U)
    init_n = len(cons)
    hint = load_hint(N, B)
    print(f"N={N} B={B} L0={L0} init_cons={init_n} hint={len(hint) if hint else None} build_t={time.time()-t0:.1f}s", flush=True)
    best_ub = len(hint) if hint else None
    best_Y = hint
    best_lb = 0.0
    it = 0
    while time.time()-t0 < tlimit:
        it += 1
        elapsed = time.time()-t0
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"y{i}") for i in range(len(pool))]
        for sums in cons:
            model.Add(sum(y[pidx[s]] for s in sums) >= 1)
        model.Minimize(sum(y))
        if best_Y is not None:
            hs = set(best_Y)
            for i, s in enumerate(pool):
                model.AddHint(y[i], 1 if s in hs else 0)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = float(max(10.0, min(master_tlimit, tlimit-elapsed)))
        solver.parameters.num_search_workers = 8
        st = solver.Solve(model)
        status = solver.StatusName(st)
        elapsed = time.time()-t0
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(f" it={it} master={status} cons={len(cons)} t={elapsed:.1f}s lb={best_lb} ub={best_ub}", flush=True)
            break
        Y = [pool[i] for i in range(len(pool)) if solver.Value(y[i])]
        try:
            dual = float(solver.BestObjectiveBound())
        except Exception:
            dual = None
        if dual is not None:
            best_lb = max(best_lb, dual)
        al, ast, Umax = exact_alpha(N, Y, tlimit=180.0)
        print(f" it={it} master={status} |Y|={len(Y)} dual_lb={dual} alpha={al} ({ast}) cons={len(cons)} t={elapsed:.1f}s", flush=True)
        if al is not None and al <= B:
            if best_ub is None or len(Y) < best_ub:
                best_ub = len(Y); best_Y = Y
            if st == cp_model.OPTIMAL:
                return {"N": N, "B": B, "L0": L0, "method": "cg_fullinit3",
                        "status_note": "OPTIMAL (master optimal + alpha verified)",
                        "mu_count": len(Y), "Y": Y, "verified_alpha": al,
                        "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
                        "seconds": round(time.time()-t0, 2)}
            # feasible but master not optimal: cannot improve via this Y (it is master-feasible optimum candidate);
            # record incumbent and stop (dual bound is lb)
            return {"N": N, "B": B, "L0": L0, "method": "cg_fullinit3",
                    "status_note": "FEASIBLE incumbent (master not optimal)",
                    "incumbent_upper": best_ub, "dual_lb": best_lb, "Y": best_Y,
                    "verified_alpha": al, "iterations": it, "n_constraints": len(cons),
                    "init_constraints": init_n, "seconds": round(time.time()-t0, 2)}
        if al is None:
            print("  separation failed", flush=True); break
        rng = random.Random(424242 + it)
        allsubs = list(itertools.combinations(sorted(Umax), B+1))
        if len(allsubs) <= 5000:
            subs = [tuple(s) for s in allsubs]
        else:
            subs = [tuple(sorted(rng.sample(Umax, B+1))) for _ in range(500)]
        added = 0
        for U in subs:
            added += add_U(U)
        print(f"   added {added} (MIS size {al}, subsets {len(allsubs)})", flush=True)
        if added == 0:
            break
    return {"N": N, "B": B, "L0": L0, "method": "cg_fullinit3",
            "status_note": "TIME_BUDGET_EXCEEDED or ended",
            "incumbent_upper": best_ub, "dual_lb": best_lb, "Y": best_Y,
            "iterations": it, "n_constraints": len(cons), "init_constraints": init_n,
            "seconds": round(time.time()-t0, 2)}

def main():
    N, B = int(sys.argv[1]), int(sys.argv[2])
    tlimit = float(sys.argv[3]) if len(sys.argv) > 3 else 600.0
    L0 = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    mt = float(sys.argv[5]) if len(sys.argv) > 5 else 180.0
    r = solve(N, B, tlimit, L0, mt)
    print(" ->", {k: r.get(k) for k in ("status_note", "mu_count", "incumbent_upper", "dual_lb", "verified_alpha", "iterations", "seconds")}, flush=True)
    path = os.path.join(BASE, "results", "cg_fullinit3.json")
    out = json.load(open(path)) if os.path.exists(path) else []
    out = [x for x in out if not (x.get("N")==N and x.get("B")==B and x.get("L0")==L0)]
    out.append(r); json.dump(out, open(path, "w"), indent=1)
    print("wrote", path)

if __name__ == "__main__":
    main()
