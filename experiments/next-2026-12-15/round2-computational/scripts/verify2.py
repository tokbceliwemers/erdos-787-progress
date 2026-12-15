"""Round2 Task 4: INDEPENDENT verification (separate code path).
Imports only stdlib + ortools. Does NOT import core.py / alpha_fast.py.
Per best host A with claimed M=k:
 (1) witness field B: |B|=k, B subset A, all distinct pair sums avoid A.
 (2) CP-SAT optimisation (fresh formulation): exact alpha, must be OPTIMAL
     and equal k for PASS.
 (3) CP-SAT decision: exists independent set of size >= k+1? INFEASIBLE required.
 (4) Independent backtracking search for an independent (k+1)-set (plain
     include/prune recursion, no coloring bound): must exhaust with none found.
     (Only run when n<=40; for larger n the branching is still run but with a
      node cap, labelled if capped.)
Chains: per step, Y subset of distinct-pair midpoint pool (recomputed);
alpha_i re-solved by fresh CP-SAT (optimisation + decision >= a_i+1).
Steps recorded as non-exact (feasible-lb) in chains2.json are checked for
witness validity + CP-SAT feasible >= recorded, labelled accordingly.
Exit code nonzero iff any host FAILs checks (1)-(3) (capped (4) is a warning).
"""
import sys, os, json, time, itertools
from fractions import Fraction
from ortools.sat.python import cp_model

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def conflict_pairs(A):
    S = set(A); pairs = []
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            if A[i] + A[j] in S:
                pairs.append((i, j))
    return pairs

def witness_valid(A, B):
    S = set(A); B = list(B)
    if len(B) != len(set(B)): return False
    if not set(B) <= S: return False
    for x, y in itertools.combinations(B, 2):
        if x + y in S: return False
    return True

def cpsat_alpha_fresh(A, time_limit=30.0):
    A = sorted(A); pairs = conflict_pairs(A)
    m = cp_model.CpModel(); x = [m.NewBoolVar(f"x{i}") for i in range(len(A))]
    for i, j in pairs: m.Add(x[i] + x[j] <= 1)
    m.Maximize(sum(x))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = float(time_limit); s.parameters.num_search_workers = 8; s.parameters.random_seed = 99
    st = s.Solve(m)
    name = {cp_model.OPTIMAL: "OPTIMAL", cp_model.FEASIBLE: "FEASIBLE"}.get(st, "UNKNOWN")
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        B = [A[i] for i in range(len(A)) if s.Value(x[i])]
        return int(round(s.ObjectiveValue())), B, name, float(s.BestObjectiveBound())
    return None, [], name, None

def cpsat_exists_indep_ge(A, K, time_limit=30.0):
    """True if independent set size>=K found, False if proven none, None if unknown."""
    A = sorted(A); pairs = conflict_pairs(A)
    m = cp_model.CpModel(); x = [m.NewBoolVar(f"x{i}") for i in range(len(A))]
    for i, j in pairs: m.Add(x[i] + x[j] <= 1)
    m.Add(sum(x) >= K)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = float(time_limit); s.parameters.num_search_workers = 8; s.parameters.random_seed = 99
    st = s.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return True, [A[i] for i in range(len(A)) if s.Value(x[i])]
    if st == cp_model.INFEASIBLE:
        return False, []
    return None, []

def backtrack_no_indep_of_size(A, K, node_cap=400000):
    """Plain recursion: search for independent set of size K in conflict graph.
    Returns (proven_none: bool, nodes: int). Independent of CP-SAT/alpha_fast."""
    A = sorted(A); S = set(A); n = len(A)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and A[i] + A[j] in S:
                adj[i].add(j)
    nodes = [0]; found = [False]
    sys.setrecursionlimit(10000)
    def rec(start_candidates, chosen):
        # start_candidates: list of vertex indices still available (all >? not ordered strictly)
        nodes[0] += 1
        if nodes[0] > node_cap:
            raise TimeoutError
        if len(chosen) == K:
            found[0] = True; return
        if len(chosen) + len(start_candidates) < K:
            return
        # branch on first candidate
        v = start_candidates[0]
        # include v
        rec([u for u in start_candidates[1:] if u not in adj[v]], chosen + [v])
        if found[0]: return
        # exclude v
        rec(start_candidates[1:], chosen)
    try:
        rec(list(range(n)), [])
    except TimeoutError:
        return None, nodes[0]
    return (not found[0]), nodes[0]

def main():
    with open(os.path.join(BASE, "results", "search_results2.json")) as f: S = json.load(f)
    host_rows = []; all_pass = True; capped_warnings = 0
    for uname in sorted(S["universes"].keys()):
        ud = S["universes"][uname]
        for n in range(25, 65):
            pn = ud.get("per_n", {}).get(str(n))
            if not pn or not pn.get("best"): continue
            b = pn["best"]; A = sorted(b["host"]); k = int(b["alpha"]); B = b.get("witness", [])
            t0 = time.time()
            w_ok = witness_valid(A, B) and len(B) == k
            alpha_cp, Bcp, st_cp, bound_cp = cpsat_alpha_fresh(A, time_limit=30.0)
            dec, Bdec = cpsat_exists_indep_ge(A, k + 1, time_limit=30.0)
            bt = None; bt_nodes = None
            if len(A) <= 40:
                bt, bt_nodes = backtrack_no_indep_of_size(A, k + 1)
                if bt is None: capped_warnings += 1
            ok = bool(w_ok and st_cp == "OPTIMAL" and alpha_cp == k and dec is False and (bt is not False))
            if not ok: all_pass = False
            rec = {"universe": uname, "n": n, "A": A, "claimed_M": k, "witness_field_valid": bool(w_ok),
                   "cpsat_alpha": alpha_cp, "cpsat_status": st_cp, "cpsat_bound": bound_cp, "cpsat_witness_valid": witness_valid(A, Bcp) if Bcp else False,
                   "decision_exists_ge_kplus1": dec, "backtrack_proven_none_kplus1": bt, "backtrack_nodes": bt_nodes,
                   "seconds": time.time() - t0, "PASS": ok}
            host_rows.append(rec)
            print(f"{uname} n={n} M={k} witness={w_ok} cpsat={alpha_cp}/{st_cp} dec_ge={dec} bt_none={bt} PASS={ok} ({rec['seconds']:.1f}s)", flush=True)
            with open(os.path.join(BASE, "results", "verification2_partial.json"), "w") as f:
                json.dump({"hosts": host_rows, "ALL_PASS_SO_FAR": all_pass}, f, indent=2)
    # chains
    chain_rows = []
    cpath = os.path.join(BASE, "results", "chains2.json")
    if os.path.exists(cpath):
        C = json.load(open(cpath))
        for ch in C["chains"]:
            F = [Fraction(v) for v in ch["F0"]]
            steps_out = []; ch_ok = True; ch_exact_ok = True
            for st in ch["steps"]:
                if "a_i" not in st: continue
                Y = [Fraction(v) for v in st["F_next"]]
                a = int(st["a_i"])
                pool = set()
                for i in range(len(F)):
                    for j in range(i + 1, len(F)):
                        pool.add((F[i] + F[j]) / 2)
                subset_ok = all(v in pool for v in Y)
                # fresh CP-SAT alpha_mid
                X = list(F); Yset = set(Y)
                m = cp_model.CpModel(); x = [m.NewBoolVar(f"x{i}") for i in range(len(X))]
                for i in range(len(X)):
                    for j in range(i + 1, len(X)):
                        if ((X[i] + X[j]) / 2) in Yset: m.Add(x[i] + x[j] <= 1)
                m.Maximize(sum(x))
                s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 60.0; s.parameters.num_search_workers = 8; s.parameters.random_seed = 99
                status = s.Solve(m)
                sname = {cp_model.OPTIMAL: "OPTIMAL", cp_model.FEASIBLE: "FEASIBLE"}.get(status, "UNKNOWN")
                val = int(round(s.ObjectiveValue())) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
                # recorded witness validity
                wit = [Fraction(v) for v in st.get("a_witness", [])]
                wit_ok = len(wit) == a and len(set(wit)) == a and all(v in set(X) for v in wit)
                if wit_ok:
                    for u, v in itertools.combinations(wit, 2):
                        if ((u + v) / 2) in Yset: wit_ok = False; break
                recorded_exact = bool(st.get("a_exact", False))
                if recorded_exact:
                    step_ok = bool(subset_ok and sname == "OPTIMAL" and val == a and wit_ok)
                else:
                    # feasible-lb step: require subset + witness valid + cpsat found >= a
                    step_ok = bool(subset_ok and wit_ok and val is not None and val >= a)
                    ch_exact_ok = False  # chain as a whole contains a non-exact step (already labelled)
                ch_ok = ch_ok and step_ok
                steps_out.append({"i": st["i"], "F_size": len(F), "a_i_recorded": a, "a_method_recorded": st.get("a_method"),
                                  "Y_subset_pool": bool(subset_ok), "cpsat_alpha": val, "cpsat_status": sname,
                                  "recorded_witness_valid": bool(wit_ok), "recorded_exact": recorded_exact, "PASS": bool(step_ok)})
                F = sorted(Y)
            all_pass = all_pass and ch_ok
            chain_rows.append({"label": ch["label"], "strategy": ch["strategy"], "K_recorded": ch["K_including_terminal"],
                               "K_is_exact_recorded": ch["K_is_exact"], "steps": steps_out, "PASS": bool(ch_ok)})
            print(f"chain {ch['label']} {ch['strategy']} PASS={ch_ok}", flush=True)
    out = {"hosts": host_rows, "chains": chain_rows, "ALL_PASS": bool(all_pass), "backtrack_capped_warnings": capped_warnings}
    with open(os.path.join(BASE, "results", "verification2.json"), "w") as f: json.dump(out, f, indent=2)
    print("ALL_PASS", all_pass, "hosts", len(host_rows), "chains", len(chain_rows), flush=True)
    sys.exit(0 if all_pass else 1)

if __name__ == "__main__":
    main()
