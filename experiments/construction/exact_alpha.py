import numpy as np, sys, time, json, os
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path: sys.path.insert(0, _HERE)
import experiments as E
from ortools.sat.python import cp_model

OUT = os.path.join(os.environ.get('CONSTRUCTION_RESULTS', os.path.join(_HERE, 'runs', 'exact-default')), 'exact_alpha.json')

def cpsat_alpha(n, edges, tl=120):
    m = cp_model.CpModel()
    xs = [m.NewBoolVar(f"x{i}") for i in range(n)]
    for a, b in edges:
        m.Add(xs[a] + xs[b] <= 1)
    m.Maximize(sum(xs))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = float(tl)
    s.parameters.num_search_workers = 8
    st = s.Solve(m)
    status = s.StatusName(st)
    val = None; bound = None; chosen = []
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        val = int(round(s.ObjectiveValue())); bound = float(s.BestObjectiveBound())
        chosen = [i for i in range(n) if s.Value(xs[i])]
    return {"status": status, "value": val, "bound": bound, "chosen_positions": chosen}

def edges_1d(X, Y):
    pos = {int(v): i for i, v in enumerate(X)}
    ed = []
    for i, x in enumerate(X):
        xi = int(x)
        for y in Y:
            j = pos.get(int(y) - xi)
            if j is not None and j > i:
                ed.append((i, int(j)))
    return ed

def one_instance(name, X, Y, tl):
    rng = np.random.default_rng(999)
    alb, U, kind = E.heuristic_alpha(X, Y, rng, trials=30, targeted=True)
    ed = edges_1d(X, Y)
    print(f"{name}: n={len(X)} m={len(Y)} edges={len(ed)} heuristic_lb={alb} ({kind})", flush=True)
    t = time.time()
    ex = cpsat_alpha(len(X), ed, tl=tl)
    sec = time.time() - t
    chosen = ex["chosen_positions"]
    verified = bool(E.verify_independent(X, Y, chosen)) if chosen else None
    rec = {"name": name, "n": int(len(X)), "m": int(len(Y)), "edges": int(len(ed)),
           "heuristic_lb": int(alb), "heuristic_kind": kind,
           "cpsat_status": ex["status"], "cpsat_value": ex["value"], "cpsat_bound": ex["bound"],
           "chosen_verified": verified, "chosen_values_scaled": [int(X[i]) for i in chosen],
           "seconds": float(sec)}
    print(" ->", ex["status"], ex["value"], "bound", ex["bound"], "verified", verified, "sec", round(sec,1), flush=True)
    return rec

def main():
    results = []
    if os.path.exists(OUT):
        with open(OUT) as f:
            results = json.load(f)
    done = {r["name"] for r in results}
    def save():
        os.makedirs(os.path.dirname(OUT), exist_ok=True)
        with open(OUT, "w") as f:
            json.dump(results, f, indent=1)
    def add(name, X, Y, tl=120):
        if name in done:
            print("skip", name); return
        rec = one_instance(name, np.asarray(X, dtype=np.int64), np.asarray(Y, dtype=np.int64), tl)
        results.append(rec); done.add(name); save()
    # interval step0 instances (fresh seeds, documented here)
    for N0, seed in [(120, 7), (200, 7), (500, 21), (800, 21)]:
        rng = np.random.default_rng(seed)
        X = np.arange(N0, dtype=np.int64)
        ps, pr = E.pair_sums(X)
        Y, _ = E.select_Y(X, ps, pr, 0, 'uniform', rng, pool_type='int')
        add(f"interval_uniform_N{N0}_seed{seed}_step0", X, Y, tl=180)
    # interval top and weighted, N500
    for rule, kw in [('top', {}), ('weighted', {'gamma': 1.0})]:
        rng = np.random.default_rng(21)
        X = np.arange(500, dtype=np.int64)
        ps, pr = E.pair_sums(X)
        Y, _ = E.select_Y(X, ps, pr, 0, rule, rng, pool_type='int', **kw)
        add(f"interval_{rule}_N500_seed21_step0", X, Y, tl=180)
    # interval uniform step1 (X1 = Y0 from N500 seed21 uniform, then uniform Y1; no heuristic rng in between)
    rng = np.random.default_rng(21)
    X = np.arange(500, dtype=np.int64); ps, pr = E.pair_sums(X)
    Y0, _ = E.select_Y(X, ps, pr, 0, 'uniform', rng, pool_type='int')
    X1 = Y0.copy(); ps1, pr1 = E.pair_sums(X1)
    # NOTE: X1 values are scaled for step1 (denom exp 1); select_Y step_i=1 handles int pool
    Y1, _ = E.select_Y(X1, ps1, pr1, 1, 'uniform', rng, pool_type='int')
    add("interval_uniform_N500_seed21_step1", X1, Y1, tl=180)
    # Cantor step0 k7, k8 uniform
    for k in [7, 8]:
        rng = np.random.default_rng(31)
        X = E.make_F0('cantor', 0, rng, k=k)
        ps, pr = E.pair_sums(X)
        Y, _ = E.select_Y(X, ps, pr, 0, 'uniform', rng, pool_type='int')
        add(f"cantor_k{k}_uniform_step0", X, Y, tl=180)
    # random density source step0: N5000 p0.1 (rng used by make_F0 first, as in run_chain)
    rng = np.random.default_rng(41)
    X = E.make_F0('random_density', 5000, rng, p=0.1)
    ps, pr = E.pair_sums(X)
    Y, _ = E.select_Y(X, ps, pr, 0, 'uniform', rng, pool_type='int')
    add("randdens5000p01_uniform_step0", X, Y, tl=180)
    # clusters small step0
    rng = np.random.default_rng(51)
    X = E.make_F0('clusters', 0, rng, nclust=20, L=25, gap=25)
    ps, pr = E.pair_sums(X)
    Y, _ = E.select_Y(X, ps, pr, 0, 'uniform', rng, pool_type='int')
    add("clusters20x25_uniform_step0", X, Y, tl=180)
    print("ALL DONE")

if __name__ == "__main__":
    main()
