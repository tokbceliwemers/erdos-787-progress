"""Exact mu(C,B) by iterative constraint generation (fallback for large cases).

Master: min sum y_sigma s.t. sum_{sigma in Mid(U)} y_sigma >= 1 for U in pool.
Separation: exact max independent set in G(C, Y_master) via CP-SAT.
If alpha <= B, master optimum is feasible for all U and (master being a
relaxation) optimal.  Each round also adds, for the max independent set U*,
constraints for all (B+1)-subsets of U* (valid, violated-or-tight), plus
random greedy independent sets.  OPTIMAL status of final separation certifies.
Usage: python exact_mu_cg.py <sides comma-sep> <B> [max_rounds] [seed]
Appends/merges into ../results/exact_mu_cg.json
"""
import itertools, json, math, os, random, sys, time
from ortools.sat.python import cp_model

def box_points(ms):
    return list(itertools.product(*[range(m) for m in ms]))
def sigma(a,b): return tuple(x+y for x,y in zip(a,b))

def solve(ms, B, max_rounds=4000, seed=20261215):
    rng = random.Random(seed)
    pts = box_points(ms); n = len(pts)
    poolset = set()
    for i,a in enumerate(pts):
        for b in pts[i+1:]: poolset.add(sigma(a,b))
    pool = sorted(poolset); pidx = {s:i for i,s in enumerate(pool)}
    # Mid masks per pair index for speed in greedy separation
    pair_sigma_idx = {}
    for i in range(n):
        for j in range(i+1,n):
            pair_sigma_idx[(i,j)] = pidx[sigma(pts[i],pts[j])]
    constraints = {}  # frozenset of pool idx -> None (dedup)
    def add_U(idxs):
        s = frozenset(pair_sigma_idx[(i,j)] for i,j in itertools.combinations(sorted(idxs),2))
        if s not in constraints: constraints[s] = True; return True
        return False
    t0=time.time(); Yidx=[]; rounds=0; exact=False
    while rounds < max_rounds:
        rounds += 1
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"y{i}") for i in range(len(pool))]
        for s in constraints:
            model.Add(sum(y[k] for k in s) >= 1)
        model.Minimize(sum(y))
        solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds=120.0
        solver.parameters.num_search_workers=8
        st = solver.Solve(model)
        if st != cp_model.OPTIMAL:
            return {"C_sides":list(ms),"B":B,"status":solver.StatusName(st),"rounds":rounds,
                    "error":"master not optimal"}
        Yidx = [i for i in range(len(pool)) if solver.Value(y[i])]
        Yset = set(pool[i] for i in Yidx)
        # exact separation: max independent set
        mm = cp_model.CpModel(); x=[mm.NewBoolVar(f"x{i}") for i in range(n)]
        for (i,j),k in pair_sigma_idx.items():
            if pool[k] in Yset: mm.Add(x[i]+x[j]<=1)
        mm.Maximize(sum(x))
        s2 = cp_model.CpSolver(); s2.parameters.max_time_in_seconds=300.0; s2.parameters.num_search_workers=8
        st2 = s2.Solve(mm)
        alpha = int(round(s2.ObjectiveValue())) if st2 in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
        if st2 == cp_model.OPTIMAL and alpha <= B:
            exact=True; break
        Ustar = [i for i in range(n) if s2.Value(x[i])]
        added=0
        # sampled (B+1)-subsets of Ustar (adding all can blow up the master)
        subs = list(itertools.combinations(Ustar, B+1))
        rng.shuffle(subs)
        for sub in subs[:300]:
            if add_U(sub): added+=1
        # randomized greedy independent sets -> subsets
        for _ in range(30):
            order=list(range(n)); rng.shuffle(order); U=[]
            Yl=Yset
            for i in order:
                ok=True
                for j in U:
                    if sigma(pts[i],pts[j]) in Yl: ok=False; break
                if ok: U.append(i)
            if len(U)>=B+1:
                for sub in itertools.combinations(U[:min(len(U),B+4)], B+1):
                    if add_U(sub): added+=1
        if rounds%20==0 or rounds<3:
            print(f" round {rounds} |Y|={len(Yidx)} alpha={alpha} constraints={len(constraints)} +{added} t={time.time()-t0:.1f}s", flush=True)
        if added==0:
            print("  no new constraints but alpha>B?? stall"); break
    res={"C_sides":list(ms),"d":len(ms),"|C|":n,"B":B,"|Mid*(C)|_distinct":len(pool),
         "mu_count_cg": (len(Yidx) if exact else None), "exact":exact, "rounds":rounds,
         "n_constraints_final":len(constraints), "seconds":round(time.time()-t0,1),
         "method":"constraint-generation, exact MIS separation"}
    if exact:
        res["Y"]=[list(pool[i]) for i in Yidx]
        res["mu_density_Midstar"]=len(Yidx)/len(pool)
        res["density_x_B"]=len(Yidx)/len(pool)*B
    return res

if __name__=="__main__":
    ms=tuple(int(v) for v in sys.argv[1].split(","))
    B=int(sys.argv[2]); maxr=int(sys.argv[3]) if len(sys.argv)>3 else 4000
    print(f"CG case C={ms} B={B}", flush=True)
    r=solve(ms,B,maxr)
    print(r, flush=True)
    base=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results")
    os.makedirs(base,exist_ok=True)
    path=os.path.join(base,"exact_mu_cg.json")
    data=[]
    if os.path.exists(path): data=json.load(open(path))
    data.append(r)
    json.dump(data,open(path,"w"),indent=1)
    print("wrote",path)
