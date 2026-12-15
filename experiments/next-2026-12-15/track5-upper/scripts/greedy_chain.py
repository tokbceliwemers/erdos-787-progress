"""Track5 Attack C numerics: completed chains, uniform vs solver-greedy (alpha-descent).
Representation (construction STATUS s1): Fi stored scaled by 2^i as sorted ints X.
Pool sums S={x+y: x<y in X, (x+y) % 2^(i+1)==0}; selecting sum s <-> midpoint s/2^(i+1).
Next X = selected sums (scale 2^(i+1)). Genuine chain by construction.
alpha_lb = largest independent set FOUND (randomised greedy) -> rigorous LOWER bound on alpha.
K_lb = sum alpha_lb over recorded steps <= true K. ratio_lb >= true ratio.
Exact alpha (CP-SAT) only where status OPTIMAL is printed; never upgraded to upper-bound claim
unless OPTIMAL (then it IS alpha). Seed fixed.
"""
import random, math, json, sys
from collections import Counter

def best_independent(X, Ysums, trials=20, rng=None):
    """Randomised greedy maximal independent sets. Returns (size, list)."""
    Yset=set(Ysums); best=[]
    n=len(X)
    for t in range(trials):
        order=list(range(n)); rng.shuffle(order)
        sel=[]; selset=set()
        # forbid sums: maintain set of forbidden vertices via pair sums with selected
        for idx in order:
            v=X[idx]
            ok=True
            for u in sel:
                if v+u in Yset:
                    ok=False; break
            if ok:
                sel.append(v)
        if len(sel)>len(best): best=sel[:]
    return len(best), best

def exact_alpha_cp(X, Ysums, tl=30):
    from ortools.sat.python import cp_model
    n=len(X); idx={v:i for i,v in enumerate(X)}; Yset=set(Ysums); edges=[]
    for i,x in enumerate(X):
        for j in range(i+1,n):
            if x+X[j] in Yset: edges.append((i,j))
    m=cp_model.CpModel(); xv=[m.NewBoolVar(f"x{i}") for i in range(n)]
    for u,v in edges: m.Add(xv[u]+xv[v]<=1)
    m.Maximize(sum(xv)); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_search_workers=8
    st=s.Solve(m); val=int(round(s.ObjectiveValue())) if st in (cp_model.OPTIMAL,cp_model.FEASIBLE) else None
    return val, s.StatusName(st)

def pool_sums(X,i):
    mod=2**(i+1); res=[]
    # reps via counter of pair sums (distinct pairs)
    for a in range(len(X)):
        xa=X[a]
        for b in range(a+1,len(X)):
            s=xa+X[b]
            if s%mod==0: res.append(s)
    return res

def run_chain(N0, mode, seed=20261215, exact_small=False):
    rng=random.Random(seed)
    X=list(range(N0))  # Fi=[0,N0) scale 2^0=1 (shift irrelevant)
    hist=[]; i=0; K_lb=0
    while len(X)>=10 and i<25:
        n=len(X); m=max(1,round(n/3))
        pool=pool_sums(X,i)
        if len(pool)<m:
            hist.append({"step":i,"n":n,"m_target":m,"pool":len(pool),"note":"pool<m, stop"})
            break
        reps=Counter(pool)
        if mode=="uniform":
            Y=rng.sample(pool,m) if len(pool)>m else pool[:]
        elif mode=="greedy":
            Yset=set()
            rounds=0
            while len(Yset)<m and rounds<200:
                rounds+=1
                if exact_small and n<=200:
                    # exact max independent for current Y (if Y empty, alpha=n: use random maximal via exact on empty graph = all)
                    if Yset:
                        Uval,Ustatus=exact_alpha_cp(X,sorted(Yset),tl=20)
                        # recover a max indep set from heuristic search seeded... use heuristic best instead for set, exact only for reporting
                        _,U=best_independent(X,sorted(Yset),trials=10,rng=rng)
                    else:
                        U=X[:]
                else:
                    _,U=best_independent(X,sorted(Yset),trials=12,rng=rng)
                cand=[]
                Uset=list(U)
                for a in range(len(Uset)):
                    for b in range(a+1,len(Uset)):
                        s=Uset[a]+Uset[b]
                        if s in reps and s not in Yset: cand.append(s)
                if not cand:
                    rest=[s for s in pool if s not in Yset]
                    rng.shuffle(rest); Yset.update(rest[:m-len(Yset)]); break
                cand=sorted(set(cand), key=lambda s:-reps[s])
                Yset.update(cand[:min(20,m-len(Yset))])
            Y=sorted(Yset)
        else: raise ValueError(mode)
        alb,U=best_independent(X,Y,trials=30,rng=rng)
        exact=None; estatus=None
        if exact_small and n<=200:
            exact,estatus=exact_alpha_cp(X,Y,tl=60)
        hist.append({"step":i,"n":n,"m":len(Y),"pool":len(pool),"alpha_lb":alb,
                     "alpha_exact_or_feasible":exact,"alpha_status":estatus})
        K_lb+=alb
        X=sorted(set(Y)); i+=1
    ratio = math.log(N0)/(math.log(2*K_lb)**2) if K_lb>0 else None
    return {"N0":N0,"mode":mode,"seed":seed,"K_lb_recorded":K_lb,"ratio_lb_upperbound_on_true":ratio,
            "terminal_note":"recorded steps only until n<10 or pool<m; remaining true cost >=0, so true K>=K_lb and true ratio <= ratio_lb",
            "history":hist}

if __name__=="__main__":
    out=[]
    for N0,mode,exact in [(120,"uniform",True),(120,"greedy",True),(200,"uniform",True),(200,"greedy",False),(500,"uniform",False),(500,"greedy",False),(2000,"uniform",False),(2000,"greedy",False)]:
        print(f"=== N0={N0} mode={mode} exact_small={exact} ===", flush=True)
        r=run_chain(N0,mode,exact_small=exact)
        print(f"K_lb={r['K_lb_recorded']} ratio_lb={r['ratio_lb_upperbound_on_true']}")
        for h in r["history"]: print(" ",h)
        out.append(r)
    with open("results/greedy_chain.json","w") as f: json.dump(out,f,indent=1)
    print("wrote results/greedy_chain.json")
