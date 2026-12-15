"""Task 3: midpoint chains per construction STATUS sec.1, exact at tiny sizes.

Chain: F0=A (integers as Fractions), F_{i+1} subset of distinct-pair midpoints of F_i,
|F_{i+1}| = ceil(|F_i|/3) (primary protocol), a_i = alpha(G(F_i,F_{i+1})) exact.
Per-step choice of F_{i+1}: incumbent Y from baselines (top-m / best-of-20 random,
exact alpha = UB), then CP-SAT decision "exists Y, |Y|=m, alpha<=UB-1" (all-clause
CNF if C(|X|,k+1)<=260000 else CEGIS-lazy; clause per B: OR over pairs in B of
y_{midpoint(pair)}). INFEASIBLE proves per-step optimality; NOT_SOLVED leaves status
UNKNOWN_OPTIMALITY_HEURISTIC_Y (alpha of chosen Y is still exact). NOT globally
chain-optimal.
Terminal: when |F|=1 (or pool empty), a_last=|F| targeting empty set; K includes it.
Baselines at each step: uniform random Y (seeded, 20 trials, exact alpha of each)
and top-multiplicity Y. Scaled-integer representation X_i={x*2^i} also recorded.
"""
import sys, os, json, time, random, itertools, math
from fractions import Fraction
from collections import Counter
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import midpoint_pool, exact_alpha_mid
from ortools.sat.python import cp_model

def frac_str(f): return str(f.numerator) if f.denominator==1 else f"{f.numerator}/{f.denominator}"

def _pair_mid_index(X,pool):
    pidx={p:i for i,p in enumerate(pool)}; pair_mid={}
    for i in range(len(X)):
        for j in range(i+1,len(X)):
            pair_mid[(i,j)]=pidx[(Fraction(X[i])+Fraction(X[j]))/2]
    return pair_mid

def _clause_for_B(B,pair_mid):
    seen=[]
    for i,j in itertools.combinations(B,2):
        t=pair_mid[(i,j)]
        if t not in seen: seen.append(t)
    return tuple(seen)

def decide_k(X,pool,pair_mid,m,k,seed=1,workers=8,hint_Y=None):
    """Decide exists Y, |Y|=m, alpha(G(X,Y))<=k. All-clause if C(n,k+1)<=70000 else CEGIS lazy.
    Returns (status, Y_or_None, info). INFEASIBLE = proved (all clauses are necessary conditions)."""
    n=len(X); t0=time.time()
    def build(clauses):
        model=cp_model.CpModel(); y=[model.NewBoolVar(f"y{t}") for t in range(len(pool))]
        model.Add(sum(y)==m)
        for cl in clauses: model.AddBoolOr([y[t] for t in cl])
        if hint_Y is not None:
            hs=set(hint_Y)
            for t,p in enumerate(pool): model.AddHint(y[t], 1 if p in hs else 0)
        return model,y
    def solve(model,secs):
        s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=float(secs); s.parameters.num_search_workers=int(workers); s.parameters.random_seed=int(seed)
        return s, s.Solve(model)
    ncomb=math.comb(n,k+1) if k+1<=n else 0
    if ncomb<=260000:
        clauses=[_clause_for_B(B,pair_mid) for B in itertools.combinations(range(n),k+1)] if k+1<=n else []
        model,y=build(clauses); s,st=solve(model,40.0)
        if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
            return "SAT",[pool[t] for t in range(len(pool)) if s.Value(y[t])],{"method":"all-clause","clauses":len(clauses),"sec":time.time()-t0}
        if st==cp_model.INFEASIBLE: return "INFEASIBLE",None,{"method":"all-clause","clauses":len(clauses),"sec":time.time()-t0}
        return "NOT_SOLVED",None,{"method":"all-clause","clauses":len(clauses),"sec":time.time()-t0}
    # CEGIS lazy
    clauses=[]; seen=set()
    for it in range(400):
        if time.time()-t0>45: break
        model,y=build(clauses); s,st=solve(model,10.0)
        if st==cp_model.INFEASIBLE: return "INFEASIBLE",None,{"method":"cegis","clauses":len(clauses),"iters":it,"sec":time.time()-t0}
        if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return "NOT_SOLVED",None,{"method":"cegis","clauses":len(clauses),"iters":it,"sec":time.time()-t0}
        Y=[pool[t] for t in range(len(pool)) if s.Value(y[t])]
        a,w=exact_alpha_mid(X,Y)
        if a<=k: return "SAT",Y,{"method":"cegis","clauses":len(clauses),"iters":it,"sec":time.time()-t0}
        # add clauses for all (k+1)-subsets of the independent witness w (values -> indices in X)
        xidx={v:i for i,v in enumerate(X)}; Widx=[xidx[v] for v in w]
        for B in itertools.combinations(Widx,k+1):
            cl=_clause_for_B(B,pair_mid)
            if cl not in seen: seen.add(cl); clauses.append(cl)
    return "NOT_SOLVED",None,{"method":"cegis","clauses":len(clauses),"sec":time.time()-t0}

def choose_Y(X,m,seed=1):
    """Best Y found: start from baselines (exact alpha UB), then try to beat/prove via decide_k(UB-1).
    Returns dict with Y (Fractions), alpha_verified (exact for that Y), optimality_status."""
    X=list(X); pool=midpoint_pool(X); pair_mid=_pair_mid_index(X,pool)
    base=baselines(X,m,seed=seed+777)
    Y_best=[Fraction(v) for v in base["best_Y"]]; UB=base["best_alpha"]
    status="OPTIMAL_PER_STEP" if UB<=1 else "UNKNOWN_OPTIMALITY_HEURISTIC_Y"
    decisions=[]
    for attempt in range(4):
        if UB<=1: status="OPTIMAL_PER_STEP"; break
        st,Ycand,info=decide_k(X,pool,pair_mid,m,UB-1,seed=seed+attempt,hint_Y=Y_best)
        decisions.append({"k_tried":UB-1,"result":st,**info})
        if st=="SAT":
            a,w=exact_alpha_mid(X,sorted(Ycand))
            if a<UB: Y_best=sorted(Ycand); UB=a; status="UNKNOWN_OPTIMALITY_HEURISTIC_Y"; continue
            status="UNKNOWN_OPTIMALITY_HEURISTIC_Y"; break
        elif st=="INFEASIBLE":
            status="OPTIMAL_PER_STEP"; break
        else:
            status="UNKNOWN_OPTIMALITY_HEURISTIC_Y"; break
    a,w=exact_alpha_mid(X,Y_best)
    return {"Y":Y_best,"alpha_verified":a,"optimality_status":status,"baselines":base,"decisions":decisions,"pool_size":len(pool)}

def baselines(X,m,seed=42,trials=20):
    X=list(X); pool=midpoint_pool(X); rng=random.Random(seed)
    # top-multiplicity
    cnt=Counter()
    for i in range(len(X)):
        for j in range(i+1,len(X)): cnt[(Fraction(X[i])+Fraction(X[j]))/2]+=1
    top=sorted(pool,key=lambda p:(-cnt[p],p))[:m]
    a_top,w_top=exact_alpha_mid(X,sorted(top))
    rand_alphas=[]; best_rand_Y=None; best_rand_a=None
    for t in range(trials):
        Y=sorted(rng.sample(pool,m)) if m<=len(pool) else pool
        a,w=exact_alpha_mid(X,Y); rand_alphas.append(a)
        if best_rand_a is None or a<best_rand_a: best_rand_a=a; best_rand_Y=Y
    if best_rand_a is not None and best_rand_a<a_top:
        best_Y=best_rand_Y; best_a=best_rand_a
    else:
        best_Y=sorted(top); best_a=a_top
    return {"topm_alpha":a_top,"topm_Y":[frac_str(v) for v in sorted(top)],
            "best_Y":[frac_str(v) for v in best_Y],"best_alpha":best_a,
            "random_alpha_min":min(rand_alphas) if rand_alphas else None,
            "random_alpha_median":sorted(rand_alphas)[len(rand_alphas)//2] if rand_alphas else None,
            "random_alpha_max":max(rand_alphas) if rand_alphas else None,"random_trials":trials}

def run_chain(A0, label, ratio_den=3, seed=1):
    F=[Fraction(v) for v in A0]; steps=[]; K=0; i=0; t0=time.time()
    while True:
        n=len(F)
        scaled=[int(v*(2**i)) for v in F]
        if n<=1:
            a_term=n; K+=a_term
            steps.append({"i":i,"F_size":n,"F_scaled_x2^i":scaled,"F":[frac_str(v) for v in F],"terminal_cost":a_term,"note":"target empty; a_last=|F| per sec.1"})
            break
        pool=midpoint_pool(F)
        if not pool:
            K+=n; steps.append({"i":i,"F_size":n,"F_scaled_x2^i":scaled,"terminal_cost":n}); break
        m=max(1, math.ceil(n/ratio_den))
        if m>len(pool): m=len(pool)
        chosen=choose_Y(F,m,seed=seed+100*i)
        Y=chosen["Y"]; a=chosen["alpha_verified"]; K+=a
        steps.append({"i":i,"F_size":n,"F_scaled_x2^i":scaled,"F":[frac_str(v) for v in F],
                      "pool_size":len(pool),"m_next":m,"a_i_exact_for_chosen_Y":a,"optimality_status":chosen["optimality_status"],
                      "decisions":chosen["decisions"],
                      "baselines":chosen["baselines"],"F_next":[frac_str(v) for v in Y],
                      "F_next_scaled_x2^(i+1)":[int(v*(2**(i+1))) for v in Y]})
        F=sorted(Y); i+=1
        if i>20: break
    D=float(max(Fraction(v) for v in A0)-min(Fraction(v) for v in A0)) if A0 else 0
    return {"label":label,"F0":[int(v) for v in A0],"ratio_den":ratio_den,"steps":steps,"K_including_terminal":K,
            "elapsed_sec":time.time()-t0,"diameter_F0":D,
            "log2D":math.log2(D) if D>0 else None,
            "log_squared_scale_proxy":(math.log(2*D)**2 if D>0 else None),
            "ratio_logD_over_log2K_squared": (math.log(D)/ (math.log(2*K)**2) if D>1 and K>0 else None),
            "note":"per-step optimal Y given m=ceil(n/3); NOT globally optimal chain; tiny-n sanity only, log^2 comparison meaningless asymptotically"}

def main():
    base_dir=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
    with open(os.path.join(base_dir,"results","search_results.json")) as f: S=json.load(f)
    chains=[]
    for uname in ("SYM32","POS64"):
        for n in (13,21,24):
            A=S["universes"][uname]["per_n"][str(n)]["best"]["host"]
            ipath=os.path.join(base_dir,"instances",f"best_{uname}_n{n:02d}.json")
            if os.path.exists(ipath):
                inst=json.load(open(ipath))
                if inst.get("primitive_A"): A=inst["primitive_A"]  # scaling does not change a_i/K; primitive cleaner
            print(f"chain {uname} n={n} A={A}",flush=True)
            ch=run_chain(A,f"{uname}-n{n}")
            print(f"  K={ch['K_including_terminal']} steps={[(s.get('a_i_exact_for_chosen_Y'),s.get('terminal_cost')) for s in ch['steps']]}",flush=True)
            chains.append(ch)
    # also interval baselines F0=[1..13] and centred interval size13, for mechanism contrast
    for label,A0 in [("POS-interval13",list(range(1,14))),("SYM-interval13",list(range(-6,7)))]:
        ch=run_chain(A0,label); chains.append(ch); print(label,"K=",ch["K_including_terminal"],flush=True)
    out={"chains":chains,"protocol":"m=ceil(|F|/3), per-step Y chosen by baselines + CP-SAT decide_k(UB-1) (all-clause or CEGIS); optimality_status recorded per step, terminal |F_last| included"}
    with open(os.path.join(base_dir,"results","chains.json"),"w") as f: json.dump(out,f,indent=2)
    print("done")

if __name__=="__main__": main()
