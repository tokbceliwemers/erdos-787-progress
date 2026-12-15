"""Unstructured swap annealing seeded by dyadicJ / baseline OSC.
Score for proposals = greedy LB (valid lower bound on M(A); minimising LB is
HEURISTIC and can underestimate true M). Any claimed improvement is rechecked
with exact_alpha (lb=ub / cappedBB / CP-SAT) and only EXACT results are
reported as beats. Universes: [1..U] with U as labelled per case."""
import json, os, sys, time, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import lb_ub, exact_alpha
from dyadicJ import dyadicJ_certificate

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def seed_A(n_target, kind):
    # find dyadicJ (c,J) with n close below target, then pad core by +1s? simpler:
    # use dyadic_general best known via clean params hitting near n, adjust by
    # adding/removing largest core elements is messy; instead caller uses
    # exact-n seeds from dyadic_general results.
    raise NotImplementedError

def anneal(A0, U, iters, seed, T0=1.5):
    rng=random.Random(seed)
    A=sorted(A0); n=len(A)
    def score(X):
        lb,wit,ub,adj=lb_ub(X,trials=8,seed=1234+len(X))
        return lb,ub
    cur_lb,cur_ub=score(A); best=(cur_lb,cur_ub,list(A))
    print(f"  start lb={cur_lb} ub={cur_ub} max={A[-1]} U={U}")
    S=set(A)
    for it in range(iters):
        T=T0*(1-it/iters)+0.05
        # swap: remove random element, add random in [1..U] not present
        out=rng.choice(A); inn=rng.randint(1,U)
        if inn in S: continue
        X=sorted((S-{out})|{inn})
        lb,ub=score(X)
        # lexicographic-ish scalar: lb primary, ub secondary
        delta=(lb-cur_lb)*3+(ub-cur_ub)
        if delta<=0 or rng.random()<math.exp(-delta/max(T,1e-9)):
            A=X; S=set(A); cur_lb,cur_ub=lb,ub
            if (lb,ub)<(best[0],best[1]):
                best=(lb,ub,list(A)); print(f"  it{it} newbest lb={lb} ub={ub} out={out} in={inn}")
        if it%500==0:
            print(f"  it{it} cur lb={cur_lb} ub={cur_ub} best lb={best[0]} ub={best[1]}")
    return best

def main():
    # seeds: exact-n dyadicJ-ish from dyadic_general.json best finalists (hardcode params there)
    cases=[]
    # n=100 dyadic J3 c39 lambdas2: rebuild via dyadic_general gen logic inline
    def gen(c,J):
        A=list(range(1,c+1)); Eprev=c; SJ=None
        for j in range(1,J+1):
            step=2**j; Ej=int(round(2**j*c/step))*step
            if Ej<=Eprev: Ej=Eprev+step
            first=((Eprev//step)+1)*step; SJ=list(range(first,Ej+1,step)); A+=SJ; Eprev=Ej
        LJ=SJ[0]+SJ[-1]; return sorted(set(A+[LJ]))
    cases.append((100, gen(39,3), 500, "dyadicJ3_c39"))
    cases.append((200, gen(39,8), 2000, "dyadicJ8_c39"))
    cases.append((64, gen(31,2), 200, "dyadic2_c31"))
    out=[]
    for (n,A0,U,label) in cases:
        print(f"\ncase n={n} {label} |A0|={len(A0)} max={A0[-1]} U={U} (U={U/n:.1f}n)")
        t0=time.time()
        lb,ub,A1=anneal(A0,U,iters=1500,seed=777+n)
        r0=exact_alpha(A0,trials=16,node_cap=1200000,cpsat_time=20)
        r1=exact_alpha(A1,trials=20,node_cap=1200000,cpsat_time=30)
        rec={"n":n,"label":label,"U":U,"seed_exact_M":r0["M"],"seed_status":r0["status"],
             "anneal_best_lb":lb,"anneal_best_ub":ub,"anneal_exact_M":r1["M"],"anneal_status":r1["status"],
             "anneal_A":A1,"time_s":round(time.time()-t0,1)}
        out.append(rec)
        print(f"  seed exact={r0['M']} ({r0['status']}) anneal exact={r1['M']} ({r1['status']}) lb={r1.get('lb')} ub={r1.get('ub')}")
    with open(os.path.join(ROOT,"results","anneal.json"),"w") as fh: json.dump(out,fh,indent=1)

if __name__=="__main__":
    main()
