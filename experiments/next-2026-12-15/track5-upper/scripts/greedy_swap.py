"""Swap-greedy alpha-descent: start uniform, swap in midpoints of found independent sets.
Final alpha_lb uses a DIFFERENT seed / more trials than internal search (held-out), per CON-07 lesson.
alpha_lb is a LOWER bound on alpha; K_lb lower bound on K; ratio_lb upper bound on true ratio.
Exact alpha via CP-SAT at N=120 only here (status printed).
"""
import random, math, json
from collections import Counter
from greedy_chain import best_independent, pool_sums, exact_alpha_cp

def swap_greedy(X,i,m,rng,pool,reps,rounds=25,batch=10):
    Y=set(rng.sample(pool,m))
    for r in range(rounds):
        _,U=best_independent(X,sorted(Y),trials=15,rng=rng)
        cand=set()
        for a in range(len(U)):
            for b in range(a+1,len(U)):
                s=U[a]+U[b]
                if s in reps and s not in Y: cand.add(s)
        if not cand: break
        cand=sorted(cand,key=lambda s:-reps[s])[:batch]
        # remove lowest-rep current Y elements not needed? remove random lowest half
        Ylist=sorted(Y,key=lambda s:reps[s])
        Y.difference_update(Ylist[:len(cand)])
        Y.update(cand)
    return sorted(Y)

def run(N0,mode,seed=777):
    rng=random.Random(seed)
    X=list(range(N0)); hist=[]; i=0; Klb=0
    while len(X)>=10 and i<25:
        n=len(X); m=max(1,round(n/3)); pool=pool_sums(X,i); reps=Counter(pool)
        if len(pool)<m: break
        if mode=="uniform":
            Y=rng.sample(pool,m)
        else:
            Y=swap_greedy(X,i,m,rng,pool,reps)
        # held-out final search: fresh rng seed
        rng_final=random.Random(999999+i)
        alb,_=best_independent(X,Y,trials=40,rng=rng_final)
        exact=estatus=None
        if N0<=120:
            exact,estatus=exact_alpha_cp(X,Y,tl=60)
        hist.append({"step":i,"n":n,"alpha_lb_heldout":alb,"alpha_exact":exact,"status":estatus})
        Klb+=alb; X=sorted(set(Y)); i+=1
    ratio=math.log(N0)/(math.log(2*Klb)**2) if Klb else None
    return {"N0":N0,"mode":mode,"K_lb":Klb,"ratio_lb":ratio,"history":hist}

if __name__=="__main__":
    import sys
    out=[]
    for N0 in [120,500,2000,8000]:
        for mode in ["uniform","swap"]:
            print(f"=== N0={N0} {mode} ===",flush=True)
            r=run(N0,mode); print(r["K_lb"],r["ratio_lb"],r["history"],flush=True); out.append(r)
    json.dump(out,open("results/greedy_swap.json","w"),indent=1)
    print("wrote results/greedy_swap.json")
