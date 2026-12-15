"""Fill-greedy (CON-07-like): start empty, repeatedly add RANDOM midpoints of a found
independent set (batch), until |Y|=m. Held-out final alpha_lb (fresh seed, 40 trials).
Compare uniform at matched seeds/sizes. alpha_lb = lower bound only."""
import random, math, json
from collections import Counter
from greedy_chain import best_independent, pool_sums, exact_alpha_cp

def fill_greedy(X,m,rng,pool,batch=15):
    poolset=set(pool); Y=set()
    while len(Y)<m:
        if Y:
            _,U=best_independent(X,sorted(Y),trials=12,rng=rng)
        else:
            U=X[:]
        cand=set()
        for a in range(len(U)):
            for b in range(a+1,len(U)):
                s=U[a]+U[b]
                if s in poolset and s not in Y: cand.add(s)
        if not cand:
            rest=[s for s in pool if s not in Y]; rng.shuffle(rest); Y.update(rest[:m-len(Y)]); break
        cand=list(cand); rng.shuffle(cand)
        Y.update(cand[:min(batch,m-len(Y))])
    return sorted(Y)

def run(N0,mode,seed=4242):
    rng=random.Random(seed); X=list(range(N0)); hist=[]; i=0; Klb=0
    while len(X)>=10 and i<25:
        n=len(X); m=max(1,round(n/3)); pool=pool_sums(X,i)
        if len(pool)<m: break
        pd=sorted(set(pool))
        Y=rng.sample(pd,m) if mode=="uniform" else fill_greedy(X,m,rng,pd)
        alb,_=best_independent(X,Y,trials=40,rng=random.Random(31337+i))
        exact=estatus=None
        if N0<=120: exact,estatus=exact_alpha_cp(X,Y,tl=60)
        hist.append({"step":i,"n":n,"alpha_lb":alb,"alpha_exact":exact,"status":estatus})
        Klb+=alb; X=sorted(set(Y)); i+=1
    return {"N0":N0,"mode":mode,"K_lb":Klb,"ratio_lb":math.log(N0)/(math.log(2*Klb)**2) if Klb else None,"history":hist}

if __name__=="__main__":
    out=[]
    for N0 in [120,500,2000,8000]:
        for mode in ["uniform","fill"]:
            print(f"=== N0={N0} {mode} ===",flush=True)
            r=run(N0,mode); print(r["K_lb"],r["ratio_lb"],r["history"],flush=True); out.append(r)
    json.dump(out,open("results/greedy_fill.json","w"),indent=1)
    print("wrote results/greedy_fill.json")
