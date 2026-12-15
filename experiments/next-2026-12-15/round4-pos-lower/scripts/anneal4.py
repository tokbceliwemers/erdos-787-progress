"""Annealing search for o(sqrt n) positive hosts (Task 3), labelled.
Score = 10*colouringUB + greedyLB (screening). A finalist is only claimed
better than dyadic if exact_alpha (lb=ub / capped B&B / CP-SAT OPTIMAL)
or a verified clique partition proves M below the dyadic exact value at
the same n. LB-only improvements are recorded as heuristic, not proof.
"""
import json,os,sys,time,random,math
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import dyadicJ, greedy_clique_cover
from poslib import exact_alpha
from alpha_fast import build_masks, greedy_lb, coloring_ub
from search4 import layered
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def score(Aset, rng):
    A=sorted(Aset); adj=build_masks(A)
    lb,wit=greedy_lb(adj,A,rng,random_trials=8); ub=coloring_ub(adj)
    return (10*ub+lb, lb, ub, wit)

def anneal(A0, seconds=60, seed=1, Umax=None, label=""):
    rng=random.Random(seed); A=set(A0); n=len(A)
    if Umax is None: Umax=max(A)
    cur,clb,cub,_=score(A,rng); best=(cur,clb,cub,sorted(A))
    print(f"[{label}] start n={n} lb={clb} ub={cub} score={cur} max={max(A)}",flush=True)
    t0=time.time(); it=0; acc=0
    while time.time()-t0<seconds:
        it+=1; temp=max(0.5, 8.0*(1-(time.time()-t0)/seconds))
        x=rng.choice(sorted(A))
        mode=rng.random()
        if mode<0.35:
            y=x+rng.randint(-24,24)
        elif mode<0.55:
            y=rng.randint(1,Umax)
        elif mode<0.75:
            a=rng.choice(sorted(A)); b=rng.choice(sorted(A)); y=a+b
            if y>Umax*3: y=rng.randint(1,Umax)
        elif mode<0.9:
            a=rng.choice(sorted(A)); b=rng.choice(sorted(A)); y=abs(a-b) or rng.randint(1,Umax)
        else:
            y=max(A)-x
        if y<=0 or y in A or y==x: continue
        A2=set(A); A2.discard(x); A2.add(y)
        s,lb,ub,wit=score(A2,rng)
        if s<=cur or rng.random()<math.exp(-(s-cur)/temp):
            A=A2; cur,clb,cub=s,lb,ub; acc+=1
            if s<best[0]:
                best=(s,lb,ub,sorted(A))
                print(f"[{label}] it={it} newbest lb={lb} ub={ub} score={s} t={time.time()-t0:.0f}s",flush=True)
    print(f"[{label}] done its={it} acc={acc} best lb={best[1]} ub={best[2]}")
    return best

def main():
    out=[]
    cases=[]
    A,lv,LJ=dyadicJ(40,3); cases.append((A,f"dyadic c40 J3 n{len(A)}",50,11,1200))
    A2,info=layered(24,9,rho=1.8,sigma=2.0,endpoint_mode="top",residue_skip=0,seed=3)
    cases.append((A2,f"rho1.8 n{len(A2)} {info['levels_sizes']}",50,12,max(A2)*2))
    A3,lv3,LJ3=dyadicJ(64,5); cases.append((A3,f"dyadic c64 J5 n{len(A3)}",60,13, max(A3)))
    A4,lv4,LJ4=dyadicJ(32,8); cases.append((A4,f"dyadic-ish c32 J8 n{len(A4)}",40,14, max(A4)))
    for A0,label,secs,seed,U in cases:
        best=anneal(A0,seconds=secs,seed=seed,Umax=U,label=label)
        s,lb,ub,Abest=best
        # exactify best and seed
        rec={"label":label,"n":len(Abest),"screen_lb":lb,"screen_ub":ub,"max":max(Abest)}
        for tag,AA in [("seed",sorted(A0)),("annealed_best",Abest)]:
            ex=exact_alpha(AA,trials=20,node_cap=800000,cpsat_time=30)
            rec[tag]={"M":ex["M"],"status":ex["status"],"lb":ex.get("lb"),"ub":ex.get("ub")}
            print(f"  {tag}: {rec[tag]}",flush=True)
        out.append(rec)
        json.dump(out,open(os.path.join(ROOT,"results","anneal4.json"),"w"),indent=1)
        json.dump({"A":Abest,"label":label,"rec":rec},open(os.path.join(ROOT,"instances",f"anneal_best_{seed}.json"),"w"),indent=1)
    print("DONE")

if __name__=="__main__": main()
