"""Generalised dyadic levels: Sj = multiples of 2^j in (E_{j-1},Ej], E0=c,
only top endpoint LJ=min(SJ)+max(SJ). Ej growth factors lambda_j sampled.
Bucket by exact n; screen lb/ub; exactify best at n=100,200,400.
This tests whether lambda<2 (tapered levels) beats lambda=2 (clean dyadicJ)."""
import json, os, sys, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import lb_ub, exact_alpha

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def gen(c, lambdas):
    A=list(range(1,c+1)); Eprev=c; levels=[list(range(1,c+1))]; Es=[c]
    for j,lam in enumerate(lambdas, start=1):
        step=2**j
        Ej=int(round(Eprev*lam/step))*step
        if Ej<=Eprev: Ej=Eprev+step
        Sj=[x for x in range(Eprev+1,Ej+1) if x%step==0]
        if not Sj: return None
        levels.append(Sj); A+=Sj; Es.append(Ej); Eprev=Ej
    SJ=levels[-1]; LJ=SJ[0]+SJ[-1]
    if LJ in A: return None
    A=sorted(set(A+[LJ]))
    return A, {"c":c,"lambdas":lambdas,"Es":Es,"level_sizes":[len(x) for x in levels],"LJ":LJ,"J":len(lambdas)}

def main():
    rng=random.Random(4242)
    targets={100,200,400}
    buckets={n:[] for n in targets}
    seen=set()
    # clean lambda=2 for many c,J (baseline dyadicJ included)
    for J in range(1,14):
        for c in range(10,300):
            r=gen(c,[2.0]*J)
            if r is None: continue
            A,p=r
            if len(A) in targets and tuple(A) not in seen:
                seen.add(tuple(A)); buckets[len(A)].append((A,p))
    # random lambdas
    for _ in range(6000):
        J=rng.randint(2,12)
        if rng.random()<0.5:
            lam=rng.choice([1.25,1.5,1.75,2.0,2.25,2.5])
            lambdas=[lam]*J
        else:
            lambdas=[rng.choice([1.25,1.5,1.75,2.0,2.25]) for _ in range(J)]
        c=rng.randint(10,320)
        r=gen(c,lambdas)
        if r is None: continue
        A,p=r
        if len(A) in targets and tuple(A) not in seen:
            seen.add(tuple(A)); buckets[len(A)].append((A,p))
    out={}
    for n in sorted(targets):
        cand=buckets[n]
        scored=[]
        for (A,p) in cand:
            lb,wit,ub,adj=lb_ub(A,trials=10,seed=31+n)
            scored.append((lb,ub,A,p))
        scored.sort(key=lambda x:(x[0],x[1]))
        print(f"\nn={n} candidates={len(scored)} best_screen_lb={scored[0][0] if scored else None}")
        for lb,ub,A,p in scored[:6]:
            print("  screen",lb,ub,p)
        fin=[]
        for lb,ub,A,p in scored[:8]:
            r=exact_alpha(A,trials=20,node_cap=1500000,cpsat_time=30)
            fin.append({"params":p,"lb_screen":lb,"ub_screen":ub,"exact_M":r["M"],"status":r["status"],"lb":r.get("lb"),"ub":r.get("ub"),"A":A,"witness":r.get("witness")})
            print("  exact?",p["lambdas"][:3],"... J",p["J"],"c",p["c"],"->",r["M"],r["status"],r.get("lb"),r.get("ub"))
        out[str(n)]={"num_candidates":len(scored),"screen_top":[{"lb":lb,"ub":ub,"params":p} for lb,ub,A,p in scored[:10]],"finalists_exact":fin}
    with open(os.path.join(ROOT,"results","dyadic_general.json"),"w") as fh:
        json.dump(out,fh,indent=1)
    print("wrote results/dyadic_general.json")

if __name__=="__main__":
    main()
