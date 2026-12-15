"""Anneal maximising corrected-potential excess:  max_i (sum_{j<=i}c_j - C(i,2))  [objective 'sumc']
or per-index excess c_i-(2i-2) [objective 'cell'], over positive hosts (set-greedy).
Seeds: dyadic / topdiff (generated) / cex file. Moves: swap-out/in, add/delete.
Saves best to instances/anneal_cell_best_<tag>.json and results/anneal_cell_<tag>.json."""
import argparse, json, math, os, random, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def scores(A, objective):
    A=sorted(A); Sset=set(A); B=[]
    for x in reversed(A):
        if any((x+b) in Sset for b in B): continue
        B.append(x)
    k=len(B)
    if k<2: return -1e18, {"k":k,"n":len(A)}
    Bset=set(B); c=[0]*k; fb={}
    for a in A:
        if a in Bset: continue
        for j,b in enumerate(B):
            if b>a and (a+b) in Sset: c[j]+=1; fb[a]=j; break
    s=0; best=-10**18; arg=None; bestcell=-10**18; argc=None
    for idx in range(k):
        im=idx+1; s+=c[idx]
        if im>=2:
            e=s-im*(im-1)//2
            if e>best: best=e; arg=im
            ec=c[idx]-(2*im-2)
            if ec>bestcell: bestcell=ec; argc=im
    fin_exc=sum(c)-k*(k-1)//2
    if objective=="sumc": sc=best+0.001*bestcell
    elif objective=="final": sc=fin_exc+0.001*best+0.0001*bestcell
    else: sc=bestcell+0.001*best
    return sc, {"k":k,"n":len(A),"max_sumc_excess_C":best,"arg":arg,"max_cell_excess_2i":bestcell,"argc":argc,"sumc":sum(c),"final_excess_C":fin_exc}

def load(name):
    if name.startswith("dyadic"):
        _,cj=name.split(":"); c,J=cj.split(","); return dyadicJ(int(c),int(J))
    if name.startswith("topdiff"):
        _,p=name.split(":"); t,M,seed=p.split(","); rng=random.Random(int(seed))
        S=sorted(rng.sample(range(int(M)+1,2*int(M)+1),int(t)))
        return sorted(set(S)|{u-v for u in S for v in S if u>v})
    if name.startswith("file:"):
        return json.load(open(name[5:]))["A"]
    raise ValueError(name)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--seed-host",required=True); ap.add_argument("--objective",default="sumc")
    ap.add_argument("--seconds",type=float,default=45); ap.add_argument("--rng-seed",type=int,default=1)
    ap.add_argument("--tag",required=True); ap.add_argument("--Umax",type=int,default=20000)
    ap.add_argument("--n-max",type=int,default=400); ap.add_argument("--temp0",type=float,default=1.0)
    args=ap.parse_args()
    rng=random.Random(args.rng_seed); A=set(load(args.seed_host))
    Umax=args.Umax
    # if seed max > Umax, extend universe to cover seed scale (local moves still apply)
    if A: Umax=max(Umax, max(A))
    cur_sc,cur_info=scores(sorted(A),args.objective)
    best_sc,best_info,best_A=cur_sc,dict(cur_info),sorted(A)
    print(f"start {args.tag} obj={args.objective} n={len(A)} score={cur_sc:.4f} {cur_info}",flush=True)
    out=os.path.join(ROOT,"instances",f"anneal_cell_best_{args.tag}.json")
    def save():
        json.dump({"A":best_A,"objective":args.objective,"seed_host":args.seed_host,"score":best_sc,"info":best_info,"rng_seed":args.rng_seed},open(out,"w"),indent=1)
    save(); t0=time.time(); it=0; acc=0
    while time.time()-t0<args.seconds:
        it+=1; frac=(time.time()-t0)/args.seconds; temp=args.temp0*(1-frac)+0.01
        A2=set(A); move=rng.random()
        if move<0.06 and len(A2)<args.n_max:
            for _ in range(20):
                y=rng.randint(1,Umax)
                if y not in A2: break
            A2.add(y)
        elif move<0.12 and len(A2)>20:
            A2.discard(rng.choice(sorted(A2)))
        else:
            x=rng.choice(sorted(A2))
            y=max(1,x+rng.randint(-500,500)) if rng.random()<0.5 else rng.randint(1,Umax)
            if y in A2 or y==x: continue
            A2.discard(x); A2.add(y)
        sc,info=scores(sorted(A2),args.objective); d=sc-cur_sc
        if d>=0 or rng.random()<math.exp(d/max(temp,1e-9)):
            A=A2; cur_sc=sc; acc+=1
            if sc>best_sc:
                best_sc,best_info,best_A=sc,dict(info),sorted(A2); save()
                print(f"{time.time()-t0:.1f}s it={it} NEWBEST score={sc:.3f} sumcExc={info['max_sumc_excess_C']}@{info['arg']} cellExc={info['max_cell_excess_2i']}@{info['argc']} n={info['n']} k={info['k']} sumc={info['sumc']}",flush=True)
    print(f"DONE {args.tag} iters={it} acc={acc} best={best_sc:.4f} {best_info}")
    save()
    json.dump({"tag":args.tag,"objective":args.objective,"seed_host":args.seed_host,"rng_seed":args.rng_seed,
               "seconds":args.seconds,"iters":it,"accepted":acc,"best_score":best_sc,"best_info":best_info,
               "best_instance":f"instances/anneal_cell_best_{args.tag}.json"},
              open(os.path.join(ROOT,"results",f"anneal_cell_{args.tag}.json"),"w"),indent=1)

if __name__=="__main__":
    main()
