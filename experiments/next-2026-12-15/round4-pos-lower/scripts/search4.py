"""Task 3 counterexample search: families + annealing, labelled.
Screening: greedy LB (lower bound on alpha) + complement-colouring UB
(upper bound on alpha, = clique-cover heuristic). Finalists exactified.
A candidate only refutes dyadic if its VERIFIED clique partition (UB cert)
or exact alpha beats dyadic exact M at same n; LB-screening alone proves nothing.
"""
import json,os,sys,time,random,math
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import dyadicJ, greedy_clique_cover
from poslib import exact_alpha, lb_ub, is_independent, check_clique_blocks
from alpha_fast import build_masks, greedy_lb, coloring_ub
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def screen(A, trials=14, seed=42):
    A=sorted(set(A)); adj=build_masks(A); rng=random.Random(seed+len(A))
    lb,wit=greedy_lb(adj,A,rng,random_trials=trials); ub=coloring_ub(adj)
    return lb,ub

def layered(c,J,rho=2.0,sigma=2.0,d0=1,core_step=1,endpoint_mode="top",density=1.0,seed=1,residue_skip=0):
    """Layers: core [1..c] step core_step. Level k>=1 interval (E_{k-1},E_k],
    E_k=round(rho^k*c), step d_k = round(d0*sigma^k) (at least1), all multiples.
    density<1: random subset of each level (seeded). residue_skip: skip one residue class mod 2*step in upper half (rho<2 fix attempt).
    endpoint_mode: top | perlevel | none | top2"""
    rng=random.Random(seed)
    A=list(range(1,c+1,core_step)); levels=[list(A)]; Eprev=c; endpoints=[]
    for k in range(1,J+1):
        Ek=int(round((rho**k)*c))
        if Ek<=Eprev: Ek=Eprev+int(round(c*(rho-1)))
        step=max(1,int(round(d0*(sigma**k))))
        lev=[x for x in range(Eprev+1,Ek+1) if x%step==0]
        if residue_skip and k>=1:
            # drop elements in upper half whose residue mod 2*step == step (the mod-4 obstruction class)
            lev=[x for x in lev if not (x>(Eprev+Ek)//2 and x%(2*step)==step)]
        if density<1.0:
            lev=[x for x in lev if rng.random()<density]
            lev=sorted(lev)
        levels.append(lev); A+=lev; Eprev=Ek
        if endpoint_mode=="perlevel" and lev:
            L=lev[0]+lev[-1]; endpoints.append(L)
            if L not in A: A.append(L)
    if endpoint_mode in ("top","top2") and levels[-1]:
        SJ=levels[-1]; L=SJ[0]+SJ[-1]; endpoints.append(L)
        if L not in A: A.append(L)
        if endpoint_mode=="top2":
            L2=SJ[0]+SJ[-2] if len(SJ)>=2 else L+2
            if L2 not in A: A.append(L2)
    return sorted(set(A)), {"c":c,"J":J,"rho":rho,"sigma":sigma,"levels_sizes":[len(l) for l in levels],"endpoints":endpoints,"max":max(A)}

def geometric_layers(sizes, width0, step0=1, seed=1, endpoint=True):
    """Intervals doubling, layer k size sizes[k], AP step = width_k//size approx."""
    rng=random.Random(seed); A=[]; lev_sizes=[]; W=width0; lo=0
    levels=[]
    for k,s in enumerate(sizes):
        width=W*(2**k)
        if s<=0: levels.append([]); continue
        step=max(1,width//max(1,s))
        offset=rng.randrange(step) if step>1 else 0
        lev=[x for x in range(lo+1, lo+width+1) if x%step==offset%step]
        # adjust size by trimming/adding random in interval
        if len(lev)>s: lev=sorted(rng.sample(lev,s))
        levels.append(sorted(lev)); A+=lev; lo+=width
    if endpoint and levels and levels[-1]:
        L=levels[-1][0]+levels[-1][-1]
        if L not in A: A.append(L)
    return sorted(set(A)), {"sizes":sizes,"width0":width0,"level_sizes":[len(l) for l in levels]}

def dyadic_best_at(ntarget):
    best=None
    for J in range(1,13):
        # n=c(1+J/2)+1 approx
        c=int(round((ntarget-1)/(1+J/2)))
        for cc in range(max(4,c-6),c+7):
            if cc%2: continue
            A,lv,LJ=dyadicJ(cc,J)
            if best is None or abs(len(A)-ntarget)<abs(best[0]-ntarget): best=(len(A),cc,J)
    return best

def main():
    rng=random.Random(20261215)
    candidates=[]  # (ub, lb, n, desc, A)
    def consider(A,desc):
        if len(A)<20: return
        lb,ub=screen(A)
        candidates.append({"lb":lb,"ub":ub,"n":len(A),"desc":desc,"A":A})
        print(f"  n={len(A)} lb={lb} ub={ub} {desc}",flush=True)
    print("=== dyadic reference exact-ish (screen) ===")
    for ntarget in [100,200,400]:
        nn,c,J=dyadic_best_at(ntarget); A,lv,LJ=dyadicJ(c,J)
        lb,ub=screen(A); print(f"dyadic target{ntarget}: n={len(A)} c={c} J={J} lb={lb} ub={ub} Mformula~{c//4+J+2 if c%4==0 else '?'}")
        candidates.append({"lb":lb,"ub":ub,"n":len(A),"desc":f"dyadic c={c} J={J}","A":A})
    print("\n=== layered rho/sigma sweep ===")
    for rho in [1.4142,1.6,1.8,2.0,2.5,3.0]:
        for sigma in [1.5,2.0,2.5,3.0]:
            for J in [3,5,7,9]:
                for c in [24,40,64]:
                    for rs in [0,1]:
                        A,info=layered(c,J,rho=rho,sigma=sigma,endpoint_mode="top",residue_skip=rs,seed=3)
                        if 80<=len(A)<=450:
                            consider(A,f"layered rho={rho} sigma={sigma} J={J} c={c} resskip={rs} sizes={info['levels_sizes']}")
    print("\n=== geometric layer sizes (ratio upward) ===")
    for ratio in [0.5,0.7,0.85,1.0,1.2,1.5]:
        for J in [5,8,11,14]:
            for s0 in [40,80]:
                sizes=[max(2,int(round(s0*(ratio**k)))) for k in range(J)]
                width0=max(s0*2,64)
                A,info=geometric_layers(sizes,width0,seed=5)
                if 80<=len(A)<=450: consider(A,f"geom ratio={ratio} J={J} s0={s0} sizes={sizes[:5]}...")
    print("\n=== random densities layered ===")
    for trial in range(60):
        rho=rng.choice([1.6,1.8,2.0,2.2]); sigma=2.0; J=rng.choice([4,6,8,10]); c=rng.choice([24,32,48,64])
        dens=rng.choice([0.3,0.5,0.7,1.0])
        A,info=layered(c,J,rho=rho,sigma=sigma,endpoint_mode=rng.choice(["top","perlevel","top2"]),density=dens,seed=rng.randrange(10**6))
        if 80<=len(A)<=450: consider(A,f"randlayer rho={rho} J={J} c={c} dens={dens} ep={info['endpoints']}")
    print("\n=== multi-endpoint dyadic (perlevel) ===")
    for J in [2,3,4,5,6,8]:
        for c in [24,32,48,64,80]:
            A,info=layered(c,J,rho=2.0,sigma=2.0,endpoint_mode="perlevel")
            if 80<=len(A)<=450: consider(A,f"dyadic-perlevel J={J} c={c}")
    # sort by ub/n and by ub at n near targets
    candidates_sorted=sorted(candidates,key=lambda r:(r["ub"]/math.sqrt(r["n"]), r["ub"]))
    print("\n=== best by ub/sqrt(n) (screening only) ===")
    for r in candidates_sorted[:25]:
        print(f" ub/sqrt={r['ub']/math.sqrt(r['n']):.2f} n={r['n']} lb={r['lb']} ub={r['ub']} {r['desc']}")
    # exactify finalists: per n-window best ub
    finalists=[]
    for lo,hi in [(90,110),(180,220),(360,440),(80,450)]:
        pool=[r for r in candidates if lo<=r["n"]<=hi]
        pool=sorted(pool,key=lambda r:r["ub"])[:4]
        finalists+=pool
    seen=set(); exact_out=[]
    print("\n=== exactify finalists ===")
    for r in finalists:
        key=(r["n"],tuple(r["A"][:5]))
        if key in seen: continue
        seen.add(key)
        t0=time.time(); ex=exact_alpha(r["A"],trials=20,node_cap=600000,cpsat_time=25)
        rec={"n":r["n"],"desc":r["desc"],"screen_lb":r["lb"],"screen_ub":r["ub"],"exact_M":ex["M"],"status":ex["status"],"lb":ex.get("lb"),"ub":ex.get("ub"),"time":round(time.time()-t0,1)}
        exact_out.append(rec); print(rec,flush=True)
        if ex["M"] is not None:
            json.dump({"A":r["A"],"desc":r["desc"],"exact_M":ex["M"],"status":ex["status"],"witness":ex.get("witness")},
                      open(os.path.join(ROOT,"instances",f"finalist_n{r['n']}_{len(exact_out)}.json"),"w"),indent=1)
    json.dump({"screen_best":[{"n":r["n"],"lb":r["lb"],"ub":r["ub"],"desc":r["desc"]} for r in candidates_sorted[:60]],
               "exact_finalists":exact_out,"n_screened":len(candidates)},
              open(os.path.join(ROOT,"results","search4_families.json"),"w"),indent=1)
    print(f"screened={len(candidates)} exactified={len(exact_out)}")

if __name__=="__main__": main()
