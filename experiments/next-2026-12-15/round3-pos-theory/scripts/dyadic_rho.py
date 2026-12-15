"""Dyadic levels with growth rho<2: Ej = round(rho^j c to multiple of 2^j),
Sj = multiples of 2^j in (E_{j-1},Ej], stop when a_J=Ej/2^J <= Kstop.
Certificate partition:
 levels 0..J-2: 4 subclasses mod 2^{j+2} (cliques if E_{j+2}>=2Ej, checked)
 level J-1: mod 2^{J+1} subclasses split at EJ/2 (low blocks cliques checked,
             high elements singleton blocks)
 level J: LJ-complementary pairs; {LJ}
UB = #blocks (valid if clique checks pass). LB = greedy witness (heuristic LB).
"""
import json, os, sys, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import check_clique_blocks, is_independent, lb_ub

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def build(c, rho, Kstop=48):
    levels=[list(range(1,c+1))]; Es=[c]; Eprev=c
    j=0
    while True:
        j+=1; step=2**j
        Ej=int(round((rho**j)*c/step))*step
        if Ej<=Eprev: Ej=Eprev+step
        first=((Eprev//step)+1)*step
        Sj=list(range(first,Ej+1,step))
        if not Sj: break
        levels.append(Sj); Es.append(Ej); Eprev=Ej
        if Ej/step <= Kstop: break
        if j>60: break
    J=len(levels)-1
    SJ=levels[J]; LJ=SJ[0]+SJ[-1]
    A=sorted(set(sum(levels,[])+[LJ]))
    return A,levels,Es,LJ,J

def certificate(c,rho,Kstop=48):
    A,levels,Es,LJ,J=build(c,rho,Kstop)
    blocks=[]
    for j in range(J-1):  # levels 0..J-2 (if J>=2)
        mod=2**(j+2); classes={}
        for x in levels[j]: classes.setdefault(x%mod,[]).append(x)
        for r in sorted(classes): blocks.append(classes[r])
    # level J-1
    if J>=1:
        lev=levels[J-1]; EJ=Es[J]; mod=2**(J+1); classes={}
        for x in lev: classes.setdefault(x%mod,[]).append(x)
        for r in sorted(classes):
            low=[x for x in classes[r] if 2*x<=EJ]
            high=[x for x in classes[r] if 2*x>EJ]
            if low: blocks.append(low)
            for x in high: blocks.append([x])
    # top level pairs
    SJ=levels[J]; used=set()
    for x in SJ:
        if x in used: continue
        y=LJ-x
        if y in SJ and y!=x and y not in used:
            blocks.append(sorted([x,y])); used.add(x); used.add(y)
        else:
            blocks.append([x]); used.add(x)
    blocks.append([LJ])
    ok=check_clique_blocks(A,blocks)
    return A,levels,Es,LJ,J,blocks,ok

def main():
    out=[]
    cases=[]
    for rho in [math.sqrt(2),1.5,1.75]:
        for c in [256,512,1024,2048]:
            cases.append((c,rho))
    for (c,rho) in cases:
        t0=time.time()
        A,levels,Es,LJ,J,blocks,ok=certificate(c,rho)
        n=len(A)
        # greedy LB only if n<=4000 (O(n^2) masks)
        lb=None; wit=None
        if n<=4000:
            from alpha_fast import build_masks, greedy_lb
            import random as _r
            adj=build_masks(A)
            lb,wit=greedy_lb(adj,A,_r.Random(5),random_trials=6)
            ubc=None
        rec={"c":c,"rho":rho,"J":J,"n":n,"Es_last":Es[-1],"LJ":LJ,
             "level_sizes":[len(x) for x in levels],
             "partition_blocks":len(blocks),"clique_ok":ok,
             "ub_ratio":round(len(blocks)/n,4) if ok else None,
             "greedy_lb":lb,"greedy_ub_coloring":(ubc if n<=4000 else None),
             "time_s":round(time.time()-t0,1)}
        out.append(rec)
        print(f"rho={rho:.3f} c={c} J={J} n={n} blocksUB={len(blocks)} clique_ok={ok} greedy_lb={lb} coloring_ub={ubc if n<=4000 else '-'} ratioUB={rec['ub_ratio']} time={rec['time_s']}s levels={rec['level_sizes']}")
    with open(os.path.join(ROOT,"results","dyadic_rho.json"),"w") as fh:
        json.dump(out,fh,indent=1)

if __name__=="__main__":
    main()
