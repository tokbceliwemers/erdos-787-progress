"""Anneal (swap moves, fixed n) maximising OPEN STEP excess_open.
Seeds: layered-single s20 (n=268, universe huge), dyadic64,5 (n=225),
interval225. Score = max excess_open; tie-break -E_final (i.e. sumc-Ck2).
Moves: remove random element, add random value in [1,U] not present,
U=max(seed) (for layered seed, also try values scaled? plain range moves
are recorded as-is; the analytic family is the positive result, this is
the tasked heuristic search at n<=400)."""
import sys, os, json, random, time, math, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cell_lib import step_stats, dyadicJ
from layered import random_S, build_sequential

def score(A):
    st=step_stats(A)
    return st["max_excess_open"], -st["E_final"], st  # lexicographic-ish via tuple compare in caller

def anneal(A0,label,seconds,seed,temp0=1.0):
    rng=random.Random(seed)
    A=sorted(set(A0)); n=len(A); U=max(A)
    cur_excess,cur_tie,cur_st=score(A)
    best_A=list(A); best=(cur_excess,cur_tie)
    print(f"[{label}] start n={n} k={cur_st['k']} excess={cur_excess} tie={cur_tie} U={U}")
    t0=time.time(); it=0; acc=0
    Aset=set(A)
    while time.time()-t0<seconds:
        it+=1
        frac=(time.time()-t0)/seconds
        temp=temp0*(1-frac)+0.01
        out=rng.choice(A)
        # new value: mix uniform in [1,U] and local perturbation of an existing element
        if rng.random()<0.5:
            inn=rng.randrange(1,U+1)
        else:
            base=rng.choice(A); inn=base+rng.randrange(-max(2,U//200), max(3,U//200)+1)
            if inn<1 or inn>U: continue
        if inn in Aset: continue
        newset=set(Aset); newset.discard(out); newset.add(inn)
        newA=sorted(newset)
        try:
            ex,tie,st=score(newA)
        except AssertionError:
            continue
        delta=(ex-cur_excess)*1000+(tie-cur_tie)
        accept = (delta>=0) or (rng.random() < math.exp(max(delta,-700)/(50*temp)))
        if accept:
            A=newA; Aset=newset; cur_excess,cur_tie=ex,tie; acc+=1
            if (ex,tie)>best:
                best=(ex,tie); best_A=list(newA)
                print(f"[{label}] it={it} t={time.time()-t0:.1f} NEW BEST excess={ex} tie={tie} k={st['k']} n={st['n']}")
    print(f"[{label}] done iters={it} accepted={acc} best={best}")
    return best_A,best,it,acc

def main():
    ap=argparse.ArgumentParser(); ap.add_argument("--seconds",type=float,default=15); ap.add_argument("--seed",type=int,default=99)
    args=ap.parse_args()
    ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    results={}
    # dyadic seed
    A1,b1,i1,a1=anneal(dyadicJ(64,5),"dyadic64,5",args.seconds,args.seed)
    results["dyadic64_5"]={"best_excess":b1[0],"best_tie":b1[1],"iters":i1,"accepted":a1,"A_best":A1}
    # layered s20 seed (n=268 <=400)
    s=20; M0=s**6; rng=random.Random(1000+s); S=random_S(s,M0,rng)
    D=sorted({u-v for u in S for v in S if u>v}); p=M0//3
    while p in set(D): p+=1
    Aseed,_=build_sequential(S,D,[[p]])
    A2,b2,i2,a2=anneal(Aseed,"layered_s20",args.seconds,args.seed+1)
    results["layered_s20"]={"best_excess":b2[0],"best_tie":b2[1],"iters":i2,"accepted":a2,"A_best":A2}
    json.dump(results,open(os.path.join(ROOT,"results","anneal_excess.json"),"w"),indent=1)
    # save best hosts if positive / improved
    for name,r in results.items():
        if r["best_excess"]>0:
            json.dump({"A":r["A_best"],"source":f"anneal {name}","best_excess":r["best_excess"]},
                      open(os.path.join(ROOT,"instances",f"anneal_best_{name}.json"),"w"),indent=1)
    print("saved results/anneal_excess.json")

if __name__=="__main__": main()
