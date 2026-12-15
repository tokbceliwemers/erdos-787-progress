"""Test injection hypotheses for descending greedy picks B:
For non-pick a: p = largest pick >a adjacent to a (first blocker),
w=a+p, q = largest pick <= w (predecessor of w in B).
Hyp A: a -> (p,q) injective on non-picks.
Hyp B: a -> (p, successor pick of w) injective?
Hyp C: S-objects (b,a) -> (blocker(a), pred(w)) at most 2-to-1?
Report collisions on dyadic/random hosts."""
import json,os,sys,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from testUlemma import greedy_desc
from poslib4 import dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def analyze(A,label,report=False):
    A=sorted(A); S=set(A); B=greedy_desc(A); Bset=set(B)
    def pred_pick(x):
        cand=[b for b in B if b<=x]
        return max(cand) if cand else None
    def succ_pick(x):
        cand=[b for b in B if b>=x]
        return min(cand) if cand else None
    pairs={}; collA=0; examples=[]
    pairsB={}; collB=0
    for a in A:
        if a in Bset: continue
        # largest pick >a adjacent
        p=None
        for b in sorted(Bset,reverse=True):
            if b>a and (a+b) in S: p=b; break
        assert p is not None, (a,B)
        w=a+p; q=pred_pick(w); s=succ_pick(w)
        if (p,q) in pairs:
            collA+=1; examples.append(("A",(p,q),pairs[(p,q)],a))
        else: pairs[(p,q)]=a
        if (p,s) in pairsB: collB+=1
        else: pairsB[(p,s)]=a
    print(f"{label}: n={len(A)} k={len(B)} nonpicks={len(A)-len(B)} collA(pred)={collA} distinctA={len(pairs)} collB(succ)={collB} distinctB={len(pairsB)} pairs_triangular={len(B)*(len(B)+1)//2}")
    if report and examples: print(" examplesA",examples[:5])
    return collA,collB

def main():
    rng=random.Random(5); totalA=0; totalB=0; hosts=0
    for c,J in [(40,3),(64,5),(32,8),(24,5)]:
        A,lv,LJ=dyadicJ(c,J); ca,cb=analyze(A,f"dyadic{c},{J}",report=True); totalA+=ca; totalB+=cb; hosts+=1
    analyze(list(range(1,201)),"interval200")
    for trial in range(200):
        N=rng.choice([60,120,250]); dens=rng.choice([0.3,0.6,0.9])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)<20: continue
        hosts+=1
        beforeA=totalA
        ca,cb=analyze(A,f"rand{trial}") if trial<3 else (None,None)
        # compute silently for rest
        if trial>=3:
            A2=A; S=set(A2); B=greedy_desc(A2); Bset=set(B)
            def pred_pick(x,B=B):
                cand=[b for b in B if b<=x]; return max(cand) if cand else None
            seen=set(); coll=0
            for a in A2:
                if a in Bset: continue
                p=max(b for b in Bset if b>a and (a+b) in S)
                q=pred_pick(a+p)
                if (p,q) in seen: coll+=1
                seen.add((p,q))
            totalA+=coll
        else:
            totalA+=ca; totalB+=cb
    print(f"hosts~{hosts} total collisions A (partial B)={totalA}")

if __name__=="__main__": main()
