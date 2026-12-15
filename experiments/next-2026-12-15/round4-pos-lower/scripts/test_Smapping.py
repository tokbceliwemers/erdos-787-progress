"""S-objects: pairs (b,z), b in B, z in A, b<z<2b. Map z (non-pick) to
(p=first blocker, q=pred pick of w=z+p); pick z to (z,z).
Count collisions per (p,q) cell and total distinct cells vs k^2."""
import json,os,sys,random
from collections import Counter
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from testUlemma import greedy_desc
from poslib4 import dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def analyze(A,label):
    A=sorted(A); S=set(A); B=greedy_desc(A); Bset=set(B)
    def pred(x):
        c=[b for b in B if b<=x]; return max(c) if c else None
    def pq(z):
        if z in Bset: return (z,z)
        p=max(b for b in Bset if b>z and (z+b) in S)
        return (p,pred(z+p))
    cnt=Counter(); objs=0
    for b in B:
        for z in A:
            if b<z<2*b:
                objs+=1; cnt[pq(z)]+=1
    maxcoll=max(cnt.values()) if cnt else 0
    print(f"{label}: n={len(A)} k={len(B)} Sobjects={objs} distinctcells={len(cnt)} k^2={len(B)**2} maxcoll={maxcoll} sum/k2={objs/len(B)**2:.2f}")
    return maxcoll,objs,len(cnt)

def main():
    rng=random.Random(11); worst=0
    for c,J in [(40,3),(64,5),(32,8)]:
        A,lv,LJ=dyadicJ(c,J); m,_,_=analyze(A,f"dyadic{c},{J}"); worst=max(worst,m)
    analyze(list(range(1,201)),"interval")
    for trial in range(100):
        N=rng.choice([80,200]); dens=rng.choice([0.4,0.8])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20:
            m,o,d=analyze(A,f"rand{trial}") if trial<2 else (0,0,0)
            if trial>=2:
                # silent maxcoll
                A2=A; S=set(A2); B=greedy_desc(A2); Bset=set(B)
                def pred(x,B=B):
                    c=[b for b in B if b<=x]; return max(c) if c else None
                def pq(z,Bset=Bset,S=S,pred=pred):
                    if z in Bset: return (z,z)
                    p=max(b for b in Bset if b>z and (z+b) in S); return (p,pred(z+p))
                cnt=Counter()
                for b in B:
                    for z in A2:
                        if b<z<2*b: cnt[pq(z)]+=1
                worst=max(worst,max(cnt.values()) if cnt else 0)
    print("worst maxcoll seen:",worst)

if __name__=="__main__": main()
