"""Inspect M1=(f(a),final(a)) collisions in dyadic64,5: which (f,final) pairs collide, a values, chains."""
import os, sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ

def main():
    A=dyadicJ(64,5); p=profile(A); B=p["B"]; Aset=set(A); Bset=set(B)
    idx={b:i+1 for i,b in enumerate(B)}
    def fb(a):
        for j,b in enumerate(B):
            if b>a and (a+b) in Aset: return j+1
    def chain(a):
        seq=[a]; cur=a
        while cur not in Bset:
            f=fb(cur); cur=cur+B[f-1]; seq.append(cur)
        return seq
    groups=defaultdict(list)
    for a in A:
        if a in Bset: continue
        f=fb(a); seq=chain(a); fin=idx[seq[-1]]
        groups[(f,fin)].append((a,seq))
    coll={k:v for k,v in groups.items() if len(v)>1}
    print("num pairs used",len(groups),"sumc",sum(len(v) for v in groups.values()),"C(k,2)",len(B)*(len(B)-1)//2)
    for k in sorted(coll, key=lambda kk:-len(coll[kk]))[:12]:
        v=coll[k]
        print(f"pair (f={k[0]} b_f={B[k[0]-1]}, final={k[1]} b={B[k[1]-1]}) count={len(v)}")
        for a,seq in v[:8]:
            print("   a=",a,"chain",seq)
    # also M2 collisions
    groups2=defaultdict(list)
    for a in A:
        if a in Bset: continue
        f=fb(a); a1=a+B[f-1]; f1=idx[a1] if a1 in Bset else fb(a1)
        groups2[(f,f1)].append(a)
    coll2={k:v for k,v in groups2.items() if len(v)>1}
    print("M2 pairs used",len(groups2),"colliding pairs",len(coll2),"max",max(len(v) for v in groups2.values()))

if __name__=="__main__":
    main()
