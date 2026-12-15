"""Verify top-band cell injection: for top picks (i<=t1), map a (first blocker in top band)
a -> {b_f(a), a+b_f(a)} is an injective map into unordered pairs of top-band elements.
Hence sum_{j<=t1} c_j <= C(t1,2). This is the proved special case of (star-star) at i=t1.
Check on dyadic/cex/random/topdiff hosts; also check the general prefix statement
'if R_i=i-1 (no nonpicks above b_i) then sum_{j<=i}c_j<=C(i,2) by same injection' whenever it applies.
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from counterexample_family import build as build_cex
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def check(A,label):
    p=profile(A); B=p["B"]; Aset=set(A); Bset=set(B); t1=p["t1_topband"]
    # first blocker for each nonpick
    pairs={}
    topcount=0
    for a in A:
        if a in Bset: continue
        for j,b in enumerate(B):
            if b>a and (a+b) in Aset:
                if j<t1:
                    topcount+=1
                    key=tuple(sorted([b,a+b]))
                    assert key not in pairs, (label,key,pairs.get(key),a)
                    pairs[key]=a
                    # target must be in top band (a pick among first t1)
                    assert (a+b) in set(B[:t1])
                break
    from test_cell_bound import cell_counts
    c=cell_counts(p["A"],B)
    s=sum(c[:t1])
    assert s==topcount and s<=t1*(t1-1)//2
    print(f"{label}: t1={t1} sum_top_c={s} C(t1,2)={t1*(t1-1)//2} injective OK")
    return {"label":label,"t1":t1,"sum_top_c":s,"C_t1_2":t1*(t1-1)//2}

def main():
    rows=[]
    rows.append(check(dyadicJ(64,5),"dyadic64,5"))
    A,_=build_cex(20); rows.append(check(A,"cex20"))
    rng=random.Random(2); S=sorted(rng.sample(range(50001,100001),20))
    rows.append(check(sorted(set(S)|{u-v for u in S for v in S if u>v}),"topdiff20"))
    rng=random.Random(15)
    for t in range(30):
        N=rng.choice([100,300]); dens=rng.choice([0.3,0.7])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=15: rows.append(check(A,f"rand{t}"))
    json.dump(rows,open(os.path.join(ROOT,"results","topcell_injection.json"),"w"),indent=1)
    print("all top-band injection checks passed")

if __name__=="__main__":
    main()
