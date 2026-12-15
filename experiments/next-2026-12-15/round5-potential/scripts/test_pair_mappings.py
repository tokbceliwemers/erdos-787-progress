"""Search over candidate pair mappings a -> (feat1,feat2) for injectivity (mult 1).

Features (1-based pick indices) per nonpick a:
 f0=f(a); a1=a+b_f0; f1 = idx(a1) if pick else f(a1); a2=a1+b_{f1} if a1 nonpick else a1; f2 similarly for a2
 fin=final pick index; L=chain length (#edges to pick)
 pred1=idx of largest pick <=a1;  succ_a=#picks>a (idx of smallest pick >a); pred_a=succ_a+1 if exists else k+1 sentinel
Test ordered pairs (x,y) x!=y from feature set; report max multiplicity on each host.
Hosts: dyadic64,5  cex a16  hillU  interval200  topdiff t30 (set greedy)
"""
import json, os, random, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import dyadicJ
from counterexample_family import build as build_cex
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_set(A):
    A=sorted(A); S=set(A); B=[]
    for x in reversed(A):
        if any((x+b) in S for b in B): continue
        B.append(x)
    return B

def features(A,B):
    Aset=set(A); Bset=set(B); idx={b:i+1 for i,b in enumerate(B)}; k=len(B)
    def fb(a):
        for j,b in enumerate(B):
            if b>a and (a+b) in Aset: return j+1
        return None
    def step(cur):
        if cur in Bset: return cur, idx[cur]
        f=fb(cur); return cur+B[f-1], f
    out=[]
    for a in A:
        if a in Bset: continue
        f0=fb(a); a1=a+B[f0-1]
        f1=idx[a1] if a1 in Bset else fb(a1)
        a2=a1 if a1 in Bset else a1+B[f1-1]
        f2=idx[a2] if a2 in Bset else fb(a2)
        # final + length
        cur=a; L=0
        while cur not in Bset:
            cur,_=step(cur); L+=1
        fin=idx[cur]
        # pred1: largest pick <=a1
        pred1=None
        for j,b in enumerate(B):
            if b<=a1: pred1=j+1; break
        succ_a=sum(1 for b in B if b>a)
        pred_a=succ_a+1 if succ_a<k else k+1
        out.append({"a":a,"f0":f0,"f1":f1,"f2":f2,"fin":fin,"L":L,"pred1":pred1,"succ_a":succ_a,"pred_a":pred_a})
    return out

def main():
    hosts={}
    hosts["dyadic64,5"]=dyadicJ(64,5)
    A,_=build_cex(16); hosts["cex16"]=A
    hosts["interval200"]=list(range(1,201))
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    hosts["hillU"]=json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))["A"]
    rng=random.Random(3); S=sorted(rng.sample(range(100001,200001),30))
    hosts["topdiff30"]=sorted(set(S)|{u-v for u in S for v in S if u>v})
    featnames=["f0","f1","f2","fin","pred1","succ_a","pred_a"]
    results={}
    for label,A in hosts.items():
        B=greedy_set(A); feats=features(A,B)
        print(f"== {label} n={len(A)} k={len(B)} nonpicks={len(feats)}")
        best=[]
        for x in featnames:
            for y in featnames:
                if x==y: continue
                cnt=Counter((f[x],f[y]) for f in feats)
                mx=max(cnt.values()) if cnt else 0
                used=len(cnt)
                best.append((mx,-used,x,y,used))
        best.sort()
        for mx,negused,x,y,used in best[:6]:
            print(f"   ({x},{y}) maxmult={mx} distinct_pairs={used} (of {len(feats)})")
        results[label]=[{"pair":[x,y],"maxmult":mx,"distinct":used} for mx,negused,x,y,used in best[:6]]
    json.dump(results,open(os.path.join(ROOT,"results","pair_mappings_test.json"),"w"),indent=1)

if __name__=="__main__":
    main()
