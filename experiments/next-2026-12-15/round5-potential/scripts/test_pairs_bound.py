"""Test sumc <= C(i,2) hypothesis + chain-pair collision multiplicities.

Mappings for nonpick a (1-based indices):
 M1 (f(a), final_pick(a))   final = iterate succ until pick
 M2 (f(a), f(a1)) where a1=a+b_f(a); if a1 is pick, f(a1):=index(a1)
 M3 (f(a1) or index(a1), final)
Report max multiplicity over all a in host.
Also top-difference family: S random t-subset of (M,2M], A=S union positive differences.
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from counterexample_family import build as build_cex
from test_cell_bound import cell_counts
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_set(A):
    A=sorted(A); S=set(A); B=[]
    for x in reversed(A):
        if any((x+b) in S for b in B): continue
        B.append(x)
    return B

def analyse(A,label):
    A=sorted(A); B=greedy_set(A); Aset=set(A); Bset=set(B); k=len(B)
    p={"A":A,"B":B,"n":len(A),"k":k}
    idx_of={b:i+1 for i,b in enumerate(B)}
    def fb(a):
        for j,b in enumerate(B):
            if b>a and (a+b) in Aset: return j+1
        return None
    def succ(a):
        f=fb(a); assert f is not None
        return a+B[f-1], f
    def final(a):
        cur=a; steps=0
        while cur not in Bset:
            cur,_=succ(cur); steps+=1
            if steps>10000: break
        return idx_of[cur]
    from collections import Counter
    m1=Counter(); m2=Counter(); m3=Counter()
    for a in p["A"]:
        if a in Bset: continue
        f=fb(a); a1=a+B[f-1]
        fin=final(a)
        f_a1 = idx_of[a1] if a1 in Bset else fb(a1)
        m1[(f,fin)]+=1; m2[(f,f_a1)]+=1; m3[(f_a1,fin)]+=1
    # sumc vs C(i,2)
    c=cell_counts(p["A"],B); s=0; worst=-10**9; worsti=None
    for idx in range(k):
        im=idx+1; s+=c[idx]
        exc=s-im*(im-1)//2
        if exc>worst: worst=exc; worsti=im
    print(f"{label}: n={p['n']} k={k} sumc-C(k,2)={sum(c)-k*(k-1)//2} worst_prefix_exc={worst}@{worsti} "
          f"maxmult M1={max(m1.values()) if m1 else 0} M2={max(m2.values()) if m2 else 0} M3={max(m3.values()) if m3 else 0}")
    return {"label":label,"n":p["n"],"k":k,"sumc_minus_Ck2":sum(c)-k*(k-1)//2,"worst_prefix_C":worst,"worsti":worsti,
            "maxmult_M1":max(m1.values()) if m1 else 0,"maxmult_M2":max(m2.values()) if m2 else 0,"maxmult_M3":max(m3.values()) if m3 else 0}

def topdiff(t,M,seed):
    rng=random.Random(seed)
    S=sorted(rng.sample(range(M+1,2*M+1),t))
    D={u-v for u in S for v in S if u>v}
    return sorted(set(S)|D)

def main():
    rows=[]
    for t,M,seed in [(20,50000,1),(40,200000,2),(60,1000000,3)]:
        rows.append(analyse(topdiff(t,M,seed),f"topdiff t{t}"))
    for a in [16,20]:
        A,_=build_cex(a); rows.append(analyse(A,f"cex{a}"))
    rows.append(analyse(dyadicJ(64,5),"dyadic64,5"))
    rows.append(analyse(list(range(1,201)),"interval200"))
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    rows.append(analyse(json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))["A"],"hillU"))
    rng=random.Random(7)
    for t in range(100):
        N=rng.choice([100,300]); dens=rng.choice([0.3,0.6,0.9])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20: rows.append(analyse(A,f"rand{t}"))
    json.dump(rows,open(os.path.join(ROOT,"results","pairs_bound_test.json"),"w"),indent=1)

if __name__=="__main__":
    main()
