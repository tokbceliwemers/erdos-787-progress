"""Test per-index and cumulative bounds for first-blocker cell counts c_i.

c_i = #{a nonpick: first blocker is b_i}
Candidates:
 (cell-index)  c_i <= 2i-2 ?   c_i <= i-1 ?  (i 1-based)
 (cell-sum)    sum_{j<=i} c_j <= i(i-1) ?  <= 2i(i-1) ?
 (T)           T_i = sum_{j<=i}c_j + R_i <= i(i-1) ? <= 2i(i-1) ? [star-c]
 (R-quad)      R_i <= i(i-1) ?  R_i <= 2i(i-1) ?
Hosts: cex family, dyadic, interval, hillU, random200, plus saved R4 instances.
"""
import json, os, random, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from counterexample_family import build as build_cex
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def cell_counts(A, B):
    S=set(A); Bset=set(B); c=[0]*len(B)
    for a in A:
        if a in Bset: continue
        for j,b in enumerate(B):
            if b>a and (a+b) in S:
                c[j]+=1; break
    return c

def check(A,label,agg):
    p=profile(A); B=p["B"]; k=p["k"]
    if k<2: return
    c=cell_counts(p["A"],B)
    s=0
    for idx in range(k):
        im=idx+1; s+=c[idx]
        if im>=2:
            agg["c_le_2i_2_excess"]=max(agg["c_le_2i_2_excess"], c[idx]-(2*im-2))
            agg["c_le_i_1_excess"]=max(agg["c_le_i_1_excess"], c[idx]-(im-1))
            agg["sumc_le_i_i1_excess"]=max(agg["sumc_le_i_i1_excess"], s-im*(im-1))
            agg["sumc_le_2i_i1_excess"]=max(agg["sumc_le_2i_i1_excess"], s-2*im*(im-1))
            T=s+p["R"][idx]
            agg["T_le_i_i1_excess"]=max(agg["T_le_i_i1_excess"], T-im*(im-1))
            agg["T_le_2i_i1_excess"]=max(agg["T_le_2i_i1_excess"], T-2*im*(im-1))
            agg["T_ratio"]=max(agg["T_ratio"], T/(im*(im-1)))
            agg["R_le_i_i1_excess"]=max(agg["R_le_i_i1_excess"], p["R"][idx]-im*(im-1))
            agg["R_ratio"]=max(agg["R_ratio"], p["R"][idx]/(im*(im-1)))
            agg["c_ratio_2i"]=max(agg["c_ratio_2i"], c[idx]/(2*im-2) if im>1 else 0)
            if c[idx]-(2*im-2)>0:
                agg["violations"].append({"label":label,"i":im,"c":c[idx],"bound":2*im-2})
    agg["hosts"]+=1

def main():
    agg={"hosts":0,"c_le_2i_2_excess":-10**9,"c_le_i_1_excess":-10**9,"sumc_le_i_i1_excess":-10**9,
         "sumc_le_2i_i1_excess":-10**9,"T_le_i_i1_excess":-10**9,"T_le_2i_i1_excess":-10**9,
         "R_le_i_i1_excess":-10**9,"T_ratio":0,"R_ratio":0,"c_ratio_2i":0,"violations":[]}
    for a in [8,16,20,30,40]:
        A,_=build_cex(a); check(A,f"cex{a}",agg)
    for c_,J in [(64,5),(40,3),(24,5),(32,8),(128,5)]:
        check(dyadicJ(c_,J),f"dyadic{c_},{J}",agg)
    for N in [200,400]:
        check(list(range(1,N+1)),f"interval{N}",agg)
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    hill=json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))
    check(hill["A"],"hillU",agg)
    rng=random.Random(9)
    for t in range(300):
        N=rng.choice([80,200,400,800]); dens=rng.choice([0.15,0.3,0.5,0.8,0.95])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20: check(A,f"rand{t}N{N}d{dens}",agg)
    # R4 finalist instances (A field if present)
    for f in sorted(glob.glob(os.path.join(R4,"instances","finalist_*.json"))):
        try:
            d=json.load(open(f))
            A=d.get("A")
            if A: check(A,os.path.basename(f),agg)
        except Exception as e:
            print("skip",f,e)
    print(json.dumps({kk:vv for kk,vv in agg.items() if kk!="violations"},indent=1))
    print("c_i>2i-2 violations:",agg["violations"][:20],"count",len(agg["violations"]))
    json.dump(agg, open(os.path.join(ROOT,"results","cell_bound_test.json"),"w"),indent=1)

if __name__=="__main__":
    main()
