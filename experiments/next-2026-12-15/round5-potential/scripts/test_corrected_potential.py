"""Test corrected potentials replacing U_i by first-blocker cell counts c_i.

c_i = #{nonpicks a: first blocker (largest pick b_j with a+b_j in A, j minimal) is b_i}
T_i = (sum_{j<=i} c_j) + R_i               [candidate (star-c)]
Also Ustar for comparison. Test on dyadic, interval, hillU, counterexample family, random.
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "greedy_potential.py") if False else os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from counterexample_family import build as build_cex

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def cell_counts(A, B):
    S = set(A); Bset = set(B); c = [0]*len(B)
    first = {}
    for a in A:
        if a in Bset: continue
        for j, b in enumerate(B):
            if b > a and (a+b) in S:
                c[j] += 1; first[a]=j; break
        else:
            raise AssertionError(f"nonpick {a} has no blocker")
    return c

def analyse(A, label):
    p = profile(A); B=p["B"]; k=p["k"]
    c = cell_counts(p["A"], B)
    assert sum(c) == p["n"]-k
    T=[]; s=0
    for i in range(k):
        s+=c[i]; T.append(s+p["R"][i])
    bound=[2*(i+1)*i for i in range(k)]
    exc=[T[i]-bound[i] for i in range(k)]
    ratios=[T[i]/bound[i] for i in range(1,k)]
    row={"label":label,"n":p["n"],"k":k,"sum_c":sum(c),"sumU":p["sumU"],
         "max_excess_T_ge2":max(exc[1:]) if k>=2 else 0,"argmax_T":exc.index(max(exc[1:]))+2 if k>=2 else None,
         "max_ratio_T_ge2":max(ratios) if ratios else 0,
         "T_final":T[-1] if k else 0,"bound_final":bound[-1] if k else 0,
         "c":c,"T":T}
    print(f"{label}: n={p['n']} k={k} sum_c={sum(c)} sumU={p['sumU']} maxexc_T={row['max_excess_T_ge2']}@{row['argmax_T']} maxratio_T={row['max_ratio_T_ge2']:.3f} Tfin={T[-1] if k else 0}")
    return row

def main():
    rows=[]
    for a in [8,16,20,30]:
        A,_=build_cex(a)
        rows.append(analyse(A,f"cex_family a={a}"))
    for c,J in [(64,5),(40,3),(24,5)]:
        rows.append(analyse(dyadicJ(c,J),f"dyadic{c},{J}"))
    rows.append(analyse(list(range(1,201)),"interval200"))
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    hill=json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))
    rows.append(analyse(hill["A"],"hillU_R4"))
    rng=random.Random(5); worst=-10**9; worstlab=None
    for t in range(200):
        N=rng.choice([80,200,400]); dens=rng.choice([0.2,0.5,0.9])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)<20: continue
        r=analyse(A,f"rand{t}") if t<0 else None
        # compute quietly max
        p=profile(A); c=cell_counts(p["A"],p["B"]); s=0; mx=-10**9
        for i in range(p["k"]):
            s+=c[i]; mx=max(mx, s+p["R"][i]-2*(i+1)*i)
        if mx>worst: worst=mx; worstlab=(t,N,dens)
    print("random200 max T-excess(>=1 incl i=1):", worst, worstlab)
    json.dump({"rows":[{kk:vv for kk,vv in r.items() if kk not in ("c","T")} for r in rows],
               "random200_max_T_excess_incl_i1":worst,"random200_worst":worstlab},
              open(os.path.join(ROOT,"results","corrected_potential_test.json"),"w"),indent=1)
    # also export c,T for cex a20 and hillU for paper inspection
    det={}
    for r in rows:
        if r["label"].startswith("cex_family a=20") or r["label"]=="hillU_R4":
            det[r["label"]]={"c":r["c"],"T":r["T"]}
    json.dump(det, open(os.path.join(ROOT,"results","corrected_potential_detail.json"),"w"),indent=1)

if __name__=="__main__":
    main()
