"""Task 2 structure mining + Task 4 hashes.
Analyses best hosts (both universes), external known hosts from
data/verified_1_100.txt (repo, for comparison only -- NOT claimed as searched),
and interval/random baselines. Tests hypotheses explicitly:
 H1 few integer intervals (runs<=3), H2 (near-)symmetry, H3 long interval core,
 H4 few APs (diff2 runs <=4), H5 Sidon-like (few pair-sum collisions),
 H6 large Fourier spectrum (vs interval/random baselines at same n),
 H7 product/grid structure in bases 2..5 (digit-product test, limited).
"""
import sys, os, json, random
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb, structure_metrics, fourier_metrics, edge_count
base_dir=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
repo=r"C:\Users\skaya\Desktop\math\erdos-787-progress"

def digit_product_test(A):
    A=sorted(A); mn=min(A); B=[v-mn for v in A]; out={}
    for base in (2,3,4,5):
        digits=[]
        mx=max(B) if B else 0; d=1; tmp=mx
        while tmp>0: d+=1; tmp//=base
        ok=True
        digit_sets=[]
        for pos in range(d):
            s=set((v//(base**pos))%base for v in B); digit_sets.append(s)
        # product set size (within numbers <= max with those digits, allowing leading zeros) == |A| ?
        prod=1
        for s in digit_sets: prod*=len(s)
        out[f"base{base}"]={"num_digits":d,"digit_set_sizes":[len(s) for s in digit_sets],"product_size":prod,"is_digit_product":(prod==len(B)),"max_needed_digits_ok":(base**d>mx)}
    out["is_full_AP_interval"]= (B==list(range(min(B),min(B)+len(B),1))) if B else False
    # full interval after affine scaling: differences all equal times gcd?
    import math
    diffs=[A[i+1]-A[i] for i in range(len(A)-1)] if len(A)>1 else []
    out["is_AP"]= len(set(diffs))==1 if diffs else True
    return out

def analyse(A,label):
    import math as _m
    g=0
    for v in A: g=_m.gcd(g,abs(int(v)))
    A_orig=sorted(A); scale=g if g else 1
    A=[int(v)//scale for v in A_orig] if scale>1 else A_orig
    a,w=exact_alpha_bb(A); sm=structure_metrics(A); fm=fourier_metrics(A,127); dp=digit_product_test(A)
    hyps={
      "H1_runs<=3": sm["num_runs_integer_intervals"]<=3,
      "H1b_runs<=5": sm["num_runs_integer_intervals"]<=5,
      "H2_symmetric": sm["is_symmetric"],
      "H2b_sym_frac>=0.9": sm["symmetric_fraction"]>=0.9,
      "H3_core>=n/2": max((e-s+1) for s,e in sm["runs"])>=len(A)/2 if sm["runs"] else False,
      "H4_APruns_d2<=4": sm["ap_runs_d2"]<=4,
      "H5_Sidon_like_collision<0.1": sm["pair_sum_collision_frac"]<0.1,
      "H6_Fourier_D0.25>=20": fm["D_tau0.25"]>=20,
      "H7_digit_product_any_base": any(dp[f"base{b}"]["is_digit_product"] for b in (2,3,4,5)),
    }
    return {"label":label,"A":sorted(A),"A_as_found":A_orig,"scale_factor_removed":scale,"M":a,"witness":sorted(w),"structure":sm,"fourier127":fm,"digit_product":dp,"hypotheses":hyps}

rows=[]
with open(os.path.join(base_dir,"results","search_results.json")) as f: S=json.load(f)
for uname in ("SYM32","POS64"):
    for n in range(8,25):
        A=S["universes"][uname]["per_n"][str(n)]["best"]["host"]
        r=analyse(A,f"best-{uname}-n{n}"); rows.append(r); print(r["label"],"M",r["M"],"runs",r["structure"]["num_runs_integer_intervals"],"symfrac",round(r["structure"]["symmetric_fraction"],2),"D.25",r["fourier127"]["D_tau0.25"],flush=True)

# external known hosts (comparison only)
known=[]
kpath=os.path.join(repo,"data","verified_1_100.txt")
if os.path.exists(kpath):
    for line in open(kpath):
        p=line.split()
        if len(p)>=5 and p[0].isdigit():
            n=int(p[0])
            if 8<=n<=24:
                vals=[int(x) for x in p[4:]]
                if len(vals)==n: known.append((n,vals,p[3]))
for n,vals,method in known:
    # descaling note: n=16 host is 8*{...}; analyse as-is (M invariant under nonzero scaling)
    r=analyse(vals,f"known-repo-n{n}-{method}"); r["external"]=True; rows.append(r)

# baselines: intervals + random medians at n=13,21,24
baselines=[]
rng=random.Random(20261215)
for uname,U in [("SYM32",list(range(-32,33))),("POS64",list(range(1,65)))]:
    for n in (13,21,24):
        if uname=="SYM32": A0=list(range(-(n//2),-(n//2)+n))
        else: A0=list(range(1,n+1))
        baselines.append(analyse(A0,f"baseline-interval-{uname}-n{n}"))
        Ds=[]
        for t in range(10):
            A=sorted(rng.sample(U,n)); fm=fourier_metrics(A,127); Ds.append(fm["D_tau0.25"])
        baselines.append({"label":f"baseline-random10median-{uname}-n{n}","D_tau0.25_median":sorted(Ds)[5],"D_tau0.25_all":Ds})

with open(os.path.join(base_dir,"results","structure_analysis.json"),"w") as f: json.dump({"hosts":rows,"baselines":baselines},f,indent=2)

# hypothesis tally for best hosts only
best=[r for r in rows if r["label"].startswith("best-")]
print("\nHypothesis tallies (best hosts, 34):")
for h in best[0]["hypotheses"]:
    s=sum(1 for r in best if r["hypotheses"][h]); ss=sum(1 for r in best if r["hypotheses"][h] and r["label"].startswith("best-SYM")); sp=sum(1 for r in best if r["hypotheses"][h] and r["label"].startswith("best-POS"))
    print(f" {h}: {s}/34 (SYM {ss}/17, POS {sp}/17)")
