"""Independent verification of the proved recursion pieces (Task 1).

Checks on every host:
 (i)   b1=max A, b2=second max (if k>=2)
 (ii)  top band: first t1 picks are exactly A cap (L/2,L]; for i<=t1: U_i=i-1, R_i=i-1,
       slack_i = (i-1)(3i-2)/2
 (iii) increment identity P_{i+1}-P_i = U_{i+1}+1+g_i (g_i=#A strictly between picks i,i+1)
 (iv)  R_i <= (i-1)+S_{i-1} and R_i <= 2^{i-1}-1 and U_i <= R_i
 (v)   first-blocker assignment: every nonpick a has blocker b_f>a with a+b_f in A;
       c_f counts sum to n-k; c_f <= U_f; c_1=0; n <= k+S_k
 (vi)  cex-family exact formula P_{2a+s} (when host is that family)
Also records (star) excess (expected >0 on cex family a>=16, s=a).
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ, check_increment_identity, check_R_identity
from counterexample_family import build as build_cex
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_set(A):
    A=sorted(A); S=set(A); B=[]
    for x in reversed(A):
        if any((x+b) in S for b in B): continue
        B.append(x)
    return B

def check_host(A,label,cex=None):
    A=sorted(A)
    # use set-greedy profile recomputed here for large-value hosts safety:
    # profile() bitmask is fine for these sizes except topdiff M=50000 (100k bits ok)
    p=profile(A); B=p["B"]; k=p["k"]; S=set(A); Bset=set(B)
    errs=[]
    if B[0]!=max(A): errs.append("b1")
    if k>=2 and B[1]!=sorted(A)[-2]: errs.append("b2")
    L=max(A); t1=sum(1 for z in A if 2*z>L)
    topband=sorted([z for z in A if 2*z>L],reverse=True)
    if B[:t1]!=topband: errs.append("topband picks")
    for i in range(t1):
        im=i+1
        if p["U"][i]!=im-1 or p["R"][i]!=im-1: errs.append(f"topband U/R i={im}")
        if p["slack"][i]!=(im-1)*(3*im-2)//2: errs.append(f"topband slack i={im}")
    if check_increment_identity(p): errs.append("increment")
    if check_R_identity(p): errs.append("R identity")
    for idx in range(k):
        im=idx+1
        if p["R"][idx] > 2**(im-1)-1: errs.append(f"R exp bound i={im}")
    # first blocker cells
    c=[0]*k
    for a in A:
        if a in Bset: continue
        f=None
        for j,b in enumerate(B):
            if b>a and (a+b) in S: f=j; break
        if f is None: errs.append(f"no blocker a={a}"); continue
        if not (B[f]>a and B[f]<a+B[f]<2*B[f]): errs.append(f"blocker range a={a}")
        c[f]+=1
    if sum(c)!=len(A)-k: errs.append("sumc")
    if k>=1 and c[0]!=0: errs.append("c1=0")
    for j in range(k):
        if c[j]>p["U"][j]: errs.append(f"c<=U j={j}")
    if not (len(A) <= k + p["sumU"]): errs.append("n<=k+Sk")
    row={"label":label,"n":len(A),"k":k,"t1":t1,"errors":errs,"max_excess_star_ge2":p["max_excess_i_ge2"],
         "argmax_excess":p["argmax_excess_1based"],"sumc":sum(c)}
    if cex:
        a,s=cex["a"],cex["s"]; i=2*a+s
        formula=(s+3)*a*a + s*a + a + s - 1 + s*(s-1)//2
        row["cex_P_formula_match"]=(p["P"][i-1]==formula)
        row["cex_P_at_i"]=p["P"][i-1]; row["cex_formula"]=formula
        if p["P"][i-1]!=formula: errs.append("cex formula")
    print(f"{label}: n={len(A)} k={k} t1={t1} errs={errs} maxexc_star={p['max_excess_i_ge2']}@{p['argmax_excess_1based']}")
    assert not errs, (label,errs)
    return row

def main():
    rows=[]
    for c_,J in [(4,1),(40,3),(64,5),(32,8)]:
        rows.append(check_host(dyadicJ(c_,J),f"dyadic{c_},{J}"))
    rows.append(check_host(list(range(1,201)),"interval200"))
    for a,s in [(16,16),(17,17),(20,20),(20,40),(12,24)]:
        A,_=build_cex(a,s=s); rows.append(check_host(A,f"cex a={a} s={s}",cex={"a":a,"s":s}))
    rng=random.Random(4); S=sorted(rng.sample(range(50001,100001),20))
    rows.append(check_host(sorted(set(S)|{u-v for u in S for v in S if u>v}),"topdiff20"))
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    rows.append(check_host(json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))["A"],"hillU_R4"))
    rng=random.Random(17)
    for t in range(60):
        N=rng.choice([100,300]); dens=rng.choice([0.3,0.7])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=15: rows.append(check_host(A,f"rand{t}"))
    json.dump(rows,open(os.path.join(ROOT,"results","verify_recursion.json"),"w"),indent=1)
    print(f"ALL {len(rows)} hosts passed all proved-recursion checks")

if __name__=="__main__":
    main()
