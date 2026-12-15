"""Independent re-check of all reported M(A) (Task 4) + chain certificates.

For each best host A with claimed M=k:
 (1) exhibit B, |B|=k, B subset A, distinct pair sums avoid A (pairwise check);
 (2) brute force: enumerate ALL (k+1)-subsets of A (itertools.combinations,
     independent of B&B/CP-SAT internals) and confirm each contains a conflicting
     pair (x+y in A). This is a complete proof that no independent (k+1)-set exists.
For n<=20 this is also the required brute-force subset enumeration.
Chains: each F_{i+1} subset of distinct-pair midpoint pool, and a_i verified by
the same combination test in G(F_i,F_{i+1}).
Writes results/verification.json; exit code nonzero if any FAIL.
"""
import sys, os, json, time, itertools
from fractions import Fraction
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import is_independent
base_dir=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"

def no_independent_of_size_sum(A,s):
    A=sorted(A); S=set(A); cnt=0
    for B in itertools.combinations(A,s):
        cnt+=1
        ok=True
        for i in range(len(B)):
            for j in range(i+1,len(B)):
                if B[i]+B[j] in S: ok=False; break
            if not ok: break
        if ok: return False,B,cnt
    return True,None,cnt

def no_independent_of_size_mid(X,Y,s):
    X=sorted(X); Ys=set(Y); cnt=0
    for B in itertools.combinations(X,s):
        cnt+=1; ok=True
        for i in range(len(B)):
            for j in range(i+1,len(B)):
                if (Fraction(B[i])+Fraction(B[j]))/2 in Ys: ok=False; break
            if not ok: break
        if ok: return False,B,cnt
    return True,None,cnt

def parse_frac(s): return Fraction(s)

results=[]
with open(os.path.join(base_dir,"results","search_results.json")) as f: S=json.load(f)
allok=True
for uname in ("SYM32","POS64"):
    for n in range(8,25):
        best=S["universes"][uname]["per_n"][str(n)]["best"]; A=best["host"]; k=best["alpha"]; B=best["witness"]
        t0=time.time()
        wit_ok = (len(B)==k and set(B)<=set(A) and is_independent(A,B))
        none_ok,ex,cnt=no_independent_of_size_sum(A,k+1)
        ok=bool(wit_ok and none_ok); allok=allok and ok
        rec={"universe":uname,"n":n,"A":A,"claimed_M":k,"witness_B":B,"witness_valid":bool(wit_ok),
             "no_independent_kplus1_by_all_combinations":bool(none_ok),"combinations_checked":cnt,"counterexample":ex,"seconds":time.time()-t0,"PASS":ok}
        results.append(rec); print(uname,n,"M",k,"PASS" if ok else "FAIL",f"combos={cnt} {rec['seconds']:.1f}s",flush=True)

chain_results=[]
cpath=os.path.join(base_dir,"results","chains.json")
if os.path.exists(cpath):
    with open(cpath) as f: C=json.load(f)
    for ch in C["chains"]:
        steps_out=[]; chok=True
        F=[Fraction(v) for v in ch["F0"]]
        for st in ch["steps"]:
            if "a_i_exact_for_chosen_Y" not in st: continue
            Y=[parse_frac(v) for v in st["F_next"]]; a=st["a_i_exact_for_chosen_Y"]
            # Y subset of pool?
            pool=set()
            for i in range(len(F)):
                for j in range(i+1,len(F)): pool.add((F[i]+F[j])/2)
            subset_ok=all(v in pool for v in Y)
            # exhibit independent a-set? verify no independent a+1 and (a==0 or existence check via combinations for size a)
            none_ok,ex,cnt=no_independent_of_size_mid(F,Y,a+1)
            # existence of independent size a: brute search combinations size a (stop at first)
            found=None
            if a==0: found=()
            else:
                for B in itertools.combinations(sorted(F),a):
                    good=True
                    for i in range(len(B)):
                        for j in range(i+1,len(B)):
                            if (Fraction(B[i])+Fraction(B[j]))/2 in set(Y): good=False; break
                        if not good: break
                    if good: found=B; break
            ok=bool(subset_ok and none_ok and found is not None); chok=chok and ok
            steps_out.append({"i":st["i"],"a_i":a,"Y_subset_of_pool":bool(subset_ok),"no_independent_a+1":bool(none_ok),"independent_a_witness":[str(v) for v in found] if found is not None else None,"PASS":ok})
            F=sorted(Y)
        allok=allok and chok
        chain_results.append({"label":ch["label"],"K":ch["K_including_terminal"],"steps":steps_out,"PASS":chok})
        print("chain",ch["label"],"PASS" if chok else "FAIL",flush=True)

out={"hosts":results,"chains":chain_results,"ALL_PASS":allok}
with open(os.path.join(base_dir,"results","verification.json"),"w") as f: json.dump(out,f,indent=2)
print("ALL_PASS",allok)
sys.exit(0 if allok else 1)
