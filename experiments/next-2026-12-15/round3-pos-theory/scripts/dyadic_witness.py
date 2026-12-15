"""Verify theoretical dyadicJ witness: B0 (upper top level) + LJ +
y_j=E_j-2^j (j=0..J-2) + {E_{J-1}-2^{J-1}, E_{J-1}}.
Clean case: c divisible by 4 (tJ=c/2 even, perfect LJ matching)."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dyadicJ import dyadicJ
from poslib import is_independent

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def witness(c,J):
    A,levels,LJ=dyadicJ(c,J)
    SJ=levels[J]
    B0=[x for x in SJ if 2*x>LJ]
    Y=[]
    if J>=2:
        for j in range(0,J-1):
            Ej=(2**j)*c if j>0 else c
            # j=0 -> c-1 ; j>=1 -> Ej-2^j ; loop j=0..J-2 gives first group
            Y.append(Ej-2**j if j>0 else c-1)
        Ejm1=(2**(J-1))*c
        Y.append(Ejm1-2**(J-1)); Y.append(Ejm1)
    elif J==1:
        Y=[c-1,c] if c%2==0 else [c]
        # for J=1 formula witness in baseline: largest core even+odd = c-1,c (c even)
    B=sorted(set(B0+Y+[LJ]))
    return A,B,{"B0":B0,"Y":Y,"LJ":LJ}

out=[]
for J in range(1,10):
    for c in [8,12,16,32,64,128,256]:
        if c%4!=0: continue
        A,B,info=witness(c,J)
        ok=is_independent(A,B) and all(x in set(A) for x in B)
        pred=len(B)
        formula=(c//4)+J+2 if J>=1 else None
        rec={"c":c,"J":J,"n":len(A),"witness_size":len(B),"formula_c/4+J+2":formula,"ok":ok}
        out.append(rec)
        print(f"c={c} J={J} n={len(A)} |B|={len(B)} formula={formula} independent={ok} Y={info['Y']}")
        assert ok and len(B)==formula, (c,J,len(B),formula,ok)
print("ALL PASS")
with open(os.path.join(ROOT,"results","dyadic_witness.json"),"w") as fh: json.dump(out,fh,indent=1)
