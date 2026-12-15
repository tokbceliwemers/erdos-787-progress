"""Dyadic lambda=2 (rounded Ej) at n=25..64, unrestricted width.
Compare with Round2 POS128 best-found M (width<=128). Exact via lb=ub/CP-SAT."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import lb_ub, exact_alpha

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
POS128={25:7,26:7,27:7,28:8,29:8,30:8,31:8,32:8,33:8,34:9,35:9,36:9,37:9,38:9,39:9,40:10,41:10,42:10,43:10,44:10,45:10,46:11,47:11,48:11,49:11,50:11,51:11,52:12,53:12,54:12,55:12,56:12,57:12,58:13,59:13,60:13,61:13,62:13,63:13,64:14}

def gen(c,J):
    A=list(range(1,c+1)); Eprev=c; levels=[c]
    for j in range(1,J+1):
        step=2**j; Ej=int(round(2**j*c/step))*step
        if Ej<=Eprev: Ej=Eprev+step
        first=((Eprev//step)+1)*step
        Sj=list(range(first,Ej+1,step))
        if not Sj: return None
        A+=Sj; levels.append(len(Sj)); Eprev=Ej
    SJ=list(range(((Es_prev:=0) or 0),0))  # placeholder unused
    # recompute SJ from A tail: regenerate
    return A,levels,Eprev

def gen2(c,J):
    A=list(range(1,c+1)); Eprev=c; sizes=[c]; SJ=None
    for j in range(1,J+1):
        step=2**j; Ej=int(round(2**j*c/step))*step
        if Ej<=Eprev: Ej=Eprev+step
        first=((Eprev//step)+1)*step
        SJ=list(range(first,Ej+1,step))
        if not SJ: return None
        A+=SJ; sizes.append(len(SJ)); Eprev=Ej
    LJ=SJ[0]+SJ[-1]
    if LJ in A: return None
    A=sorted(set(A+[LJ]))
    return A,{"c":c,"J":J,"sizes":sizes,"LJ":LJ,"EJ":Eprev,"width":A[-1]}

out={}
for n in range(25,65):
    cand=[]
    seen=set()
    for J in [2,3,4]:
        for c in range(8,80):
            r=gen2(c,J)
            if r is None: continue
            A,p=r
            if len(A)!=n or tuple(A) in seen: continue
            seen.add(tuple(A))
            lb,wit,ub,adj=lb_ub(A,trials=12)
            cand.append((lb,ub,A,p))
    cand.sort(key=lambda x:(x[0],x[1]))
    best=None
    if cand:
        lb,ub,A,p=cand[0]
        r=exact_alpha(A,trials=16,node_cap=800000,cpsat_time=15)
        best={"params":p,"lb_screen":lb,"ub_screen":ub,"exact_M":r["M"],"status":r["status"],"A":A}
    out[str(n)]={"POS128_M_round2":POS128[n],"best_dyadic_unrestricted":best,"num_candidates":len(cand)}
    print(f"n={n} POS128={POS128[n]} dyadic_exact={best['exact_M'] if best else None} width={best['params']['width'] if best else None} J={best['params']['J'] if best else None} c={best['params']['c'] if best else None} status={best['status'] if best else None}")
with open(os.path.join(ROOT,"results","dyadic_small.json"),"w") as fh: json.dump(out,fh,indent=1)
