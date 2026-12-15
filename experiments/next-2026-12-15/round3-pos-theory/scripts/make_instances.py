import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import baseline_certificate, baseline_family
from dyadicJ import dyadicJ_certificate
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def dump(name,A,M,witness,label,extra=None):
    rec={"A":A,"M_exact_or_bound":M,"witness":witness,"label":label}
    if extra: rec.update(extra)
    with open(os.path.join(ROOT,"instances",name),"w") as fh: json.dump(rec,fh,indent=1)
    print(name, "n",len(A),"M",M,label)

def gen_dyadic(c,J):
    A=list(range(1,c+1)); Eprev=c; SJ=None
    for j in range(1,J+1):
        step=2**j; Ej=int(round(2**j*c/step))*step
        if Ej<=Eprev: Ej=Eprev+step
        first=((Eprev//step)+1)*step; SJ=list(range(first,Ej+1,step)); A+=SJ; Eprev=Ej
    return sorted(set(A+[SJ[0]+SJ[-1]]))

# baseline certificate-proved
for (c,t) in [(31,16),(65,34)]:
    cert=baseline_certificate(c,t)
    assert cert["proved_exact"]
    dump(f"baseline_certificate_c{c}_t{t}_n{len(cert['A'])}.json",cert["A"],cert["predicted_M"],cert["witness"],
         "EXACT by clique-partition UB + witness LB (checked)",{"c":c,"t":t})
# dyadic best exact (verified in verify3 for these)
for (c,J,M) in [(31,2,12),(39,3,15),(39,8,20),(79,8,30)]:
    A=gen_dyadic(c,J)
    dump(f"dyadicJ_c{c}_J{J}_n{len(A)}.json",A,M,None,"EXACT CP-SAT OPTIMAL (verify3.py fresh)",{"c":c,"J":J})
# dyadic large bounds (theoretical witness + partition, not exact)
def theo_witness(c,J):
    A,levels,LJ=dyadicJ_certificate(c,J)["A"],None,None
    from dyadicJ import dyadicJ as dj
    A,levels,LJ=dj(c,J)
    SJ=levels[J]; B0=[x for x in SJ if 2*x>LJ]; Y=[]
    for j in range(0,J-1):
        Y.append(((2**j)*c-2**j) if j>0 else c-1)
    Ejm1=(2**(J-1))*c; Y+=[Ejm1-2**(J-1),Ejm1]
    return sorted(set(B0+Y+[LJ]))
for (c,J) in [(256,5),(256,9)]:
    cert=dyadicJ_certificate(c,J)
    W=theo_witness(c,J)
    from poslib import is_independent
    assert cert["clique_ok"] and is_independent(cert["A"],W)
    dump(f"dyadicJ_c{c}_J{J}_n{len(cert['A'])}_bounds.json",cert["A"],[len(W),cert["ub_partition"]],W,
         "BOUNDS [LB theoretical witness, UB clique partition] verified; NOT claimed exact",{"c":c,"J":J})
