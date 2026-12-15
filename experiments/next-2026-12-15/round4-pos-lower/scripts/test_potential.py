"""Test potential invariants for greedy U sums on many hosts."""
import json,os,sys,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from testUlemma import greedy_desc
from poslib4 import dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def potentials(A):
    A=sorted(A); B=greedy_desc(A); k=len(B)
    U=[sum(1 for z in A if b<z<2*b) for b in B]
    R=[sum(1 for z in A if z>b) for b in B]
    S=0; out=[]
    for i in range(k):
        S+=U[i]
        out.append((i+1,S,R[i],S+R[i]-(i+1)**2, S-(i+1)**2, U[i]))
    return B,U,R,out

def main():
    rng=random.Random(3); worst={}
    hosts=[]
    for c,J in [(40,3),(64,5),(32,8)]:
        A,lv,LJ=dyadicJ(c,J); hosts.append((A,f"dyadic{c},{J}"))
    hosts.append((list(range(1,201)),"interval"))
    for trial in range(500):
        N=rng.choice([80,200,400]); dens=rng.choice([0.3,0.6,0.9])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20: hosts.append((A,f"rand{trial}"))
    maxexcess=-10**9; maxexcess2=-10**9; worstinfo=None
    for A,label in hosts:
        B,U,R,out=potentials(A)
        for (i,S,Ri,exc,exc2,u) in out:
            if exc>maxexcess: maxexcess=exc; worstinfo=(label,i,S,Ri,u,B[i])
            maxexcess2=max(maxexcess2,exc2)
    print(f"max excess sumU+R_i-i^2 = {maxexcess} at {worstinfo}")
    print(f"max excess sumU-i^2 (final should-) = {maxexcess2}")
    # also test sumU_final - k^2
    mf=max((sum(potentials(A)[1])-len(potentials(A)[0])**2) for A,_ in hosts)
    print("max final sumU-k^2:",mf)
    json.dump({"max_excess_SplusR_minus_i2":maxexcess,"worst":worstinfo,"max_final_sumU_minus_k2":mf,"n_hosts":len(hosts)},
              open(os.path.join(ROOT,"results","test_potential.json"),"w"),indent=1)

if __name__=="__main__": main()
