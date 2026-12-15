"""Find worst cases for cell bounds sumc<=i(i-1), T<=i(i-1), c_i<=2i-2 across many hosts."""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from counterexample_family import build as build_cex
from test_cell_bound import cell_counts
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def scan(A,label,best):
    p=profile(A); c=cell_counts(p["A"],p["B"]); s=0
    for idx in range(p["k"]):
        im=idx+1; s+=c[idx]
        if im>=2:
            for name,val in [("sumc-i(i-1)",s-im*(im-1)),("T-i(i-1)",s+p["R"][idx]-im*(im-1)),("c_i-(2i-2)",c[idx]-(2*im-2))]:
                if val>best[name][0]:
                    best[name]=(val,label,im,c[idx],p["R"][idx],p["B"][idx])

def main():
    best={"sumc-i(i-1)":(-10**9,None),"T-i(i-1)":(-10**9,None),"c_i-(2i-2)":(-10**9,None)}
    hosts=[]
    for a in [8,16,20,30]:
        A,_=build_cex(a); hosts.append((A,f"cex{a}"))
    for c_,J in [(64,5),(40,3),(24,5),(128,5)]:
        hosts.append((dyadicJ(c_,J),f"dyadic{c_},{J}"))
    hosts.append((list(range(1,401)),"interval400"))
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    hosts.append((json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))["A"],"hillU"))
    rng=random.Random(33)
    for t in range(400):
        N=rng.choice([100,300,600]); dens=rng.choice([0.2,0.5,0.8,1.0])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20: hosts.append((A,f"rand{t}N{N}d{dens}"))
    for A,label in hosts: scan(A,label,best)
    for k,v in best.items(): print(k,v)
    json.dump(best,open(os.path.join(ROOT,"results","worst_cell_cases.json"),"w"),indent=1,default=str)

if __name__=="__main__":
    main()
