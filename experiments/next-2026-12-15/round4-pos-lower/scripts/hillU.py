"""Hill-climb maximising sumU/k^2 (greedy U ratio). Saves best host."""
import json,os,sys,random,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from testUlemma import greedy_desc
from poslib4 import dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def stats(A):
    B=greedy_desc(A); U=[sum(1 for z in A if b<z<2*b) for b in B]
    return {"k":len(B),"sumU":sum(U),"ratio":sum(U)/len(B)**2,"maxU":max(U) if U else 0,"U":U,"B":B}
def main():
    rng=random.Random(4); A0,lv,LJ=dyadicJ(64,5); A=set(A0); Umax=max(A)*2
    cur=stats(sorted(A)); best=(cur["ratio"],cur,sorted(A)); print("start",cur["ratio"],cur["sumU"],cur["k"])
    t0=time.time(); seconds=70
    while time.time()-t0<seconds:
        x=rng.choice(sorted(A)); y=rng.randint(1,Umax)
        if y in A: continue
        A2=set(A); A2.discard(x); A2.add(y); st=stats(sorted(A2))
        if st["ratio"]>=cur["ratio"] or rng.random()<0.01:
            A=A2; cur=st
            if st["ratio"]>best[0]:
                best=(st["ratio"],st,sorted(A)); print(f"{time.time()-t0:.0f}s ratio={st['ratio']:.3f} sumU={st['sumU']} k={st['k']} maxU={st['maxU']}",flush=True)
    ratio,st,Abest=best
    json.dump({"A":Abest,"stats":{kk:st[kk] for kk in ["k","sumU","ratio","maxU"]},"B":st["B"],"U":st["U"]},
              open(os.path.join(ROOT,"instances","hillU_ratio_host.json"),"w"),indent=1)
    json.dump({"label":"hillU dyadic64,5 seed, 70s, objective sumU/k^2 only (NOT alpha minimisation)","ratio":ratio,"k":st["k"],"sumU":st["sumU"],"maxU":st["maxU"],"n":len(Abest)},
              open(os.path.join(ROOT,"results","hillU.json"),"w"),indent=1)
    print("BEST",ratio,st["sumU"],st["k"])
if __name__=="__main__": main()
