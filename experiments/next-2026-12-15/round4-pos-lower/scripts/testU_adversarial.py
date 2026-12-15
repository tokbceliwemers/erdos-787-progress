"""Adversarial search for violations of U_i<=2i-2 and sumU<=k^2.
Random hosts + hill climbing on max_i(U_i-2i+2)."""
import json,os,sys,random,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from testUlemma import greedy_desc
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def stats(A):
    B=greedy_desc(A); k=len(B)
    U=[sum(1 for z in A if b<z<2*b) for b in B]
    viol=max((U[i]-(2*(i+1)-2) for i in range(k)),default=0)
    return {"k":k,"sumU":sum(U),"ratio":sum(U)/k**2 if k else 0,"viol":viol,"U":U,"B":B}

def main():
    rng=random.Random(99); best=None; maxratio=0; worst=None
    t0=time.time()
    # many random hosts
    for trial in range(3000):
        kind=rng.randrange(4)
        if kind==0:
            N=rng.choice([80,150,300]); dens=rng.choice([0.2,0.4,0.6,0.9])
            A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        elif kind==1:
            c=rng.randint(10,60); A=set(range(1,c+1))
            for _ in range(rng.randint(5,60)): A.add(rng.randint(c+1,4*c))
            A=sorted(A)
        elif kind==2:
            # union of APs
            A=set()
            for _ in range(rng.randint(2,6)):
                step=rng.choice([1,2,3,4,6,8]); start=rng.randint(1,50); ln=rng.randint(5,40)
                A.update(start+step*i for i in range(ln))
            A=sorted(A)
        else:
            # geometric-ish layers random subsets
            A=set(); lo=1; w=rng.choice([10,20,40])
            for lev in range(rng.randint(3,7)):
                s=rng.randint(2,w)
                A.update(rng.sample(range(lo,lo+w),min(s,w)))
                lo+=w; w*=2
            A=sorted(A)
        if len(A)<15: continue
        st=stats(A)
        if st["ratio"]>maxratio: maxratio=st["ratio"]; worst=(A,st)
        if best is None or st["viol"]>best[0]["viol"]: best=(st,A,"random")
        if st["viol"]>0:
            print("VIOLATION random",st,"A=",A); break
    print(f"random done max sumU/k^2={maxratio:.3f} worstviol={best[0]['viol'] if best else None} time={time.time()-t0:.0f}")
    if worst: print("worst ratio host stats",worst[1]["k"],worst[1]["sumU"],worst[1]["viol"])
    # hill climb from worst-ratio host and from dyadic-like
    from poslib4 import dyadicJ
    seeds=[]
    if worst: seeds.append(worst[0])
    A0,lv,LJ=dyadicJ(40,3); seeds.append(A0)
    for si,seed in enumerate(seeds):
        A=set(seed); n=len(A); Umax=max(A)*2
        cur=stats(sorted(A)); cur_obj=cur["viol"]*1000+cur["sumU"]-cur["k"]**2
        print(f"hill seed{si} start k={cur['k']} sumU={cur['sumU']} viol={cur['viol']} ratio={cur['ratio']:.2f}")
        for it in range(4000):
            x=rng.choice(sorted(A)); y=rng.randint(1,Umax)
            if y in A: continue
            A2=set(A); A2.discard(x); A2.add(y); st=stats(sorted(A2))
            obj=st["viol"]*1000+st["sumU"]-st["k"]**2
            if obj>=cur_obj or rng.random()<0.02:
                A=A2; cur=st; cur_obj=obj
                if st["viol"]>0:
                    print("VIOLATION hill",st); break
        print(f"hill seed{si} end k={cur['k']} sumU={cur['sumU']} viol={cur['viol']} ratio={cur['ratio']:.2f}")
        if cur["viol"]>0: best=(cur,sorted(A),"hill"); break
    out={"max_ratio_random":maxratio,"best_viol":best[0]["viol"] if best else None,
         "best_stats":{kk:best[0][kk] for kk in ["k","sumU","ratio","viol"]} if best else None,
         "best_A":best[1] if best else None}
    json.dump(out,open(os.path.join(ROOT,"results","testU_adversarial.json"),"w"),indent=1)
    print(out["best_stats"])

if __name__=="__main__": main()
