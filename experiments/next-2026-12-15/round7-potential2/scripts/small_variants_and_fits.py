"""Small layered variants (theta x seed grid, n<=~650) + scaling fits.
Fits are least-squares on log/log or ratio vs t for the depth families in
results/layered_family.json (recomputed from that file)."""
import sys, os, json, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layered import random_S, build_sequential, verify_claimed
from cell_lib import step_stats

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def main():
    rows=[]
    for s in [8,12,16,20,24]:
        for theta in [0.05,0.1,0.15,0.2,0.25,0.3,1/3,0.4,0.45]:
            for seedoff in [0,1]:
                M0=s**5
                rng=random.Random(5000+seedoff*7919+s)
                S=random_S(s,M0,rng)
                D=sorted({u-v for u in S for v in S if u>v})
                p=int(theta*M0)
                if p<2: continue
                while p in set(D): p+=1
                A,info=build_sequential(S,D,[[p]])
                lc=[(pp,cell) for pp,li,cell in info["valid"]]
                if not lc: continue
                verify_claimed(A,S,[pp for pp,_ in lc],lc)
                st=step_stats(A)
                row=[r for r in st["rows"] if r["b_next"]==p][0]
                rows.append({"s":s,"theta":theta,"seedoff":seedoff,"M0":M0,"p":p,
                             "n":st["n"],"k":st["k"],"c_p":row["c_next"],"q":row["q"],
                             "E_i":row["E_i"],"excess_open":row["excess_open"],"P":row["P_size"]})
    pos=[r for r in rows if r["excess_open"]>0]
    print(f"small variants: {len(rows)} hosts, positive excess: {len(pos)}")
    for r in sorted(rows,key=lambda x:-x["excess_open"])[:12]:
        print(r)
    # fits from layered_family.json
    fam=json.load(open(os.path.join(ROOT,"results","layered_family.json")))
    fits={}
    def linfit(xs,ys):
        n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
        a=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
        b=my-a*mx
        return {"slope":a,"intercept":b}
    # single ratio -> 4/3 check: last points
    fits["single_ratio_last3"]=[r["ratio_sumc_Ck2"] for r in fam["single"][-3:]]
    # depth1 multi ratio vs t (t>=20)
    xs=[r["t"] for r in fam["depth1_multi"] if r["t"]>=20]; ys=[r["ratio_sumc_Ck2"] for r in fam["depth1_multi"] if r["t"]>=20]
    fits["depth1_multi_ratio_vs_t"]=linfit(xs,ys)
    # depth1 sumc vs t^3 coefficient
    fits["depth1_sumc_over_t3"]=[r["sumc"]/r["t"]**3 for r in fam["depth1_multi"]]
    # depth2 sumc vs t^4, ratio vs t^2
    xs=[r["t"] for r in fam["depth2"]]; ys=[r["ratio_sumc_Ck2"] for r in fam["depth2"]]
    fits["depth2_ratio_vs_t2"]=linfit([x*x for x in xs],ys)
    fits["depth2_sumc_over_t4"]=[r["sumc"]/r["t"]**4 for r in fam["depth2"]]
    fits["depth2_sumc_over_Ck3"]=[r["sumc"]/((r["k"]*(r["k"]-1)*(r["k"]-2)//6)) for r in fam["depth2"]]
    print(json.dumps(fits,indent=1))
    json.dump({"small_variants":rows,"n_positive":len(pos),"fits":fits},
              open(os.path.join(ROOT,"results","small_variants_and_fits.json"),"w"),indent=1)
    print("saved results/small_variants_and_fits.json")

if __name__=="__main__": main()
