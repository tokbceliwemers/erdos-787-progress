import sys, os, json, math, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import step_stats
from layered import random_S, random_picks, build_sequential, build_depth1_multi, build_depth2, verify_claimed

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def build_depth3(s,L1,L2,L3,M0,seed):
    rng=random.Random(seed); S=random_S(s,M0,rng)
    D=sorted({u-v for u in S for v in S if u>v})
    p1=random_picks(L1,M0//6,M0//3,rng); p2=random_picks(L2,M0//12,M0//6,rng); p3=random_picks(L3,0,M0//12,rng)
    A,info=build_sequential(S,D,[p1,p2,p3])
    return A,{"S":S,"D":D,"seq":info,"M0":M0,"seed":seed}

def rec_for(name,A,tl=60):
    A=sorted(set(A)); st=step_stats(A)
    A2,Aset,idx,edges,adj=build_graph(A)
    asc=greedy_asc(A); desc=greedy_desc(A)
    ex=exact_alpha_cpsat(A,timelimit_sec=tl,hint_values=asc)
    if ex["witness"]: verify_independent(A,ex["witness"])
    r={"name":name,"n":len(A),"maxA":A[-1],"k_desc":len(desc),"asc":len(asc),"sumc":st["sumc"],
       "ratio_sumc_Ck2":st["sumc"]/st["C_k_2"] if st["C_k_2"] else None,
       "edges":len(edges),"davg":2*len(edges)/len(A),
       "alpha":ex["alpha"],"alpha_status":ex["status"],"alpha_bound":ex["bound"],
       "alpha_over_sqrtn":ex["alpha"]/math.sqrt(len(A)) if ex["alpha"] else None,
       "alpha_over_n":ex["alpha"]/len(A) if ex["alpha"] else None}
    print(f"{name} n={len(A)} k={len(desc)} sumc={st['sumc']} alpha={ex['alpha']}({ex['status']}) a/sqrt={r['alpha_over_sqrtn']:.2f} a/n={r['alpha_over_n']:.3f} davg={r['davg']:.2f}",flush=True)
    return r

out=[]
# single
for s in [8,12,16,20,24]:
    M0=s**6; rng=random.Random(1000+s); S=random_S(s,M0,rng); D=sorted({u-v for u in S for v in S if u>v}); p=M0//3
    while p in set(D): p+=1
    A,info=build_sequential(S,D,[[p]])
    out.append(rec_for(f"single_s{s}_hugeM",A))
# depth1 multi
for t in [10,15,20]:
    A,info=build_depth1_multi(t,t,(t*t)**4,2000+t)
    out.append(rec_for(f"depth1multi_t{t}_hugeM",A,tl=90))
# depth2
for t in [8,10,12,16]:
    A,info=build_depth2(t,t,t,(t**3)**3,3000+t)
    out.append(rec_for(f"depth2_t{t}_hugeM",A,tl=90))
# depth3
for t in [6,8,10]:
    M0=(t**3)**4
    A,info=build_depth3(t,t,t,t,M0,4000+t)
    # verify picks
    seq=info["seq"]; lc=[(p,cell) for level in seq["level_cells"] for p,cell in level]
    try: verify_claimed(A,info["S"],[p for p,_ in lc],lc); vok=True
    except Exception as e: vok=str(e)
    r=rec_for(f"depth3_t{t}_hugeM",A,tl=120); r["verify_claimed"]=vok; r["levels_cells"]=[sum(len(c) for _,c in level) for level in seq["level_cells"]]
    out.append(r)
json.dump(out,open(os.path.join(ROOT,"results","scaling_hugeM.json"),"w"),indent=1)
print("done")
