import sys, os, json, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import dyadicJ, cex_family, topdiff_from_S
from layered import random_S, build_sequential, build_depth1_multi, build_depth2
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def build_depth3_local(s,L1,L2,L3,M0,seed):
    rng=random.Random(seed); S=random_S(s,M0,rng)
    D=sorted({u-v for u in S for v in S if u>v})
    from layered import random_picks
    p1=random_picks(L1,M0//6,M0//3,rng); p2=random_picks(L2,M0//12,M0//6,rng); p3=random_picks(L3,0,M0//12,rng)
    A,info=build_sequential(S,D,[p1,p2,p3]); return A

def rec(name,A,exact=True):
    A=sorted(set(A)); n=len(A)
    pot=potentials(A,compute_diffs=(n<=1600))
    # remove bulky c/B from json later but keep summary stats
    c=pot.pop("c"); B=pot.pop("B")
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A)
    alpha=None; status=None
    if exact and n<=1600:
        ex=exact_alpha_cpsat(A,timelimit_sec=30,hint_values=max(desc,asc,key=len))
        alpha=ex["alpha"]; status=ex["status"]
        if ex["witness"]: verify_independent(A,ex["witness"])
    k=pot["k"]; Ck2=pot["C_k_2"]
    def ratio(key,den):
        v=pot.get(key); return (v/den if (v is not None and den) else None)
    r={"name":name,"n":n,"alpha":alpha,"alpha_status":status,"k_desc":k,"asc":len(asc),
       "sumc_over_Ck2":pot["sumc"]/Ck2 if Ck2 else None,
       "max_c":pot["max_c"],"chain_by_depth":pot["chain_by_depth"],
       "distinct_succ_targets":pot["distinct_succ_targets"],
       "distinct_succ_over_Ck2":pot["distinct_succ_targets"]/Ck2 if Ck2 else None,
       "distinct_diffs_A":pot["distinct_diffs_A"] if n<=1600 else None,
       "diffs_over_Ck2":(pot["distinct_diffs_A"]/Ck2 if n<=1600 and Ck2 else None),
       "diffs_over_n":(pot["distinct_diffs_A"]/n if n<=1600 else None),
       "w_logb_over_Ck2":ratio("w_logb",Ck2),"w_sqrtb_over_Ck2":ratio("w_sqrtb",Ck2),
       "w_rank_over_Ck2":ratio("w_rank",Ck2),"w_rank2_over_Ck2":ratio("w_rank2",Ck2),
       "w_logrank_over_Ck2":ratio("w_logrank",Ck2),
       "w_bL_over_Ck2":ratio("w_b_over_L",Ck2),"w_bLsq_over_Ck2":ratio("w_b_over_L_sq",Ck2),
       "entropy_over_Ck2":ratio("entropy_log1pc",Ck2),
       "entropy":pot["entropy_log1pc"],"entropy_over_klogk":pot["entropy_log1pc"]/(k*math.log2(k+1)) if k>1 else None,
       "sum_sqrtc_over_Ck2":ratio("sum_sqrtc",Ck2),
       "depth_weighted_over_Ck2":ratio("depth_weighted_elem",Ck2),
       "c_max_over_k":pot["max_c"]/k if k else None,
       "raw_values":{kk:pot[kk] for kk in ["w_logb","w_sqrtb","w_rank","w_rank2","w_b_over_L","w_b_over_L_sq","entropy_log1pc","sum_sqrtc","depth_weighted_elem"]},
       }
    print(f"{name} n={n} k={k} alpha={alpha} sumc/Ck2={r['sumc_over_Ck2']:.3f} wrank/Ck2={r['w_rank_over_Ck2']:.3f} wrank2/Ck2={r['w_rank2_over_Ck2']:.3f} wlogb/Ck2={r['w_logb_over_Ck2']:.4f} wbL/Ck2={r['w_bL_over_Ck2']:.3f} ent/Ck2={r['entropy_over_Ck2']:.4f} diffs/Ck2={r['diffs_over_Ck2']}",flush=True)
    return r

out=[]
for c,J in [(16,3),(32,5),(64,5),(64,9),(128,7),(40,11)]:
    out.append(rec(f"dyadic_c{c}_J{J}",dyadicJ(c,J)))
for n in [50,100,268,500]:
    out.append(rec(f"interval_n{n}",list(range(1,n+1))))
for a in [16,20]:
    out.append(rec(f"cexR5_a{a}",cex_family(a)))
# topdiff
for t in [20,40]:
    rng=random.Random(500+t); S=random_S(t,t**6,rng); out.append(rec(f"topdiff_t{t}",topdiff_from_S(S)))
# layered huge
for s in [12,20]:
    M0=s**6; rng=random.Random(1000+s); S=random_S(s,M0,rng); D=sorted({u-v for u in S for v in S if u>v}); p=M0//3
    while p in set(D): p+=1
    A,info=build_sequential(S,D,[[p]]); out.append(rec(f"layered_single_s{s}",A))
for t in [15,20]:
    A,info=build_depth1_multi(t,t,(t*t)**4,2000+t); out.append(rec(f"depth1multi_t{t}",A))
for t in [12,16]:
    A,info=build_depth2(t,t,t,(t**3)**3,3000+t); out.append(rec(f"depth2_t{t}",A,exact=(t<=12)))
A=build_depth3_local(8,8,8,8,(8**3)**4,4008); out.append(rec("depth3_t8",A))
# scaled dyadic (scale invariance test): multiply dyadic by 1000
out.append(rec("dyadic64,5_x1000",[1000*x for x in dyadicJ(64,5)]))
out.append(rec("dyadic64,5_x10^6",[10**6*x for x in dyadicJ(64,5)]))
json.dump(out,open(os.path.join(ROOT,"results","potentials_fit.json"),"w"),indent=1)
print("saved")
