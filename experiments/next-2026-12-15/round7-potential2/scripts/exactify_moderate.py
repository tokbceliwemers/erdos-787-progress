import sys, os, json, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from layered import random_S, random_picks, build_sequential
from cell_lib import step_stats, dyadicJ
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_sidon(s,M0,rng):
    cand=list(range(M0+1,2*M0+1)); rng.shuffle(cand); S=[]; diffs=set()
    for x in cand:
        if len(S)>=s: break
        nd=[abs(x-y) for y in S]
        if len(set(nd))<len(nd) or (nd and set(nd)&diffs) or 0 in nd: continue
        S.append(x); diffs.update(nd)
    return sorted(S)

def build_candidate(S,M0,depth,L,rng):
    D=sorted({u-v for u in S for v in S if u>v})
    if depth==1: picks=[random_picks(L,0,M0//3,rng)]
    elif depth==2: picks=[random_picks(L,M0//6,M0//3,rng), random_picks(L,0,M0//6,rng)]
    else: picks=[random_picks(L,M0//6,M0//3,rng), random_picks(L,M0//12,M0//6,rng), random_picks(L,0,M0//12,rng)]
    A,info=build_sequential(S,D,picks); return A,info,D

def gen(name):
    # parse the specific names used in scan_moderate.py
    if name.startswith("randS_s"):
        rest=name[len("randS_s"):]
        s=int(rest.split("_")[0]); rest2=rest.split("_",1)[1]  # M0..._d...
        depth=int(rest2.split("_d")[1].split("_")[0])
        if "s2_d" in rest2:
            mult=int(rest2.split("_")[0][2:-2])  # M0{mult}s2
            trial=int(name.split("_t")[-1]) if "_t" in name else 0
            M0=mult*s*s; rng=random.Random(10000*s+100*mult+10*depth+trial)
        else:
            mult=int(rest2.split("_")[0][2:-1])  # M0{mult}s
            M0=mult*s; rng=random.Random(20000*s+mult+depth)
        S=random_S(s,M0,rng); A,info,D=build_candidate(S,M0,depth,s,rng); return A,M0,S,D
    if name.startswith("sidonS_"):
        # sidonS_s{s}_M0{mult}s2_d{depth} rng=30000*s+mult+depth ; S=greedy_sidon(s,M0,rng) then build uses same rng
        parts=name.split("_"); s=int(parts[1][1:]); mult=int(parts[2][2:-2]); depth=int(parts[3][1:])
        M0=mult*s*s; rng=random.Random(30000*s+mult+depth); S=greedy_sidon(s,M0,rng)
        A,info,D=build_candidate(S,M0,depth,s,rng); return A,M0,S,D
    raise ValueError(name)

targets=["randS_s12_M010s_d1","randS_s20_M040s_d1","randS_s16_M020s_d2","randS_s20_M010s_d2",
         "randS_s12_M04s2_d2_t1","randS_s24_M02s2_d1_t1","sidonS_s12_M04s2_d2","randS_s20_M010s_d1"]
out=[]
for name in targets:
    A,M0,S,D=gen(name); A=sorted(set(A))
    st=step_stats(A)
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A); best=max(desc,asc,key=len)
    ex=exact_alpha_cpsat(A,timelimit_sec=90,hint_values=best)
    if ex["witness"]: verify_independent(A,ex["witness"])
    alpha=ex["alpha"]; k=len(desc)
    r={"name":name,"M0":M0,"s":len(S),"|D|":len(D),"n":len(A),"maxA":A[-1],"k_desc":k,"asc":len(asc),
       "sumc":st["sumc"],"C_k_2":st["C_k_2"],"alpha":alpha,"alpha_status":ex["status"],
       "alpha_over_sqrtn":alpha/math.sqrt(len(A)) if alpha else None,
       "sumc_over_Ck2":st["sumc"]/st["C_k_2"] if st["C_k_2"] else None,
       "sumc_over_Calpha2":st["sumc"]/(alpha*(alpha-1)//2) if alpha and alpha>1 else None,
       "starstar2_rhs_Ck2_plus_k_alpha_minus_k": (k*(k-1)//2 + k*(alpha-k)) if alpha else None,
       "starstar2_slack": (k*(k-1)//2 + k*(alpha-k) - st["sumc"]) if alpha else None}
    print(name, f"n={len(A)} k={k} alpha={alpha}({ex['status']}) sumc={st['sumc']} Ck2={st['C_k_2']} Calpha2={alpha*(alpha-1)//2 if alpha else None} ratio_sqrt={r['alpha_over_sqrtn']:.3f}",flush=True)
    json.dump({"A":A,"name":name,"alpha":alpha,"witness":ex["witness"]},open(os.path.join(ROOT,"instances",f"moderate_{name}.json"),"w"),indent=1)
    out.append(r)
json.dump(out,open(os.path.join(ROOT,"results","exactify_moderate.json"),"w"),indent=1)
