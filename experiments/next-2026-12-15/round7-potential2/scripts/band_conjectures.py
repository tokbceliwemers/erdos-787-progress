import sys, os, json, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import dyadicJ, cex_family, topdiff_from_S
from layered import random_S, build_sequential, build_depth1_multi, build_depth2
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def analyse(name,A,do_exact=True):
    A=sorted(set(A)); n=len(A)
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A)
    alpha=None
    if do_exact and n<=600:
        ex=exact_alpha_cpsat(A,timelimit_sec=30,hint_values=max(desc,asc,key=len))
        alpha=ex["alpha"]
        if ex["witness"]: verify_independent(A,ex["witness"])
    elif do_exact:
        alpha=None
    bs=bands(A); nonempty=[b for b in bs if b["t"]>0]; ts=[b["t"] for b in bs]
    J=len(nonempty)
    # desc picks per band
    descset=set(desc)
    picks_per_band=[]
    for b in bs:
        picks_per_band.append(sum(1 for x in b["elems"] if x in descset))
    r={"name":name,"n":n,"alpha":alpha,"k_desc":len(desc),"asc":len(asc),"J_nonempty":J,"t":ts,
       "picks_per_band_desc":picks_per_band,
       "max_t":max(ts) if ts else 0,"max_pair_t":max([ts[i]+ts[i+1] for i in range(len(ts)-1)],default=0)}
    if alpha:
        r["alpha_minus_J"]=alpha-J; r["max_t_over_alpha"]=r["max_t"]/alpha; r["max_pair_over_alpha"]=r["max_pair_t"]/alpha
        r["alpha_over_J"]=alpha/J if J else None
    print(f"{name} n={n} alpha={alpha} k={len(desc)} J={J} max_t={r['max_t']} max_pair={r['max_pair_t']} t={ts[:20]} picksband={picks_per_band[:20]}",flush=True)
    return r

out=[]
for c,J in [(16,3),(32,5),(64,5),(64,9),(40,11),(24,5)]:
    out.append(analyse(f"dyadic{c},{J}",dyadicJ(c,J)))
for n in [100,268]:
    out.append(analyse(f"interval{n}",list(range(1,n+1))))
for a in [16,20]:
    out.append(analyse(f"cex{a}",cex_family(a)))
out.append(analyse("powers2_25",[2**i for i in range(1,26)]))
for t in [20,40]:
    rng=random.Random(500+t); S=random_S(t,t**6,rng); out.append(analyse(f"topdiff{t}",topdiff_from_S(S)))
# moderate instances saved
for name in ["randS_s12_M010s_d1","randS_s20_M040s_d1","randS_s16_M020s_d2"]:
    data=json.load(open(os.path.join(ROOT,"instances",f"moderate_{name}.json")))
    out.append(analyse(f"moderate_{name}",data["A"]))
# huge layered
R6=os.path.join(ROOT,"..","round6-cellcharge","instances")
for name in ["layered_single_s20"]:
    out.append(analyse(name,json.load(open(os.path.join(R6,f"{name}.json")))["A"]))
# random subsets
rng=random.Random(3)
for trial in range(5):
    A=sorted(rng.sample(range(1,801),120)); out.append(analyse(f"rand120_{trial}",A))
json.dump(out,open(os.path.join(ROOT,"results","band_conjectures.json"),"w"),indent=1)
# summary flags
print("\nFLAGS:")
for r in out:
    if r["alpha"]:
        flags=[]
        if r["alpha"]<r["J_nonempty"]: flags.append("ALPHA<J")
        if r["max_t"]>2*r["alpha"]: flags.append("max_t>2alpha")
        if r["max_pair_t"]>3*r["alpha"]: flags.append("pair>3alpha")
        if flags: print(r["name"],flags,"alpha",r["alpha"],"J",r["J_nonempty"],"max_t",r["max_t"],"pair",r["max_pair_t"])
print("max_t/alpha max:",max((r["max_t_over_alpha"],r["name"]) for r in out if r["alpha"]))
print("max_pair/alpha max:",max((r["max_pair_over_alpha"],r["name"]) for r in out if r["alpha"]))
print("min alpha-J:",min((r["alpha_minus_J"],r["name"]) for r in out if r["alpha"]))
print("min alpha/J:",min((r["alpha_over_J"],r["name"]) for r in out if r["alpha"]))
