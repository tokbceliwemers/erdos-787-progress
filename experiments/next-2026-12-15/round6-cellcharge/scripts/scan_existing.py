"""Scan pre-existing host families for OPEN STEP excess |N|-q-E_i.
Also cross-check set-greedy vs R5 bitmask greedy on small hosts."""
import sys, os, json, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cell_lib import step_stats, dyadicJ, cex_family, topdiff_from_S
# R5 copy cross-check (bitmask, small values only)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec=importlib.util.spec_from_file_location("gp_r5", os.path.join(os.path.dirname(os.path.abspath(__file__)),"greedy_potential_r5_copy.py"))
gp=importlib.util.module_from_spec(spec); spec.loader.exec_module(gp)

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def summarize(A,label,agg):
    st=step_stats(A)
    rec={"label":label,"n":st["n"],"k":st["k"],"sumc":st["sumc"],"C_k_2":st["C_k_2"],
         "ratio_sumc_Ck2": st["sumc"]/st["C_k_2"] if st["C_k_2"] else None,
         "max_excess_open":st["max_excess_open"],"E_final":st["E_final"],
         "argmax": st["argmax_excess_open"]}
    agg["hosts"].append(rec)
    if st["max_excess_open"] is not None:
        agg["global_max_excess_open"]=max(agg["global_max_excess_open"], st["max_excess_open"])
        if agg["worst"][0] is None or st["max_excess_open"]>agg["worst"][0]:
            agg["worst"]=[st["max_excess_open"], rec]
    return rec

def main():
    agg={"hosts":[],"global_max_excess_open":-10**9,"worst":[None,None],"crosscheck":{}}
    # crosscheck small
    for label,A in [("dyadic16,3",dyadicJ(16,3)),("interval50",list(range(1,51))),("cex8",cex_family(8))]:
        b_r5=gp.greedy_desc(A); st=step_stats(A)
        agg["crosscheck"][label]={"match": b_r5==st["B"], "k_r5":len(b_r5),"k_set":st["k"]}
        print(label,"crosscheck",agg["crosscheck"][label])
    # dyadic grid
    for c in [8,16,24,32,40,64,96,128,256]:
        for J in [1,2,3,4,5,6,7,8]:
            if c*(1+J/2)+1>1500: continue
            summarize(dyadicJ(c,J),f"dyadic{c},{J}",agg)
    for N in [50,100,200,400]:
        summarize(list(range(1,N+1)),f"interval{N}",agg)
    for a in [4,8,12,16,20,24]:
        summarize(cex_family(a),f"cex{a}",agg)
    rng=random.Random(7)
    for t in [10,20,30,40,60]:
        S=sorted(rng.sample(range(100001,200001),t))
        summarize(topdiff_from_S(S),f"topdiff{t}",agg)
    R4=os.path.normpath(os.path.join(ROOT,"..","round4-pos-lower"))
    try:
        hill=json.load(open(os.path.join(R4,"instances","hillU_ratio_host.json")))["A"]
        summarize(hill,"hillU",agg)
    except Exception as e:
        print("hillU skip",e)
    rng=random.Random(42)
    for tt in range(200):
        N=rng.choice([100,200,400,800]); dens=rng.choice([0.15,0.3,0.5,0.8,0.95])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=20: summarize(A,f"rand{tt}N{N}d{dens}",agg)
    hosts=agg["hosts"]
    pos=[h for h in hosts if h["max_excess_open"] and h["max_excess_open"]>0]
    print(f"hosts={len(hosts)} global_max_excess_open={agg['global_max_excess_open']} positive_hosts={len(pos)}")
    # worst 15 by excess
    for h in sorted(hosts,key=lambda x:-(x["max_excess_open"] or -999))[:15]:
        print(h["label"], "n",h["n"],"k",h["k"],"maxexcess",h["max_excess_open"],"ratio",h["ratio_sumc_Ck2"])
    json.dump({"agg_global_max":agg["global_max_excess_open"],"crosscheck":agg["crosscheck"],
               "hosts":hosts,"positive_excess_hosts":pos},
              open(os.path.join(ROOT,"results","scan_existing.json"),"w"),indent=1)
    print("saved results/scan_existing.json")

if __name__=="__main__": main()
