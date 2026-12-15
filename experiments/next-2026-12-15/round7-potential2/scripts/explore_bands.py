import sys, os, json, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from cell_lib import dyadicJ, cex_family, topdiff_from_S
from layered import build_sequential, random_S

def profile(name,A):
    A=sorted(set(A)); A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A)
    bs=bands(A); nonempty=[b for b in bs if b["t"]>0]
    ts=[b["t"] for b in nonempty]
    # exact for n<=300 else CP with 20s
    ex=exact_alpha_cpsat(A,timelimit_sec=25,hint_values=max(desc,asc,key=len)) if len(A)<=1300 else {"status":"SKIP","alpha":None}
    print(f"{name} n={len(A)} L={A[-1]} desc={len(desc)} asc={len(asc)} alpha={ex['alpha']}({ex['status']}) Jnonempty={len(nonempty)} t={ts[:40]}")
    return {"name":name,"n":len(A),"L":A[-1],"desc":len(desc),"asc":len(asc),"alpha":ex["alpha"],"status":ex["status"],
            "J":len(nonempty),"t":[b["t"] for b in bs],"t_nonempty":ts}

out=[]
out.append(profile("dyadic40,11",dyadicJ(40,11)))
out.append(profile("dyadic64,5",dyadicJ(64,5)))
out.append(profile("interval268",list(range(1,269))))
out.append(profile("interval100",list(range(1,101))))
out.append(profile("powers2_30",[2**i for i in range(1,31)]))
out.append(profile("cex_a16",cex_family(16)))
# layered s20 saved
R6=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"..","round6-cellcharge","instances")
out.append(profile("layered_s20",json.load(open(os.path.join(R6,"layered_single_s20.json")))["A"]))
out.append(profile("layered_s30",json.load(open(os.path.join(R6,"layered_single_s30.json")))["A"]))
# random subsets of [1..500] n~100
rng=random.Random(1)
for trial in range(3):
    A=sorted(rng.sample(range(1,501),100))
    out.append(profile(f"rand100_{trial}",A))
json.dump(out,open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results","explore_bands.json"),"w"),indent=1)
