"""Greedy deletion incumbent for (N=64,B=4): start from (64,3) direct incumbent
Y (61 sums, verified alpha=3 in exact_mu2.json), try removing each sigma with
exact CP-SAT alpha check (alpha<=4 kept). Deterministic order seed 20261215.
Writes results/greedy_incumbent.json. Upper bound only (not optimal)."""
import json, os, random, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_mu2 import exact_alpha, BASE

N,B=64,4
data=json.load(open(os.path.join(BASE,"results","exact_mu2.json")))
Y=None
for r in data:
    if r.get("N")==64 and r.get("B")==3 and r.get("method")=="direct" and r.get("incumbent_upper")==61:
        Y=list(r["Y"]); break
assert Y is not None, "incumbent not found"
print(f"start |Y|={len(Y)}", flush=True)
rng=random.Random(20261215)
order=list(Y); rng.shuffle(order)
t0=time.time(); budget=float(sys.argv[1]) if len(sys.argv)>1 else 600.0
cur=list(Y)
for s in order:
    if time.time()-t0>budget: print("budget exceeded"); break
    trial=[x for x in cur if x!=s]
    al,ast,_=exact_alpha(N,trial,tlimit=60.0)
    keep = (al is not None and al<=B)
    print(f" try remove {s}: alpha={al} ({ast}) -> {'removed' if keep else 'keep'} |Y|={len(trial) if keep else len(cur)} t={time.time()-t0:.0f}s", flush=True)
    if keep: cur=trial
out={"N":N,"B":B,"method":"greedy_delete_from_64B3_incumbent","Y":cur,"upper_count":len(cur),
     "density_upper":len(cur)/(2*N-3),"seconds":round(time.time()-t0,2)}
json.dump(out,open(os.path.join(BASE,"results","greedy_incumbent.json"),"w"),indent=1)
print("final ub",len(cur),out["density_upper"])
