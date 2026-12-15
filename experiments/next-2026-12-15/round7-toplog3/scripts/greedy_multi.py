"""Multi-start greedy deletion incumbents for mu(64,4). Starts: full pool,
parity (evens), (64,3) incumbent. Random orders (seeds listed). Each trial
removal checked by exact CP-SAT alpha<=4. Best incumbent saved."""
import json, os, random, time
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_mu2 import exact_alpha, BASE

N,B=64,4
data=json.load(open(os.path.join(BASE,"results","exact_mu2.json")))
Y63=[r["Y"] for r in data if r.get("N")==64 and r.get("B")==3 and r.get("method")=="direct"][0]
starts={"full_pool":list(range(1,2*N-2)), "parity_evens":[s for s in range(1,2*N-2) if s%2==0], "B3_incumbent61":list(Y63)}
best=None
t0=time.time()
for name,Y0 in starts.items():
    for seed in range(30):
        rng=random.Random(1000+seed)
        order=list(Y0); rng.shuffle(order)
        cur=list(Y0); ok=True
        for s in order:
            trial=[x for x in cur if x!=s]
            al,ast,_=exact_alpha(N,trial,tlimit=30.0)
            if al is None: ok=False; break
            if al<=B: cur=trial
        if ok:
            print(f"{name} seed={seed}: |Y|={len(cur)} t={time.time()-t0:.0f}s", flush=True)
            if best is None or len(cur)<len(best[1]): best=(name,cur,seed)
print("BEST",best[0],len(best[1]),"seed",best[2])
json.dump({"N":N,"B":B,"method":"greedy_multi_best","start":best[0],"seed":best[2],
           "Y":sorted(best[1]),"upper_count":len(best[1]),"density_upper":len(best[1])/(2*N-3)},
          open(os.path.join(BASE,"results","greedy_incumbent.json"),"w"),indent=1)
