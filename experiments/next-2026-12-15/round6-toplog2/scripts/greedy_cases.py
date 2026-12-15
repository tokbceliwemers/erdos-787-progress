"""Multi-start greedy deletion for (32,4) and (64,3) incumbents from exact_mu2.json."""
import json, os, random, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_mu2 import exact_alpha, BASE
data=json.load(open(os.path.join(BASE,"results","exact_mu2.json")))
def getY(N,B):
    for r in data:
        if r.get("N")==N and r.get("B")==B and r.get("method")=="direct" and "Y" in r:
            return list(r["Y"])
    raise SystemExit(f"no incumbent {N} {B}")
out=[]
for (N,B) in [(32,4),(64,3)]:
    Y0=getY(N,B); best=None; t0=time.time()
    starts=[Y0, [s for s in range(1,2*N-2) if s%2==0]]
    for si,st in enumerate(starts):
        for seed in range(20):
            rng=random.Random(7000+seed); order=list(st); rng.shuffle(order); cur=list(st)
            for s in order:
                trial=[x for x in cur if x!=s]
                al,ast,_=exact_alpha(N,trial,tlimit=30.0)
                if al is not None and al<=B: cur=trial
            if best is None or len(cur)<len(best): best=cur
            print(f"N={N} B={B} start{si} seed={seed} |Y|={len(cur)} best={len(best)} t={time.time()-t0:.0f}s",flush=True)
    al,ast,_=exact_alpha(N,best)
    out.append({"N":N,"B":B,"method":"greedy_multi_best","Y":sorted(best),"upper_count":len(best),
                "density_upper":len(best)/(2*N-3),"verified_alpha":al,"verify_status":ast})
    print(" BEST",N,B,len(best),al)
json.dump(out,open(os.path.join(BASE,"results","greedy_incumbents2.json"),"w"),indent=1)
