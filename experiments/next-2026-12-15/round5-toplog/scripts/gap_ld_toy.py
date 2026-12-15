"""Toy mechanism check (NOT asymptotic evidence): fixed interval I, B small.

I = {0,...,n-1}, U ranges over (B+1)-subsets.  Y random Bernoulli(eps) on
distinct-pair sums of I.  Compare:
  - exact union-bound sum  S = sum_U (1-eps)^{|Mid(U)|}  (= E[#independent U]),
  - Monte Carlo estimate of Pr[alpha_I > B] = Pr[exists independent U].
S >> Pr illustrates first-moment domination by rare Y patterns (the events
for U sharing an interval are strongly correlated), i.e. why a union bound
over U cannot prove sufficiency at eps ~ (log|C|)/B when B >> log|C|, even
though Pr[alpha_I>B] per fixed interval may still be tiny.
Writes ../results/gap_ld_toy.json
"""
import itertools, json, math, os, random

def run(n,B,eps,trials,seed=20261215):
    rng=random.Random(seed)
    pts=list(range(n))
    sums_sorted=sorted({a+b for a,b in itertools.combinations(pts,2)})
    sidx={s:i for i,s in enumerate(sums_sorted)}; M=len(sums_sorted)
    masks=[]; sizes=[]
    for U in itertools.combinations(pts,B+1):
        m=0
        for a,b in itertools.combinations(U,2): m|=1<<sidx[a+b]
        masks.append(m); sizes.append(bin(m).count("1"))
    S=sum((1-eps)**k for k in sizes)
    hits=0
    for _ in range(trials):
        ym=0
        for i in range(M):
            if rng.random()<eps: ym|=1<<i
        for m in masks:
            if m & ym == 0: hits+=1; break
    p=hits/trials
    se=math.sqrt(max(p*(1-p),0)/trials)
    return {"n_interval":n,"B":B,"eps":eps,"|Mid(I)|":M,"num_U":len(masks),
            "union_sum_S_E_num_indep_U":S,"trials":trials,
            "mc_Pr_alpha_gt_B":p,"mc_se":se}

out=[]
for n,B,eps,trials in [(16,4,0.35,20000),(16,4,0.5,20000),(20,5,0.4,3000)]:
    r=run(n,B,eps,trials); print(r,flush=True); out.append(r)
base=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results")
path=os.path.join(base,"gap_ld_toy.json")
json.dump(out,open(path,"w"),indent=1)
print("wrote",path)
