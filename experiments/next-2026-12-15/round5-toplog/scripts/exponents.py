"""Analytic exponent checks for TOPLOG.md (no solver).

A) Singleton central-sum construction: for box C=prod[0,m_i-1], sigma*=(m_i-1)_i.
   Pairing a <-> sigma*-a is an involution on C; alpha for Y={sigma*} equals
   ( |C| + #fixed ) / 2 where fixed = points with 2a=sigma* (1 if all m_i odd,
   else 0).  Hence mu_count=1 whenever B >= ceil(|C|/2) (and B<|C|).

B) Interval-subset counting lower bound (1-D): subsets U of size B+1 inside an
   interval I of f(B+1) consecutive points have |Mid(U)| <= 2f(B+1) (D~2f).
   Partitioning [N] into disjoint blocks of length f(B+1) gives
   >= floor(N/(f(B+1))) * C(f(B+1), B+1) DISTINCT such U.
   log-count ~ log N + B * H_f  vs union-bound budget eps*D*B = K*D*log N
   at eps = K (log N)/B.  Shows the counting bound (star) needed for the
   naive union bound is FALSE when B >> log N and a line of length fB exists.

C) Thin box [4]^s: sub-boxes varying t coordinates have |W|=4^t, |Mid(W)|=7^t;
   minimal D over sub-boxes with |W|>=beta grows like beta^{log_4(7/4)}.

Writes ../results/exponents.json
"""
import json, math, os
from math import lgamma

def logC(n,k):
    return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)

out = {}
# A singleton
sing=[]
for ms in [(16,),(32,),(8,8),(4,4),(4,4,4),(8,8,8),(2,2,2),(5,),(5,5)]:
    N=math.prod(ms)
    fixed=1 if all(m%2==1 for m in ms) else 0
    alpha=(N+fixed)//2
    sing.append({"C_sides":ms,"|C|":N,"fixed_points":fixed,"alpha_singleton_central":alpha,
                 "ceil_|C|/2":math.ceil(N/2)})
out["singleton"] = sing
# B interval subsets, regime log|C|=lam, B=lam^3
rows=[]
for lam in (10,20,40):
    B=lam**3; logN=lam
    for f in (3,4,5):
        nI=f*(B+1)
        logcount=(logN-math.log(nI))+logC(nI,B+1)  # disjoint blocks: N/L blocks, log(N/L)=lam-log L
        D=2*f  # |Mid(U)| <= D*(B+1) roughly, budget eps*D*B with eps=K logN/B
        for K in (2,5):
            budget=K*D*logN
            rows.append({"regime":"1D interval, B=lam^3","lam":lam,"B":B,"f":f,"D~2f":D,"K":K,
                         "log_count_lower_bound":logcount,"union_budget_eps_D_B":budget,
                         "ratio_logcount_over_budget":logcount/budget})
out["interval_subsets_1d"]=rows
# C thin box
rows2=[]
for s in (10,20,40):
    N=4**s
    for beta_exp,beta in [("beta=lam^3, lam=s*ln4", int(round((s*math.log(4))**3))), ("beta=|C|/2", N//2)]:
        t=math.ceil(math.log(beta)/math.log(4)) if beta>1 else 1
        Dsub=(7**t)/beta
        rows2.append({"regime":"thin box [4]^s","s":s,"beta_label":beta_exp,"beta":beta,
                      "t_min_subbox":t,"D_min_subbox_approx":Dsub})
out["thin_box_subbox_D"]=rows2
# AP family union bound (1D): #APs of length B+1 in [N] ~ N^2/(2B); log ~2logN - log(2B)
rows3=[]
for lam in (10,20,40):
    B=lam**3
    rows3.append({"lam":lam,"B":B,"log_num_APs_approx":2*lam-math.log(2*B),
                  "union_budget_eps_times_2B_K=2":2*2*lam,"union_budget_K=5":5*2*lam})
out["ap_family"]=rows3

base=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"results")
os.makedirs(base,exist_ok=True)
path=os.path.join(base,"exponents.json")
json.dump(out,open(path,"w"),indent=1)
print("singleton examples:")
for r in sing: print(r)
print("\ninterval subsets (B=lam^3): logcount vs budget")
for r in rows:
    if r["K"]==5: print(r)
print("\nthin box:")
for r in rows2: print(r)
print("\nAP family:")
for r in rows3: print(r)
print("wrote",path)
