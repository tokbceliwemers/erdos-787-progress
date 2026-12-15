"""Verify abstract band sequences satisfy (B) and pairwise Delta bounds, with sum >> m^2.
Bounds derived in POTENTIAL2.md Sec.5:
 (B)    t_j <= m*(t_{j-1}+1), t_1<=m   [t_0:=0]
 (PAIR) t_j+t_{j+1} <= m*(t_{j-1}+2*t_j+2)  from Delta(U_j)<=t_{j-1}+2*t_j+1 and alpha(U_j)<=m
        (with t_0=0, and for j=1 interpret t_0=0)
Interval length: choose L >= max_j t_j * 2^{j-1} so each t_j fits in its dyadic interval.
"""
import json, os, math
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def check(name,ts,m):
    J=len(ts); okB=True; okP=True
    tprev=0
    for j,t in enumerate(ts):
        if j==0:
            if t>m: okB=False
        else:
            if t>m*(ts[j-1]+1): okB=False
    for j in range(len(ts)-1):
        tjm1=ts[j-1] if j>=1 else 0
        if ts[j]+ts[j+1] > m*(tjm1+2*ts[j]+2): okP=False
    L_needed=max(t*(2**j) for j,t in enumerate(ts))  # band j+1 interval length L/2^j >= t
    return {"name":name,"m":m,"J":J,"sum_t":sum(ts),"sum_over_m2":sum(ts)/(m*m),"okB":okB,"okPAIR":okP,"L_needed":L_needed,"ts_first":ts[:10]}

out=[]
for m in [10,20]:
    out.append(check(f"const_t=m_J=10m_m{m}",[m]*(10*m),m))
    out.append(check(f"const_t=m_J=m2_m{m}",[m]*(m*m),m))
    ts=[int(round(m**(j/2))) for j in range(1,2*6+1)]  # up to m^6
    out.append(check(f"geom_m^{{j/2}}_m{m}",ts,m))
    # t_j = m for j<=m, then doubling? check (B) allows t_{j}<=m(t_{j-1}+1) huge growth
    ts=[m]+[m*(m+1)]*3
    out.append(check(f"jump_m(m+1)_m{m}",ts,m))
for r in out: print(r)
json.dump(out,open(os.path.join(ROOT,"results","band_relaxation.json"),"w"),indent=1)
