"""1D opposite-ray graph for overlap towers. Exact alpha (CP-SAT) on ray vertices 1..N_i.
Vertices m (offset -m*delta_i from centre, 1D c=+c1).
Pair (m,m') edge iff exists t=0,1,2 (and t<=T-i handled by caller via targets list)
  offset_t in target lattice and |offset_t|<=rho_{i+t}, where
  t=0: c1-(m+m')delta_i
  t=1: -(m+m')delta_i/2
  t=2: -c1/2-(m+m')delta_i/4
Target lattice delta_{i+t} Z (1D). All params Fractions.
This is a *restriction* graph: alpha_ray <= alpha(full host) is FALSE in general;
edges here are exactly full-host edges among ray points (sum of two ray points is on ray line),
so an independent set in full host restricted... : alpha(full) >= alpha(ray induced subgraph).
"""
from fractions import Fraction
import math
from ortools.sat.python import cp_model

def exact_alpha(n, edges, tl=20):
    m=cp_model.CpModel(); x=[m.NewBoolVar(f"x{i}") for i in range(n)]
    for u,v in edges: m.Add(x[u]+x[v]<=1)
    m.Maximize(sum(x)); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_search_workers=8
    st=s.Solve(m); return (int(round(s.ObjectiveValue())) if st in (cp_model.OPTIMAL,cp_model.FEASIBLE) else None), s.StatusName(st)

def ray_edges(N, delta, c1, targets):
    # targets: list of (t, delta_t, rho_t); t=0..2 present in list
    edges=[]
    for a in range(1,N+1):
        for b in range(a+1,N+1):
            s=a+b; hit=False
            for (t,dt,rho) in targets:
                if t==0: off=c1-s*delta
                elif t==1: off=-s*delta/2
                elif t==2: off=-c1/2-s*delta/4
                else: raise ValueError
                if abs(off)<=rho and (off/dt).denominator==1:
                    hit=True; break
            if hit: edges.append((a-1,b-1))
    return edges

def analyze(name,c1,deltas,rhos):
    print(f"--- {name} c1={c1} deltas={deltas} rhos={rhos}")
    T=len(deltas)
    for i in range(T):
        N=int(rhos[i]/deltas[i])
        targets=[]
        for t in range(0,3):
            if i+t<T: targets.append((t,deltas[i+t],rhos[i+t]))
        e=ray_edges(N,deltas[i],Fraction(c1),targets)
        val,st=exact_alpha(N,e,20)
        print(f" i={i} N={N} targets={[t for t,_,_ in targets]} alpha_ray={val} ({st}) alpha/N={val/N:.3f} edges={len(e)}")

R=Fraction(100)
# periodic patterns embedded in finite T=6 (targets truncated at end; interior i=0..3 comparable)
for c1 in [150,175,190]:
    analyze("alt delta 1,2 rho=R",c1,[Fraction(1),Fraction(2)]*3,[R]*6)
    analyze("const delta1 rho=R",c1,[Fraction(1)]*6,[R]*6)
    analyze("coarse 1,2,4,8,16,32 (rho=R)",c1,[Fraction(2)**k for k in range(6)],[R]*6)
    analyze("alt delta, rho shrink 100,90,80...",c1,[Fraction(1),Fraction(2)]*3,[Fraction(x) for x in [100,90,80,70,60,50]])
    analyze("alt delta, rho i+1 tiny pattern",c1,[Fraction(1),Fraction(2),Fraction(1),Fraction(2),Fraction(1),Fraction(2)],[Fraction(x) for x in [100,100,5,100,5,100]])
