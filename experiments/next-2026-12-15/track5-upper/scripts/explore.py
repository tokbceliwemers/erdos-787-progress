"""Exploratory numerics for Track 5. Heuristic labels in output.
Exact alpha via CP-SAT where feasible (OPTIMAL status checked).
"""
import itertools, math, random
from fractions import Fraction

def exact_alpha(n, edges, time_limit=30):
    # vertices 0..n-1, edges list of (u,v)
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    for u,v in edges:
        m.Add(x[u]+x[v] <= 1)
    m.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(m)
    val = int(round(solver.ObjectiveValue())) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return val, status, solver.StatusName(status)

def graph_alpha_from_host(A):
    # A list of hashable points (ints/Fractions/tuples) in Z^d or Z; edge distinct x,y if x+y in Aset
    Aset = set(A)
    n=len(A)
    edges=[]
    # index map for sum lookup: use dict point->idx (points distinct assumed)
    idx={p:i for i,p in enumerate(A)}
    for i,x in enumerate(A):
        for j in range(i+1,n):
            y=A[j]
            if isinstance(x,tuple):
                s=tuple(a+b for a,b in zip(x,y))
            else:
                s=x+y
            if s in Aset:
                edges.append((i,j))
    return edges

def report(name, A):
    A=list(dict.fromkeys(A))  # dedupe preserve
    edges=graph_alpha_from_host(A)
    val,status,sname=exact_alpha(len(A),edges,20)
    print(f"{name}: n={len(A)} edges={len(edges)} alpha={val} status={sname} logn/log^2(2a)=", end="")
    if val and val>=1:
        print(f"{math.log(len(A))/ (math.log(2*val)**2):.3f}")
    else:
        print("NA")
    return val

print("=== 1D layered towers: A_i = 2^i(c + m*delta_i), |m|<=N_i ===")
def tower1d(c,R,deltas,rhos):
    A=[]
    seen=set()
    for i,(d,rho) in enumerate(zip(deltas,rhos)):
        # d,rho Fractions; m integer with |m*d|<=rho
        mmax=int(rho/d)
        for mm in range(-mmax,mmax+1):
            pt=(2**i)*(Fraction(c)+mm*d)
            if pt not in seen:
                seen.add(pt); A.append(pt)
    return A

R=Fraction(12)
for cval,label in [(18,"c=1.5R overlap"),(30,"c=2.5R"),(100,"c>8R separated")]:
    for pat,deltas in [
        ("const1",[Fraction(1)]*4),
        ("alt1,2",[Fraction(1),Fraction(2),Fraction(1),Fraction(2)]),
        ("coarse1,2,4,8",[Fraction(1),Fraction(2),Fraction(4),Fraction(8)]),
        ("fine1,.5,.25,.125",[Fraction(1),Fraction(1,2),Fraction(1,4),Fraction(1,8)]),
    ]:
        rhos=[R]*len(deltas)
        report(f"1D {label} {pat}", tower1d(cval,R,deltas,rhos))

print()
print("=== 2D separated ball towers (Euclidean) small ===")
def tower2d(cval,Rsq_list,deltas):
    # points in Z^2 scaled? Use integer lattice delta=1, layers 2^i(c+B_i), B_i={x in Z^2:||x||^2<=Rsq_i}
    # delta pattern applied as lattice spacing scaled fractions
    A=[]; seen=set()
    for i,(rsq,d) in enumerate(zip(Rsq_list,deltas)):
        # coords = m*d, m integer, (md)^2 sum <= rsq
        lim=int(math.isqrt(rsq*4))+2  # safe bound in m units? use Fraction check loop
        mmax=int(Rsq_list[0]**0.5/ float(d))+2
        for mx in range(-mmax,mmax+1):
            for my in range(-mmax,mmax+1):
                x=Fraction(mx)*d; y=Fraction(my)*d
                if x*x+y*y<=rsq:
                    pt=tuple((2**i)*(Fraction(cval)+coord) if k==0 else (2**i)*coord for k,coord in enumerate([x,y]))
                    # c vector = (cval,0)
                    if pt not in seen:
                        seen.add(pt); A.append(pt)
    return A

for pat,rsqs,deltas in [
    ("R2=50 const",[50,49,48,47],[Fraction(1)]*4),
    ("R2=50 alt",[50,49,48,47],[Fraction(1),Fraction(2),Fraction(1),Fraction(2)]),
    ("R2 shrink fast",[50,40,25,9],[Fraction(1)]*4),
]:
    report(f"2D sep c=100 {pat}", tower2d(100,rsqs,deltas))
    report(f"2D overlap c=10 (R~7.07,c~1.4R) {pat}", tower2d(10,rsqs,deltas))

print()
print("=== Product hosts A1 x A2 embedded base B ===")
def product_host(A1,A2,B):
    return [a+B*b for a in A1 for b in A2]
for m in [4,6,8]:
    A1=list(range(1,m+1)); A2=list(range(1,m+1))
    report(f"product intervals m={m} (sqrt n lower bound={m})", product_host(A1,A2,10*m))
for A1,A2 in [([1,2,4,8],[1,3,5,7,9]), ([2,3,5,7,11],[1,4,9,16])]:
    report(f"product {A1}x{A2}", product_host(A1,A2,1000))

print()
print("=== Cyclic random host Z_p, density 1/2, vs integer lift ===")
def cyclic_alpha(p,Aset):
    A=sorted(Aset); n=len(A); idx={a:i for i,a in enumerate(A)}; edges=[]
    for i,x in enumerate(A):
        for j in range(i+1,n):
            if (x+A[j])%p in Aset:
                edges.append((i,j))
    return exact_alpha(n,edges,20)
def int_alpha(Aset):
    A=sorted(Aset); edges=graph_alpha_from_host(A); return exact_alpha(len(A),edges,20)

random.seed(20261215)
for p in [61,101]:
    for trial in range(3):
        Aset={x for x in range(p) if random.random()<0.5}
        val,st,sn=cyclic_alpha(p,Aset)
        ival,ist,isn=int_alpha(Aset)
        tophalf=len([x for x in Aset if x>p//2])
        print(f"p={p} trial={trial} |A|={len(Aset)} alpha_cyc={val}({sn}) alpha_int_lift={ival}({isn}) |A cap top-half|={tophalf} (lower bd alpha_int)")
