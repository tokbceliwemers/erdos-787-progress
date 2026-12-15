import sys, random, time
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import *

known={
3:[-1,0,1],7:[-3,-2,-1,0,1,2,3],13:[-9,-6,-5,-4,-3,-1,0,1,2,3,5,7,8],
21:[-15,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,15],
31:[-30,-18,-16,-14,-12,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,12,14,16,18,30],
}
for n,A in known.items():
    t=time.time(); a,w=exact_alpha_bb(A); print("known",n,"BB",a,w,"t",round(time.time()-t,3),"edges",edge_count(A))
    t=time.time(); a2,w2,st2,bd2=cpsat_alpha(A,10); print("  cpsat",a2,(w2,st2,bd2),"t",round(time.time()-t,3))
    if n<=21:
        t=time.time(); a3,w3=brute_alpha_by_combinations(A); print("  brutecomb",a3,w3,"t",round(time.time()-t,3))

print("\nintervals positive [1..n]")
for n in [8,13,16,21,24]:
    A=list(range(1,n+1)); print(n, exact_alpha_bb(A), "edges",edge_count(A))
print("\nintervals symmetric [-m..m] sizes odd")
for m in [4,6,10]:
    A=list(range(-m,m+1)); print(len(A), exact_alpha_bb(A), "edges",edge_count(A))

print("\nshifted symmetric known (positive shift +32) same shape")
for n,A in known.items():
    B=[v+32 for v in A]; print(n, exact_alpha_bb(B)[0])
print("\nabsolute values / positive parts?")
for n,A in known.items():
    print(n, A)

print("\nrandom hosts")
rng=random.Random(1)
for univ_name, univ in [("pos64",list(range(1,65))),("sym32",list(range(-32,33)))]:
    for n in [13,21,24]:
        vals=[]
        for trial in range(20):
            A=sorted(rng.sample(univ,n)); vals.append(exact_alpha_bb(A)[0])
        print(univ_name,n,"min",min(vals),"median",sorted(vals)[10],"max",max(vals))
