import sys,time
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb, edge_count
from heuristic import *

print("structured sym sweep")
best={}
for c in range(2,13):
 for step in (1,2,3):
  for t in range(0,8):
   for L in (0,12,15,18,21,24,27,30,32):
    A=core_shell_sym(c,step,t,L); n=len(A)
    if 8<=n<=24:
        a,w=exact_alpha_bb(A)
        if n not in best or a<best[n][0] or (a==best[n][0] and edge_count(A)>edge_count(best[n][1])):
            best[n]=(a,A,w)
for n in sorted(best): print(n,best[n][0],best[n][1],"edges",edge_count(best[n][1]))

print("\nstructured pos sweep")
bestp={}
for c in range(2,20):
 for step in (1,2,3,4):
  for t in range(0,12):
   for L in (0,20,24,32,40,48,56,64):
    A=[v for v in core_shell_pos(c,step,t,L) if v<=64]; n=len(A)
    if 8<=n<=24 and c+ (t*step if t else 0) <=64:
        a,w=exact_alpha_bb(A)
        if n not in bestp or a<bestp[n][0] or (a==bestp[n][0] and edge_count(A)>edge_count(bestp[n][1])):
            bestp[n]=(a,A,w)
for n in sorted(bestp): print(n,bestp[n][0],bestp[n][1],"edges",edge_count(bestp[n][1]))

print("\nanneal sym32 unseeded 6s each")
for n in [13,21,24]:
    r=anneal(list(range(-32,33)),n,seed=7,seconds=6)
    print(n,r["alpha"],r["host"],"edges",r["edges"],"evals",r["evals"])
    r2=anneal(list(range(-32,33)),n,seed=7,seconds=6,init=centred_interval(n))
    print(" centred-seed",n,r2["alpha"],r2["host"],"edges",r2["edges"],"evals",r2["evals"])

print("\nanneal pos64")
for n in [13,21,24]:
    r=anneal(list(range(1,65)),n,seed=7,seconds=6)
    print(n,r["alpha"],r["host"],"edges",r["edges"],"evals",r["evals"])
    init=list(range(1,n+1))
    r2=anneal(list(range(1,65)),n,seed=7,seconds=6,init=init)
    print(" interval-seed",n,r2["alpha"],r2["host"],"edges",r2["edges"],"evals",r2["evals"])
