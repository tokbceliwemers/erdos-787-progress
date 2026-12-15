"""Product-modulus B_S closed form + B_s spot checks at toy scale.
B_s exact via residue counts (numpy bincount). For S=prod p_i > N:
 residues mod S in [1,N] are singletons, F_rho in {0,1}, so
 B_S = 2*|F|*min(N/(2S)+1, 2A) + 2*(S-|F|)*min(N/(2S)+1, A)   (closed form)
"""
import json, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "product.json")

def B_s(F, N, s, A):
    counts = np.bincount(np.asarray(F) % s, minlength=s)
    cap = N/(2*s) + 1.0
    return float((2*np.minimum(cap, A*(counts+1.0))).sum())

def union_ap(N, primes):
    F=set()
    for p in primes: F.update(range(1, N+1, p))
    return sorted(F)

results=[]
# crossover toy from round3 (k=4, primes 31..43, N=30000, A=6)
N=30000; primes=[31,37,41,43]; A=6.0
F=union_ap(N,primes); n=len(F); budget=n/(4*A)
S=1
for p in primes: S*=p
capS=N/(2*S)+1.0
B_S_closed = 2*n*min(capS,2*A) + 2*(S-n)*min(capS,A)
rec={"case":"crossover_k4","N":N,"primes":primes,"n":n,"A_cap":A,"budget":budget,"S_product":S,
 "B_S_closed_form":B_S_closed, "B_S_over_2n":B_S_closed/(2*n),
 "min_Bs_over_budget": min(B_s(F,N,s,A) for s in range(2,int(budget)+1)),
 "B_at_pairwise_products_over_2n": {f"{primes[i]}x{primes[j]}": B_s(F,N,primes[i]*primes[j],A)/(2*n) for i in range(4) for j in range(i+1,4)},
 "note":"pairwise products p_i p_j ~1200-1771 exceed budget 128 here (toy crossover); B_S closed form uses S>N singleton residues"}
results.append(rec); print(rec)

# fixed-density toy k=4 (round3 kap case A): recheck min B_s and closed-form B_S
N=2000000; primes=[401,409,419,421]; A=2.154434690031884
F=union_ap(N,primes); n=len(F); budget=n/(4*A)
S=1
for p in primes: S*=p
capS=N/(2*S)+1.0
B_S_closed = 2*n*min(capS,2*A) + 2*(S-n)*min(capS,A)
vals=[(B_s(F,N,s,A),s) for s in range(2,int(budget)+1)]
best=min(vals)
rec={"case":"fixed_density_k4","N":N,"primes":primes,"n":n,"A_cap":A,"budget":budget,"S_product":S,
 "B_S_closed_form":B_S_closed, "B_S_over_2n":B_S_closed/(2*n),
 "min_Bs_over_budget":best[0], "argmin_s":best[1], "min_Bs_over_2n":best[0]/(2*n),
 "note":"S >> N, closed form exact for singleton residues mod S"}
results.append(rec); print(rec)

with open(OUT,"w") as f: json.dump(results,f,indent=2)
print("wrote",OUT)
