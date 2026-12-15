import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
from test_cell_bound import cell_counts
for c in [8,16,32,64,128,256]:
    for J in [1,2,3,5,7,9]:
        A=dyadicJ(c,J); p=profile(A); cc=cell_counts(p["A"],p["B"])
        k=p["k"]; print(f"c={c} J={J} n={p['n']} k={k} sumc={sum(cc)} Ck2={k*(k-1)//2} ratio={sum(cc)/(k*(k-1)/2):.3f} maxc_i/(i)={max(cc[i]/(i+1) for i in range(k)):.2f}")
