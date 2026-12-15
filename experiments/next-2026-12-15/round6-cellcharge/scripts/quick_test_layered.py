import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layered import *
from cell_lib import step_stats

for s in [12,20,30,40]:
    M0=s**6
    rng=random.Random(1000+s)
    S=random_S(s,M0,rng)
    D=sorted({u-v for u in S for v in S if u>v})
    # choose p near M0/3 not in D: try offsets
    base=M0//3
    p=base
    Dset=set(D)
    while p in Dset: p+=1
    A,info=build_sequential(S,D,[[p]])
    valid=info["valid"]; lc=[(pp,cell) for pp,li,cell in valid]
    ver=verify_claimed(A,S,[pp for pp,_ in lc],lc)
    st=step_stats(A)
    row=[r for r in st["rows"] if r["b_next"]==p][0]
    print(f"s={s} M0={M0} |D|={len(D)} C(s,2)={s*(s-1)//2} E_s={s*(s-1)//2-len(D)} n={st['n']} k={st['k']} c_p={row['c_next']} q={row['q']} E_i={row['E_i']} excess_open={row['excess_open']} P={row['P_size']} N={row['N_size']} E_next={row['E_next']} ver={ver}")
    print("  max_excess_open", st["max_excess_open"], "sumc", st["sumc"], "C(k,2)", st["C_k_2"])
