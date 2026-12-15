import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layered import *
from cell_lib import step_stats

def run_depth1(s,L,seed):
    M0=(s*L)**4  # huge enough? test collisions/exclusions observed via verify
    t0=time.time()
    A,info=build_depth1_multi(s,L,M0,seed)
    seq=info["seq"]; lc=[]
    for level in seq["level_cells"]:
        for p,cell in level: lc.append((p,cell))
    ver=verify_claimed(A,info["S"],[p for p,_ in lc],lc)
    st=step_stats(A)
    print(f"D1 s={s} Lreq={L} validpicks={len(lc)} M0={M0} n={st['n']} k={st['k']} sumc={st['sumc']} Ck2={st['C_k_2']} ratio={st['sumc']/st['C_k_2']:.3f} maxexcess_open={st['max_excess_open']} time={time.time()-t0:.1f}s ver={ver}")
    return st

def run_depth2(s,L1,L2,seed):
    M0=(s*L1*L2)**3
    t0=time.time()
    A,info=build_depth2(s,L1,L2,M0,seed)
    seq=info["seq"]; lc=[]
    for level in seq["level_cells"]:
        for p,cell in level: lc.append((p,cell))
    ver=verify_claimed(A,info["S"],[p for p,_ in lc],lc)
    st=step_stats(A)
    tot1=sum(len(c) for _,c in seq["level_cells"][0]); tot2=sum(len(c) for _,c in seq["level_cells"][1]) if len(seq["level_cells"])>1 else 0
    print(f"D2 s={s} L1={L1} L2={L2} valid={len(lc)} M0={M0} n={st['n']} k={st['k']} sumc={st['sumc']} Ck2={st['C_k_2']} ratio={st['sumc']/st['C_k_2']:.3f} L1cells={tot1} L2cells={tot2} maxexcess={st['max_excess_open']} time={time.time()-t0:.1f}s")
    return st

for s,L in [(20,20),(30,30)]:
    run_depth1(s,L,2000+s)
run_depth2(16,16,16,3000)
run_depth2(20,20,20,3001)
