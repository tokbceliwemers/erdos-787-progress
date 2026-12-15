import sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for t1 in [20,50]:
    d=json.load(open(os.path.join(ROOT,"instances",f"twoband_Zrand{t1}_L800.json")))
    A=sorted(d["A"]); A2,Aset,idx,edges,adj=build_graph(A); n=len(A)
    best=10**9; bestblocks=None
    rng=random.Random(99)
    for trial in range(300):
        order=list(range(n)); rng.shuffle(order)
        nb,blocks=clique_cover_greedy(A,adj,order=order)
        if nb<best: best=nb; bestblocks=blocks
    # also asc/desc
    for order in [list(range(n)),list(range(n-1,-1,-1))]:
        nb,blocks=clique_cover_greedy(A,adj,order=order)
        if nb<best: best=nb; bestblocks=blocks
    verify_clique_partition(A,bestblocks)
    print(f"Zrand{t1} best clique cover over 302 orders = {best} (need <100 to certify t2>2alpha; t2={200 if t1==20 else 199})")
    json.dump({"A":A,"clique_blocks":bestblocks,"num_blocks":best,"t1_param":t1},open(os.path.join(ROOT,"instances",f"twoband_Zrand{t1}_cliquecover.json"),"w"),indent=1)
