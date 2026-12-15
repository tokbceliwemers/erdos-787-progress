import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from collections import Counter
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for name in ["layered_depth2_t16","layered_single_s20"]:
    path=os.path.join(ROOT,"..","round6-cellcharge","instances",f"{name}.json")
    A=sorted(json.load(open(path))["A"])
    A2,Aset,idx,edges,adj=build_graph(A)
    ch=succ_chain_depths(A); depth=ch["depth"]
    # first blocker edges
    A_,Aset_,B,Bset,fb,c=cells_and_fb(A)
    fb_edges=set()
    for a,f in fb.items():
        u,v=sorted([idx[a],idx[B[f]]]); fb_edges.add((u,v))
    cnt=Counter(); cnt_fb=Counter()
    for (i,j) in edges:
        di,dj=sorted([depth[A[i]],depth[A[j]]]); cnt[(di,dj)]+=1
        if (i,j) in fb_edges: cnt_fb[(di,dj)]+=1
    print(name,"n",len(A),"edges",len(edges),"fb_edges",len(fb_edges))
    print(" by depth pair:",dict(sorted(cnt.items())))
    print(" fb by depth:",dict(sorted(cnt_fb.items())))
    print(" depth sizes:",ch["by_depth"])
