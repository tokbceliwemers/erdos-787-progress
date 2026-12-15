import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
A=sorted(json.load(open(os.path.join(ROOT,"..","round6-cellcharge","instances","layered_depth2_t16.json")))["A"])
A2,Aset,idx,edges,adj=build_graph(A)
ch=succ_chain_depths(A); depth=ch["depth"]
shown=0
for (i,j) in edges:
    di,dj=depth[A[i]],depth[A[j]]
    if di==1 and dj==1 and shown<15:
        print("edge",A[i],A[j],"sum",A[i]+A[j],"scale sum/L", (A[i]+A[j])/A[-1]); shown+=1
# distribution of sums for (1,1) edges by which depth is sum element
from collections import Counter
cnt=Counter()
for (i,j) in edges:
    di,dj=depth[A[i]],depth[A[j]]; s=A[i]+A[j]
    cnt[((di,dj),depth.get(s,'?'))]+=1
for k in sorted(cnt,key=str): print(k,cnt[k])
