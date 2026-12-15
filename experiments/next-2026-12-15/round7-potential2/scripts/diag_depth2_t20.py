import sys, os, json, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R6=os.path.join(ROOT,"..","round6-cellcharge","instances")
data=json.load(open(os.path.join(R6,"layered_depth2_t20.json")))
A=sorted(set(data["A"])); print("n",len(A),"max",A[-1],flush=True)
t0=time.time(); A2,Aset,idx,edges,adj=build_graph(A); print("graph edges",len(edges),"time",time.time()-t0,flush=True)
desc=greedy_desc(A); asc=greedy_asc(A); print("desc",len(desc),"asc",len(asc),flush=True)
best=asc
t0=time.time(); ex=exact_alpha_cpsat(A,timelimit_sec=180,hint_values=best); print("CP",ex["status"],ex["alpha"],ex["bound"],"time",time.time()-t0,flush=True)
if ex["witness"]: verify_independent(A,ex["witness"]); print("witness verified",len(ex["witness"]))
rec={"name":"layered_depth2_t20","n":len(A),"edges":len(edges),"k_desc":len(desc),"asc":len(asc),
     "cpsat_status":ex["status"],"cpsat_alpha":ex["alpha"],"cpsat_bound":ex["bound"],
     "alpha_over_n":ex["alpha"]/len(A) if ex["alpha"] else None,"alpha_over_sqrtn":ex["alpha"]/math.sqrt(len(A)) if ex["alpha"] else None}
json.dump(rec,open(os.path.join(ROOT,"results","diag_depth2_t20.json"),"w"),indent=1)
print(rec)
