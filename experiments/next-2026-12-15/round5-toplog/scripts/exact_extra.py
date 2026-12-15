"""Extra exact cases beyond the main grid (1-D trend + B growing with |C|).
Reuses exact_mu.solve_case.  Usage: python exact_extra.py
Writes ../results/exact_extra.json
Cases: (64,B=2),(64,B=3) [direct CP-SAT, may be slow];
(32,B=4),(32,B=6),(16,B=4),(16,B=6) [B growing with |C| regime diagnostic].
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_mu import solve_case

cases = [((64,),2), ((64,),3), ((32,),4), ((32,),6), ((16,),4), ((16,),6), ((8,8),3)]
out=[]
base=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
path=os.path.join(base,"results","exact_extra.json")
for ms,B in cases:
    print(f"extra case C={ms} B={B} ...", flush=True)
    r = solve_case(ms, B, 240)
    print(" ->", {k:r.get(k) for k in ("mu_count","mu_density_Midstar","solver_status","incumbent_upper_bound","solver_best_objective_bound")}, flush=True)
    out.append(r)
    json.dump(out,open(path,"w"),indent=1)  # incremental
print("wrote",path)
