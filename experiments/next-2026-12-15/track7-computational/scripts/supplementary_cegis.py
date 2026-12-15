"""Supplementary: POS64 n=21 k=5 (one below best-so-far 6) CEGIS with incumbent hint.
Appends to results/exact_decisions.json. TIMEOUT = inconclusive."""
import sys, os, json, time
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from cegis import cegis
from core import exact_alpha_bb
base=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
S=json.load(open(os.path.join(base,"results","search_results.json")))
hint=S["universes"]["POS64"]["per_n"]["21"]["best"]["host"]
res=cegis(list(range(1,65)),21,5,max_iter=3000,per_iter_time=15.0,total_time=120.0,seed=1,workers=8,hint=hint,log=False)
hist=res.get("history",[])
rec={"method":"CEGIS CP-SAT (lazy clauses)","U":[1,64],"n":21,"k":5,"status":res["status"],"host":res.get("host"),"iterations":res.get("iterations"),"clauses":res.get("clauses"),"elapsed_sec":res.get("elapsed"),"best_candidate_alpha_seen":min([h.get("candidate_alpha") for h in hist if h.get("candidate_alpha") is not None],default=None),"hint_host":hint,"note":"supplementary run after main exact_decisions batch"}
if rec["host"]: rec["alpha_verified_BB"]=exact_alpha_bb(rec["host"])[0]
EX=json.load(open(os.path.join(base,"results","exact_decisions.json"))); EX.append(rec)
json.dump(EX,open(os.path.join(base,"results","exact_decisions.json"),"w"),indent=2)
print(json.dumps(rec,indent=2))
