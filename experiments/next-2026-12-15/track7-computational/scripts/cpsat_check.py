"""CP-SAT exact alpha re-check for every best host in search_results.json.
Records solver status OPTIMAL/FEASIBLE + bound + witness, per Task 1."""
import sys, os, json, time
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import cpsat_alpha
base_dir=r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational"
with open(os.path.join(base_dir,"results","search_results.json")) as f: S=json.load(f)
out=[]
for uname in ("SYM32","POS64"):
    for n in range(8,25):
        best=S["universes"][uname]["per_n"][str(n)]["best"]; A=best["host"]
        t0=time.time(); a,w,status,bound=cpsat_alpha(A,time_limit=30.0,workers=8); dt=time.time()-t0
        rec={"universe":uname,"n":n,"A":A,"reported_M_BB":best["alpha"],"cpsat_alpha":a,"cpsat_witness":list(w) if w else [],"cpsat_status":status,"cpsat_bound":bound,"seconds":dt,"agree":(a==best["alpha"])}
        out.append(rec); print(uname,n,"BB",best["alpha"],"CP-SAT",a,status,"bound",bound,f"{dt:.2f}s agree={a==best['alpha']}",flush=True)
with open(os.path.join(base_dir,"results","cpsat_alpha_check.json"),"w") as f: json.dump(out,f,indent=2)
print("all agree:",all(r["agree"] for r in out),"optimal count:",sum(1 for r in out if r["cpsat_status"]=="OPTIMAL"),"/",len(out))
