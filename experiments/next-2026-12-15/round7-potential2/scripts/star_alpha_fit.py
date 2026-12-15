import json, math, os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def load(p):
    try: return json.load(open(os.path.join(ROOT,p)))
    except Exception as e: print("skip",p,e); return []
rows=[]
# potentials_fit has alpha for many, sumc derived: sumc = ratio*Ck2 ; also raw? compute from sumc_over_Ck2 and k: Ck2=k(k-1)/2
for r in load("results/potentials_fit.json"):
    if r.get("alpha") and r.get("alpha_status")=="OPTIMAL":
        k=r["k_desc"]; alpha=r["alpha"]; Ck2=k*(k-1)//2; sumc=round(r["sumc_over_Ck2"]*Ck2)
        rows.append({"name":r["name"],"n":r["n"],"k":k,"alpha":alpha,"sumc":sumc,
                     "sumc_over_Calpha2":sumc/(alpha*(alpha-1)//2) if alpha>1 else None,
                     "starstar2_slack":Ck2+k*(alpha-k)-sumc,
                     "n_over_alpha_alpha1_over2":r["n"]/(alpha*(alpha+1)/2)})
# diag exact all (saved instances)
for r in load("results/diag_exact_all.json"):
    # sumc not in this file; get from lengths? skip here, handled below via known jsons in R6? use potentials where available
    pass
for r in load("results/diag1_exact.json"):
    pass
# moderate exactify
for r in load("results/exactify_moderate.json"):
    if r.get("alpha") and r.get("alpha_status")=="OPTIMAL":
        rows.append({"name":"moderate_"+r["name"],"n":r["n"],"k":r["k_desc"],"alpha":r["alpha"],"sumc":r["sumc"],
                     "sumc_over_Calpha2":r["sumc_over_Calpha2"],"starstar2_slack":r["starstar2_slack"],
                     "n_over_alpha_alpha1_over2":r["n"]/(r["alpha"]*(r["alpha"]+1)/2)})
# cex band ratio: alpha known, k_desc=3a (s=a), sumc = a^2 (from R5: sumc=a^2)
for r in load("results/cex_band_ratio.json"):
    if r.get("alpha"):
        a=r["a"]; k=3*a; alpha=r["alpha"]; sumc=a*a
        rows.append({"name":f"cex_a{a}","n":r["n"],"k":k,"alpha":alpha,"sumc":sumc,
                     "sumc_over_Calpha2":sumc/(alpha*(alpha-1)//2),
                     "starstar2_slack":k*(k-1)//2+k*(alpha-k)-sumc,
                     "n_over_alpha_alpha1_over2":r["n"]/(alpha*(alpha+1)/2)})
# scaling hugeM: alpha optimal, sumc known, k known
for r in load("results/scaling_hugeM.json"):
    if r.get("alpha"):
        k=r["k_desc"]; alpha=r["alpha"]; sumc=r["sumc"]
        rows.append({"name":r["name"],"n":r["n"],"k":k,"alpha":alpha,"sumc":sumc,
                     "sumc_over_Calpha2":sumc/(alpha*(alpha-1)//2) if alpha>1 else None,
                     "starstar2_slack":k*(k-1)//2+k*(alpha-k)-sumc,
                     "n_over_alpha_alpha1_over2":r["n"]/(alpha*(alpha+1)/2)})
for r in sorted(rows,key=lambda x:-(x["sumc_over_Calpha2"] or 0)):
    print(f"{r['name']} n={r['n']} k={r['k']} alpha={r['alpha']} sumc={r['sumc']} sumc/C(alpha,2)={r['sumc_over_Calpha2']:.3f} star2_slack={r['starstar2_slack']} n/[alpha(alpha+1)/2]={r['n_over_alpha_alpha1_over2']:.3f}")
print("max sumc/C(alpha,2)=",max(r["sumc_over_Calpha2"] for r in rows if r["sumc_over_Calpha2"] is not None))
print("min starstar2_slack=",min(r["starstar2_slack"] for r in rows))
print("max n/[alpha(alpha+1)/2]=",max(r["n_over_alpha_alpha1_over2"] for r in rows))
json.dump(rows,open(os.path.join(ROOT,"results","star_alpha_fit.json"),"w"),indent=1)
