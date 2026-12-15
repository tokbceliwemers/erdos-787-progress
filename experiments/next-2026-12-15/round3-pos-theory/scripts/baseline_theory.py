"""Baseline family A(c,t,L): certificate (clique partition + witness) for tuned
parameters, CP-SAT exact spot checks, and (c,t,L) sweep at selected n.
Labels in output JSON per entry."""
import json, os, time, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import baseline_family, baseline_certificate, exact_alpha, lb_ub

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def main():
    out = {"tuned_certificates": [], "cpsat_spotchecks": [], "sweep_c_t_L": []}
    # 1) Tuned sequence c=2t-1 (c odd), t=8..140 step, plus c even variants.
    # Certificate is a proof for each named instance (clique partition verified).
    cases = []
    for t in [8,9,10,11,12,16,20,24,32,40,48,64,80,100,133]:
        cases.append((2*t-1, t))          # c odd, E=c+2t-1=4t-3? check condition in cert
    for t in [8,10,12,16,24,32,48,64]:    # c even variants c=2t
        cases.append((2*t, t))
    for (c,t) in cases:
        cert = baseline_certificate(c, t)
        info = cert["info"]
        # condition E >= largest same-parity core pair sum?
        core_ev = [x for x in range(1,c+1) if x%2==0]; core_od=[x for x in range(1,c+1) if x%2==1]
        need_ev = core_ev[-1]+core_ev[-2] if len(core_ev)>=2 else 0
        need_od = core_od[-1]+core_od[-2] if len(core_od)>=2 else 0
        rec = {"c":c,"t":t,"n":info["n"],"E":info["E"],"L":info["L"],
               "predicted_M":cert["predicted_M"],"formula_ceil_t/2+3":cert["formula_t_over_2_plus_3"],
               "clique_ok":cert["clique_ok"],"witness_ok":cert["witness_ok"],
               "proved_exact_by_certificate":cert["proved_exact"],
               "need_even_sum_le_E":need_ev<=info["E"],"need_odd_sum_le_E":need_od<=info["E"],
               "M_over_n":(cert["predicted_M"]/info["n"] if cert["proved_exact"] else None),
               "witness":cert["witness"]}
        out["tuned_certificates"].append(rec)
        print(f"tuned c={c} t={t} n={info['n']} E={info['E']} L={info['L']} "
              f"Mpred={cert['predicted_M']} proved={cert['proved_exact']} clique={cert['clique_ok']} wit={cert['witness_ok']}")
        if cert["proved_exact"] and info["n"] in (25,48,49,64,96,100,102):
            with open(os.path.join(ROOT,"instances",f"baseline_n{info['n']}_c{c}_t{t}.json"),"w") as fh:
                json.dump({"A":cert["A"],"M":cert["predicted_M"],"witness":cert["witness"],
                           "info":info,"label":"EXACT-by-clique-certificate+witness (verified in script)"},fh,indent=1)
    # 2) CP-SAT independent spot checks at moderate n (exact_alpha auto)
    for (c,t) in [(31,16),(48,32),(32,16),(63,32)]:
        A,info = baseline_family(c,t)
        t0=time.time(); r = exact_alpha(A, trials=24, node_cap=800000, cpsat_time=30)
        r["time_s"]=round(time.time()-t0,2); r["A_info"]=info
        if "witness" in r: r["witness"]=list(r["witness"])
        out["cpsat_spotchecks"].append(r)
        print("spotcheck",info,"->",r.get("M"),r.get("status"),r.get("lb"),r.get("ub"),r["time_s"],"s")
    # 3) Sweep (c,t,L) at fixed n: t=n-c-1 (one endpoint), L ranges.
    # Screening: lb/ub for all; exact_alpha only for candidates with lb <= best_lb+2
    # plus all candidates if count small. This is EXACT within swept subfamily
    # only for candidates actually exactified; unresolved flagged.
    for n in [48,64]:
        cand=[]
        for c in range(max(4,n//3), n-2):
            t = n-c-1
            if t<2: continue
            f = c+1 if (c+1)%2==0 else c+2; E=f+2*(t-1)
            for L in range(E+1, 4*n+1):
                A = sorted(set(list(range(1,c+1))+[f+2*i for i in range(t)]+[L]))
                if len(A)!=n: continue
                lb,wit,ub,adj = lb_ub(A, trials=10)
                cand.append({"c":c,"t":t,"E":E,"L":L,"lb":lb,"ub":ub,"A":A})
        cand.sort(key=lambda d:(d["lb"],d["ub"]))
        best_lb = cand[0]["lb"] if cand else None
        exactified=[]
        for d in cand:
            if d["lb"]<=best_lb+1:  # candidates that could tie/beat best lb (exact M>=lb)
                r = exact_alpha(d["A"], trials=16, node_cap=800000, cpsat_time=15)
                d2=dict(d); d2.pop("A"); d2["exact_status"]=r["status"]; d2["exact_M"]=r["M"]; d2["lb2"]=r.get("lb"); d2["ub2"]=r.get("ub")
                exactified.append(d2)
        # best exact among exactified
        ex=[d for d in exactified if d["exact_M"] is not None]
        best_ex = min(ex,key=lambda d:d["exact_M"]) if ex else None
        rec={"n":n,"num_candidates_lb_ub_screened":len(cand),"best_lb_screened":best_lb,
             "num_exactified_lb_le_best+1":len(exactified),
             "best_exact":best_ex,"exactified":exactified[:40],
             "note":"EXACT within swept (c,t,L) subfamily iff every candidate with lb<best_exact was exactified; "
                    "candidates not exactified have lb>=best_lb+2>best_exact in runs below (check best_lb+2>best_exact)."}
        # determine provability within subfamily
        if best_ex is not None:
            rec["subfamily_optimum_proved"] = bool(best_lb+2 > best_ex["exact_M"] or
                all((d["exact_M"] is not None and d["exact_M"]>=best_ex["exact_M"]) or d["lb"]>=best_ex["exact_M"] for d in exactified)
                and best_lb+2>best_ex["exact_M"])
            # stricter: all non-exactified have lb>=best_lb+2
            rec["subfamily_optimum_proved_strict"] = bool(best_lb+2 > best_ex["exact_M"])
        out["sweep_c_t_L"].append(rec)
        print(f"sweep n={n}: candidates={len(cand)} best_lb={best_lb} exactified={len(exactified)} best_exact={best_ex}")
    with open(os.path.join(ROOT,"results","baseline.json"),"w") as fh:
        json.dump(out,fh,indent=1)
    print("wrote results/baseline.json")

if __name__=="__main__":
    main()
