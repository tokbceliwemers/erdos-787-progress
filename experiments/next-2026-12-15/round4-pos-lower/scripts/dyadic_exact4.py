"""Task 4: exact dyadic formula. For clean cases c%4==0:
 LB = c/4+J+2 (witness), UB_R3 = c/4+2J+1 (level partition).
Try: (a) greedy clique covers (complement colouring / max-clique extraction)
     aiming at LB blocks; any verified partition with LB blocks proves exact.
 (b) CP-SAT decide clique cover <= LB (for small n), and decide no independent
     set >= LB+1 (proves alpha <= LB directly, finite exact).
All verified partitions/witnesses are checked by direct sums.
"""
import json,os,sys,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import *
from poslib import is_independent, check_clique_blocks

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def main():
    out=[]
    cases=[]
    for J in range(1,7):
        for c in [8,12,16,24,32,48,64]:
            A,levels,LJ=dyadicJ(c,J)
            if len(A)<=260: cases.append((c,J))
    for (c,J) in cases:
        t0=time.time()
        A,B=dyadic_witness(c,J); A2,blocksR3=dyadic_partition_R3(c,J)
        LB=len(B); UB=len(blocksR3)
        wit_ok=is_independent(A,B) and check_clique_blocks(A,blocksR3)
        rec={"c":c,"J":J,"n":len(A),"LB_witness":LB,"formula_LB":c//4+J+2 if c%4==0 else None,
             "UB_R3":UB,"formula_UB":c//4+2*J+1 if c%4==0 else None,"R3_certs_ok":bool(wit_ok)}
        # greedy covers
        best=None; bestkind=None; bestblocks=None
        for fn,kind,trials in [(greedy_clique_cover,"complColour",120),(greedy_maxclique_cover,"maxCliqueExtract",120)]:
            try:
                blocks,ok=fn(A,trials=trials,seed=7)
                if ok and (best is None or len(blocks)<best):
                    best=len(blocks); bestkind=kind; bestblocks=blocks
            except Exception as e:
                rec[f"err_{kind}"]=str(e)
        rec["greedy_clique_cover_best"]=best; rec["greedy_kind"]=bestkind
        if bestblocks and best==LB:
            rec["exact_M"]=LB; rec["exact_status"]="PROVED-greedy-clique-partition+witnesverified"
            json.dump({"A":A,"c":c,"J":J,"blocks":bestblocks,"witness":B},
                      open(os.path.join(ROOT,"instances",f"dyadic_partition_c{c}_J{J}_n{len(A)}.json"),"w"),indent=1)
        # CP-SAT clique cover decision at LB if greedy failed and n small
        if rec.get("exact_M")!=LB and len(A)<=140:
            st,blocks=cpsat_clique_cover_decide(A,LB,time_limit=25,workers=8)
            rec["cpsat_cover_LB_status"]=st
            if blocks and check_clique_blocks(A,blocks):
                rec["exact_M"]=LB; rec["exact_status"]="PROVED-CPSAT-clique-cover-LB+witness (blocks verified)"
                rec["greedy_clique_cover_best"]=len(blocks)
                json.dump({"A":A,"c":c,"J":J,"blocks":blocks,"witness":B},
                          open(os.path.join(ROOT,"instances",f"dyadic_partition_c{c}_J{J}_n{len(A)}.json"),"w"),indent=1)
            elif st=="INFEASIBLE":
                rec["clique_cover_gt_LB"]=True
                # try no independent >= LB+1
                st2=cpsat_no_independent(A,LB+1,time_limit=25,workers=8)
                rec["cpsat_no_indep_LB+1"]=st2
                if st2=="INFEASIBLE":
                    rec["exact_M"]=LB; rec["exact_status"]="PROVED-CPSAT-no-indep-(LB+1)+witness [EXACT-finite]"
        # if not proved, exact alpha via poslib (may be exact)
        if "exact_M" not in rec and len(A)<=260:
            r=exact_alpha(A,trials=20,node_cap=800000,cpsat_time=20)
            rec["poslib_exact_M"]=r["M"]; rec["poslib_status"]=r["status"]; rec["poslib_lb"]=r.get("lb"); rec["poslib_ub"]=r.get("ub")
            if r["M"] is not None:
                rec["exact_M"]=r["M"]; rec["exact_status"]=r["status"]
        rec["time_s"]=round(time.time()-t0,2)
        out.append(rec)
        print(f"c={c} J={J} n={len(A)} LB={LB} UB_R3={UB} greedyCover={best} ({bestkind}) exact={rec.get('exact_M')} {rec.get('exact_status','')} cpsatCoverLB={rec.get('cpsat_cover_LB_status')} t={rec['time_s']}",flush=True)
    json.dump(out,open(os.path.join(ROOT,"results","dyadic_exact4.json"),"w"),indent=1)
    proved=[r for r in out if r.get("exact_M")==r.get("formula_LB")]
    print(f"\nproved exact=LB: {len(proved)}/{len(out)}")
    for r in out:
        print(r["c"],r["J"],r["n"],"LB",r["LB_witness"],"UB",r["UB_R3"],"greedy",r["greedy_clique_cover_best"],"exact",r.get("exact_M"),r.get("exact_status",""))

if __name__=="__main__": main()
