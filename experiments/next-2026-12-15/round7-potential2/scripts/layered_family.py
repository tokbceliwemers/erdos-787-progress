"""Systematic layered-family tables (single, depth1-multi, depth2).
All instances verified by brute-force greedy (verify_claimed where applicable)
and by recomputing step stats from A alone."""
import sys, os, json, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layered import random_S, random_picks, build_sequential, build_depth1_multi, build_depth2, verify_claimed
from cell_lib import step_stats

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def first_violation(st):
    for r in st["rows"]:
        if r["E_next"]<0:
            return r
    return None

def row_summary(st):
    fv=first_violation(st)
    return {"n":st["n"],"k":st["k"],"sumc":st["sumc"],"C_k_2":st["C_k_2"],
            "ratio_sumc_Ck2": st["sumc"]/st["C_k_2"] if st["C_k_2"] else None,
            "E_final":st["E_final"],"max_excess_open":st["max_excess_open"],
            "first_violation": fv}

def main():
    out={"single":[],"depth1_multi":[],"depth2":[]}
    # ---- single extra pick, p=M0/3 ----
    for s in [8,12,16,20,24,30,40,50,60,80]:
        M0=s**6; rng_seed=1000+s
        import random
        rng=random.Random(rng_seed); S=random_S(s,M0,rng)
        D=sorted({u-v for u in S for v in S if u>v}); p=M0//3
        Dset=set(D)
        while p in Dset: p+=1
        A,info=build_sequential(S,D,[[p]])
        lc=[(pp,cell) for pp,li,cell in info["valid"]]
        verify_claimed(A,S,[pp for pp,_ in lc],lc)
        st=step_stats(A); rs=row_summary(st)
        row=[r for r in st["rows"] if r["b_next"]==p][0]
        rec={"s":s,"M0":M0,"seed":rng_seed,"p":p,"|D|":len(D),"C_s_2":s*(s-1)//2,
             "E_s":s*(s-1)//2-len(D),"c_p":row["c_next"],"q":row["q"],"E_i":row["E_i"],
             "excess_open":row["excess_open"],"P":row["P_size"],"N":row["N_size"], **rs}
        out["single"].append(rec)
        print(f"SINGLE s={s} n={st['n']} k={st['k']} |D|={len(D)} c_p={row['c_next']} excess={row['excess_open']} ratio={rs['ratio_sumc_Ck2']:.4f}")
        if s in (20,30,40):
            json.dump({"A":A,"S":S,"D":D,"p":p,"s":s,"M0":M0,"seed":rng_seed,
                       "row":{kk:row[kk] for kk in ["i","c_next","P_size","N_size","q","E_i","excess_open","slack_P","E_next"]},
                       "n":st["n"],"k":st["k"],"sumc":st["sumc"],"C_k_2":st["C_k_2"]},
                      open(os.path.join(ROOT,"instances",f"layered_single_s{s}.json"),"w"),indent=1)
    # ---- depth1 multi, L=s=t ----
    for t in [10,20,30,40,60]:
        s=L=t; M0=(s*L)**4; seed=2000+t
        A,info=build_depth1_multi(s,L,M0,seed)
        seq=info["seq"]; lc=[(p,cell) for level in seq["level_cells"] for p,cell in level]
        verify_claimed(A,info["S"],[p for p,_ in lc],lc)
        st=step_stats(A); rs=row_summary(st)
        fv=rs["first_violation"]
        rec={"t":t,"M0":M0,"seed":seed,"valid_extra_picks":len(lc),
             "|D|":len(info["D"]),"extra_cells_total":sum(len(c) for _,c in lc), **rs,
             "first_violation_summary": ({kk:fv[kk] for kk in ["i","b_next","c_next","P_size","N_size","q","E_i","excess_open","slack_P","E_next"]} if fv else None)}
        out["depth1_multi"].append(rec)
        print(f"D1M t={t} n={st['n']} k={st['k']} sumc={st['sumc']} ratio={rs['ratio_sumc_Ck2']:.3f} validpicks={len(lc)} firstviol_excess={rec['first_violation_summary']['excess_open'] if fv else None}")
        if t in (20,30):
            json.dump({"A":A,"S":info["S"],"D":info["D"],"t":t,"M0":M0,"seed":seed,
                       "n":st["n"],"k":st["k"],"sumc":st["sumc"],"C_k_2":st["C_k_2"],
                       "first_violation":rec["first_violation_summary"]},
                      open(os.path.join(ROOT,"instances",f"layered_depth1multi_t{t}.json"),"w"),indent=1)
    # ---- depth2, s=L1=L2=t ----
    for t in [12,16,20,24,30]:
        M0=(t**3)**3; seed=3000+t
        A,info=build_depth2(t,t,t,M0,seed)
        seq=info["seq"]; lc=[(p,cell) for level in seq["level_cells"] for p,cell in level]
        verify_claimed(A,info["S"],[p for p,_ in lc],lc)
        st=step_stats(A); rs=row_summary(st); fv=rs["first_violation"]
        tot1=sum(len(c) for _,c in seq["level_cells"][0]); tot2=sum(len(c) for _,c in seq["level_cells"][1])
        rec={"t":t,"M0":M0,"seed":seed,"valid_picks":len(lc),"|D|":len(info["D"]),
             "level1_cells_total":tot1,"level2_cells_total":tot2, **rs,
             "first_violation_summary": ({kk:fv[kk] for kk in ["i","b_next","c_next","P_size","N_size","q","E_i","excess_open","slack_P","E_next"]} if fv else None)}
        out["depth2"].append(rec)
        print(f"D2 t={t} n={st['n']} k={st['k']} sumc={st['sumc']} ratio={rs['ratio_sumc_Ck2']:.3f} L1={tot1} L2={tot2} firstviol_excess={rec['first_violation_summary']['excess_open'] if fv else None}")
        if t in (16,20):
            json.dump({"A":A,"S":info["S"],"D":info["D"],"t":t,"M0":M0,"seed":seed,
                       "n":st["n"],"k":st["k"],"sumc":st["sumc"],"C_k_2":st["C_k_2"],
                       "level1_total":tot1,"level2_total":tot2,
                       "first_violation":rec["first_violation_summary"]},
                      open(os.path.join(ROOT,"instances",f"layered_depth2_t{t}.json"),"w"),indent=1)
    json.dump(out, open(os.path.join(ROOT,"results","layered_family.json"),"w"),indent=1)
    print("saved results/layered_family.json + instances")

if __name__=="__main__": main()
