"""Dyadic J-level construction (theory):
A = [1..c] U S1 U ... U SJ U {LJ}
Sj = {x in (E_{j-1}, Ej] : 2^j | x}, Ej = 2^j * c, E0=c
LJ = min(SJ)+max(SJ)  (only ONE endpoint, matching top level)
Partition certificate: for j<J, level j (level0=core) split into 2 classes
by residue mod 2^{j+1} (level0: mod2; level j>=1: residues 0,2^j mod 2^{j+1}
among multiples of 2^j); each class is a clique (pair sums are multiples of
2^{j+1} <= E_{j+1}, covered by levels <=j (sums<=Ej) or level j+1).
Top level SJ partitioned into LJ-complementary pairs (+possible singleton).
Upper bound: 2J + ceil(|SJ|/2) + 1.  Lower bound: upper half of SJ + LJ.
Requires c even for clean counts (|Sj|=c/2); certificate is checked
programmatically for every instance regardless (clique check + witness check).
"""
import json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import check_clique_blocks, is_independent, exact_alpha, lb_ub

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def dyadicJ(c, J):
    A = list(range(1, c+1))
    levels = [list(range(1, c+1))]
    Eprev = c
    for j in range(1, J+1):
        Ej = (2**j) * c
        step = 2**j
        Sj = [x for x in range(Eprev+1, Ej+1) if x % step == 0]
        levels.append(Sj)
        A += Sj
        Eprev = Ej
    SJ = levels[J]
    LJ = SJ[0] + SJ[-1] if SJ else None
    if LJ is not None and LJ not in A:
        A.append(LJ)
    A = sorted(set(A))
    return A, levels, LJ

def dyadicJ_certificate(c, J):
    A, levels, LJ = dyadicJ(c, J)
    blocks = []
    # levels 0..J-1 : two classes mod 2^{j+1}
    for j in range(J):
        lev = levels[j]
        mod = 2**(j+1)
        classes = {}
        for x in lev:
            classes.setdefault(x % mod, []).append(x)
        for r in sorted(classes):
            blocks.append(classes[r])
    # top level complementary pairs wrt LJ
    SJ = levels[J]; used=set(); pairs=[]
    for x in SJ:
        if x in used: continue
        y = LJ - x
        if y in SJ and y != x and y not in used:
            pairs.append(sorted([x,y])); used.add(x); used.add(y)
        else:
            pairs.append([x]); used.add(x)
    blocks += pairs
    if LJ is not None:
        blocks.append([LJ])
    clique_ok = check_clique_blocks(A, blocks)
    # witness: upper element of each top pair + LJ (size = ceil(|SJ|/2)+1 if no singleton issue)
    B = [pr[-1] for pr in pairs] + ([LJ] if LJ is not None else [])
    B = sorted(set(B))
    wit_ok = is_independent(A, B)
    return {"A": A, "levels": levels, "LJ": LJ, "blocks": blocks,
            "clique_ok": clique_ok, "witness": B, "witness_ok": wit_ok,
            "ub_partition": len(blocks), "lb_witness": len(B)}

def main():
    out = {"dyadicJ": []}
    cases = []
    for J in range(1, 11):
        for c in [16,32,48,64,96,128,192,256]:
            cases.append((c,J))
    # also c chosen to hit n~400 for various J
    for J in range(1,13):
        # n = c + J*c/2 +1 =400 => c = 399/(1+J/2), round to even
        c = int(round(399/(1+J/2)))
        if c % 2: c += 1
        cases.append((c,J))
    seen=set()
    for (c,J) in cases:
        if (c,J) in seen: continue
        seen.add((c,J))
        cert = dyadicJ_certificate(c, J)
        A = cert["A"]; n=len(A)
        if n>900: continue
        tJ = len(cert["levels"][J])
        rec = {"c":c,"J":J,"n":n,"tJ":tJ,"LJ":cert["LJ"],"maxA":A[-1],
               "clique_ok":cert["clique_ok"],"witness_ok":cert["witness_ok"],
               "ub_partition":cert["ub_partition"],"lb_witness":cert["lb_witness"],
               "formula_ub":2*J+(tJ+1)//2+1,
               "ratio_ub":round(cert["ub_partition"]/n,4) if cert["clique_ok"] else None}
        # exactify when n<=420 and (ub-lb small or J<=6)
        if n<=420:
            r = exact_alpha(A, trials=20, node_cap=1500000, cpsat_time=30)
            rec["exact_M"]=r["M"]; rec["exact_status"]=r["status"]; rec["lb"]=r.get("lb"); rec["ub"]=r.get("ub")
            rec["witness_exact"]=r.get("witness")
            print(f"J={J} c={c} n={n} tJ={tJ} ub_part={cert['ub_partition']} lb_wit={cert['lb_witness']} clique={cert['clique_ok']} exact={r['M']} {r['status']} lb={r.get('lb')} ub={r.get('ub')}")
        else:
            print(f"J={J} c={c} n={n} tJ={tJ} ub_part={cert['ub_partition']} lb_wit={cert['lb_witness']} clique={cert['clique_ok']} (no exact, n>420)")
        out["dyadicJ"].append(rec)
        if cert["clique_ok"] and n in (161,193,225,257,401) :
            with open(os.path.join(ROOT,"instances",f"dyadicJ{J}_c{c}_n{n}.json"),"w") as fh:
                json.dump({"A":A,"J":J,"c":c,"LJ":cert["LJ"],"ub_partition":cert["ub_partition"],
                           "lb_witness":cert["lb_witness"],"witness":cert["witness"],
                           "label":"clique-partition UB + witness LB verified in script; exact_M if present is CP-SAT/lb=ub"},fh,indent=1)
    with open(os.path.join(ROOT,"results","dyadicJ.json"),"w") as fh:
        json.dump(out,fh,indent=1)
    # best per n approx: print table sorted
    print("\nBest (by ub_partition) among certified:")
    for rec in sorted([r for r in out["dyadicJ"] if r["clique_ok"]], key=lambda r:r["ratio_ub"])[:15]:
        print(rec["ratio_ub"], "n",rec["n"],"J",rec["J"],"c",rec["c"],"ub",rec["ub_partition"],"exact",rec.get("exact_M"))

if __name__=="__main__":
    main()
