"""Sanity checks of Capacity Lemma proof steps [Numerical; proof in ML3.md].

Checks on random small instances:
 (a) per-class degree bound: for X,Y,s and residue rho mod s, in each
     mod-2s class C above rho, max degree in G(X[C],Y) <= |Y_rho|.
 (b) per-residue capacity inequality with Atest = EXACT alpha (CP-SAT):
     |X| <= sum_rho 2*min(capclass, Atest*(|Y_rho|+1)), capclass =
     max #integers in a mod-2s class in [0,N].
These verify the proof steps on instances; they are not the proof.
"""
import json, math, os, sys
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run_ap_point import exact_alpha

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "results"); os.makedirs(OUT, exist_ok=True)

def degrees_in_class(X, Y, s, rho, r2):
    C = [x for x in X if x % (2*s) == r2]
    Yset = set(Y); deg = {x:0 for x in C}
    Cset = set(C)
    for x in C:
        for y in Yset:
            if y % s != rho: continue
            p = 2*y - x
            if p in Cset and p != x: deg[x] += 1
    Yrho = sum(1 for y in Y if y % s == rho)
    return max(deg.values()) if deg else 0, Yrho, len(C)

def main():
    rng = np.random.default_rng(20261215)
    out = {"degree_checks": [], "capacity_checks": []}
    N, s = 240, 8
    for trial in range(3):
        X = sorted(rng.choice(range(N), size=120, replace=False).tolist())
        # Y: periodic-ish + exceptions
        Y = sorted(set([x for x in range(N) if x % s == 0][:20] + [x+4 for x in range(0,N,s)][:1] + rng.choice(range(N), size=5, replace=False).tolist()))
        for rho in range(s):
            for r2 in [rho, rho+s]:
                md, Yrho, cn = degrees_in_class(X, Y, s, rho, r2)
                out["degree_checks"].append({"trial": trial, "rho": rho, "r2": r2, "maxdeg": md, "Y_rho": Yrho, "class_size": cn, "ok": md <= Yrho})
        ea = exact_alpha(X, Y, tlim=20)
        if ea["status"] == "OPTIMAL":
            Atest = ea["alpha_exact_or_lb"]
            capclass = max(Counter(x % (2*s) for x in range(N)).values())
            B = 0
            for rho in range(s):
                Yrho = sum(1 for y in Y if y % s == rho)
                B += 2*min(capclass, Atest*(Yrho+1))
            out["capacity_checks"].append({"trial": trial, "nX": len(X), "nY": len(Y), "alpha_exact": Atest,
                                            "capclass": capclass, "bound_B": B, "holds": len(X) <= B})
            print(f"trial {trial}: |X|={len(X)} alpha={Atest} B={B} holds={len(X)<=B}")
        else:
            print(f"trial {trial}: CP-SAT not optimal ({ea['status']}), skipped")
    out["all_degree_ok"] = all(d["ok"] for d in out["degree_checks"])
    with open(os.path.join(OUT, "capacity_sanity.json"), "w") as fh: json.dump(out, fh, indent=1)
    print("all_degree_ok:", out["all_degree_ok"], "capacity:", out["capacity_checks"])

if __name__ == "__main__": main()
