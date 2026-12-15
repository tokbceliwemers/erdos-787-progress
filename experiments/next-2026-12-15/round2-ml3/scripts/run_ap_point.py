"""AP+point abstract gap-regime example + periodic blocks [Numerical].

Families (all finite, heuristic optimiser for D_cand/W_cand):
 interval I_m; AP step 8 + midpoint off-lattice point; interval+far point;
 periodic blocks (length16, period64); two-AP union (steps 8,9 offset).
Exact-alpha small case via CP-SAT (labelled exact when OPTIMAL).
Analytic scaling table: pure arithmetic in log10 for lambda=1e2..1e8,
s=256*A^4, A=lambda^3 (C=1), D_est uses fitted D_cand/n^(1/3) constant
from the finite runs (heuristic extrapolation, labelled).
"""
import json, math, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capacity_core import W_bracket, optimize_minE, sum_counts

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "results"); os.makedirs(OUT, exist_ok=True)

def exact_alpha(X, Y, tlim=30):
    from ortools.sat.python import cp_model
    X = sorted(X); idx = {v:i for i,v in enumerate(X)}; Xset = set(X)
    edges = set()
    for y in Y:
        for x in X:
            p = 2*y - x
            if p in Xset and x < p: edges.add((idx[x], idx[p]))
    m = cp_model.CpModel(); xs = [m.NewBoolVar(f"x{i}") for i in range(len(X))]
    for a,b in edges: m.Add(xs[a] + xs[b] <= 1)
    m.Maximize(sum(xs))
    solver = cp_model.CpSolver(); solver.parameters.max_time_in_seconds = float(tlim)
    solver.parameters.num_search_workers = 8
    st = solver.Solve(m); status = solver.StatusName(st)
    val = int(round(solver.ObjectiveValue())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    return {"alpha_exact_or_lb": val, "status": status, "n_edges": len(edges), "n_vertices": len(X)}

def describe(F, do_opt=True, special=None):
    F = sorted(F); gaps = [b-a-1 for a,b in zip(F[:-1], F[1:])]
    out = W_bracket(F, do_optimize=False)
    out["maxgap"] = int(max(gaps)) if gaps else 0
    out["n2_over_R"] = len(F)**2 / out["Rmax_ordered"]
    if do_opt:
        opt = optimize_minE(F, seed=0, n_random=1, return_p=True)
        out["optimizer_heuristic"] = {k:v for k,v in opt.items() if k != "p_best"}
        if special is not None and "p_best" in opt and special in set(F):
            out["mass_on_special_heuristic"] = float(opt["p_best"][F.index(special)])
    return out

def main():
    results = {"finite_families": [], "exact_alpha_small": [], "analytic_scaling": []}
    fams = []
    for m in [64, 128, 256]:
        fams.append((f"interval_m{m}", list(range(m)), {}))
    for m in [64, 128, 256]:
        s = 8; AP = [s*i for i in range(m)]; x0 = AP[m//2] + s//2
        fams.append((f"APstep8_m{m}_plus_midpoint", sorted(AP+[x0]), {"special": x0}))
    for m in [64, 128, 256]:
        fams.append((f"interval_m{m}_plus_far3m", list(range(m))+[3*m], {"special": 3*m}))
    for k in [4, 8, 16]:
        F = []
        for a in range(k): F += list(range(a*64, a*64+16))
        fams.append((f"periodic_blocks_ell16_P64_k{k}", F, {}))
    for m in [96, 192]:
        A1 = [8*i for i in range(m)]; A2 = [9*i+3 for i in range(m)]
        fams.append((f"twoAP_steps8_9_m{m}", sorted(set(A1)|set(A2)), {}))
    for name, F, kw in fams:
        d = describe(F, do_opt=True, special=kw.get("special"))
        d = {"name": name, **d}; results["finite_families"].append(d)
        opt = d.get("optimizer_heuristic", {})
        print(f"{name}: n={len(F)} span={F[-1]-F[0]+1} maxgap={d['maxgap']} R={d['Rmax_ordered']} "
              f"n2/R={d['n2_over_R']:.1f} D_unif={d['D_uniform']:.2f} D_cand={opt.get('D_cand')} "
              f"Wlb_unif={d['W_lower_uniform(=1/E_unif)']:.1f} Wcand={opt.get('W_lower_from_best')} "
              f"mass_special={d.get('mass_on_special_heuristic')}")
        if "APstep8" in name:
            print(f"  D_cand/n^(1/3)={opt.get('D_cand',0)/len(F)**(1/3):.3f}  Wcand/n={opt.get('W_lower_from_best',0)/len(F):.3f}")
    # exact alpha small cases
    cases = []
    Nsmall, s = 384, 8
    AP = list(range(0, Nsmall, s)); x0 = AP[len(AP)//2] + s//2
    Y1 = sorted(AP+[x0])          # AP+point target (49 pts)
    X1 = list(range(Nsmall))      # interval source
    cases.append(("interval384_to_APstep8pluspoint", X1, Y1))
    X2 = sorted(set([x for x in range(Nsmall) if x % s == 0 or x % s == 4]))  # main-residue source
    cases.append(("mainresidue_source_to_APstep8pluspoint", X2, Y1))
    cases.append(("interval384_to_pureAPstep8", X1, AP))
    for name, X, Y in cases:
        ea = exact_alpha(X, Y)
        # residue class lower bound (mod 2s non-main classes)
        yres = {y % s for y in Y}; best = 0; bestr = None
        from collections import Counter
        for r, c in Counter(x % (2*s) for x in X).items():
            if (r % s) not in yres and c > best: best, bestr = c, r
        rec = {"name": name, "nX": len(X), "nY": len(Y), "exact": ea,
               "residue_class_lb_nonmain_mod2s": best, "residue_r": bestr}
        results["exact_alpha_small"].append(rec); print(name, rec)
    # analytic scaling (log10 arithmetic; heuristic D fit constant patched after fit below)
    fits = [d["optimizer_heuristic"]["D_cand"]/ (len([1])) for d in []]
    # fit constant from AP families already printed: use last AP 256 value ratio if available
    ap256 = [d for d in results["finite_families"] if d["name"]=="APstep8_m256_plus_midpoint"]
    cfit = (ap256[0]["optimizer_heuristic"]["D_cand"]/257**(1/3)) if ap256 else 1.2
    results["Dfit_constant_from_m256"] = cfit
    for lam in [1e2, 1e4, 1e6, 1e8]:
        A = lam**3; logN = lam/math.log(10) - math.log10(2)  # 2N=e^lam
        def L10(x): return math.log10(x)
        logs = 256*A**4
        tR = math.ceil(4*math.log2(2*A))
        logGt = tR*math.log10(A+1)
        logthr = logN - math.log10(8) - 2*L10(A)
        logD2 = 2*(L10(cfit) + (logN-L10(logs))/3)
        logCapBound = logN - L10(logs)  # ~n_AP (per-residue: AP residue cap) ; plus 2*s*A term below
        log2sA = math.log10(2)+L10(logs)+L10(A)
        rec = {"lambda": lam, "log10N": logN, "log10A": L10(A), "tR": tR,
               "log10s_step256A4": L10(logs), "log10n_AP": logN-L10(logs),
               "log10_maxgap_s_over2": L10(logs)-math.log10(2), "log10_Gt_(A+1)^tR": logGt,
               "log10_thr_N/(8A2)": logthr, "log10_n2_over_R~n": logN-L10(logs),
               "log10_Dest2_cfit": logD2, "log10_2sA_cap_exceptions": log2sA,
               "log10_intervalfar_gap2m_vs_Gt": (logN-math.log10(4), logGt)}
        results["analytic_scaling"].append(rec); print("analytic", rec)
    with open(os.path.join(OUT, "ap_point.json"), "w") as fh: json.dump(results, fh, indent=1)
    md = ["# AP+point / periodic-block families [Numerical; optimiser heuristic, exact-alpha labelled]",
          "", f"Dfit constant (AP m256): {cfit:.3f}", "",
          "| family | n | span | maxgap | R | n2/R | D_unif | D_cand(heur) | Wlb_unif | Wcand(heur) | mass_special |",
          "|---|---|---|---|---|---|---|---|---|---|---|"]
    for d in results["finite_families"]:
        o = d.get("optimizer_heuristic", {})
        md.append(f"| {d['name']} | {d['n']} | {d['span']} | {d['maxgap']} | {d['Rmax_ordered']} | {d['n2_over_R']:.1f} | {d['D_uniform']:.2f} | {o.get('D_cand')} | {d['W_lower_uniform(=1/E_unif)']:.1f} | {o.get('W_lower_from_best')} | {d.get('mass_on_special_heuristic')} |")
    md += ["", "Exact alpha small cases (CP-SAT):"]
    for r in results["exact_alpha_small"]: md.append(f"- {r['name']}: {r['exact']} residue_lb={r['residue_class_lb_nonmain_mod2s']}")
    md += ["", "Analytic scaling (log10; heuristic D fit):"]
    for r in results["analytic_scaling"]:
        md.append(f"- lam={r['lambda']:.0e}: log10N={r['log10N']:.1f} log10nAP={r['log10n_AP']:.2f} log10thr={r['log10_thr_N/(8A2)']:.2f} log10Dest2={r['log10_Dest2_cfit']:.2f} log10(s/2)={r['log10_maxgap_s_over2']:.2f} log10Gt={r['log10_Gt_(A+1)^tR']:.2f} log10(2sA)={r['log10_2sA_cap_exceptions']:.2f}")
    with open(os.path.join(OUT, "ap_point.md"), "w") as fh: fh.write("\n".join(md)+"\n")
    print("\n".join(md))

if __name__ == "__main__": main()
