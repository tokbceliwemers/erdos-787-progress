"""Round2 Task 2: structure mining at larger n for best hosts.
Per host: runs/AP decomposition (core.structure_metrics + d=4), symmetry,
Fourier large-spectrum dims D_tau on Z_M (M = smallest prime in
[127,257,521,1031,2053] exceeding 2*diameter+11, so no wraparound collisions;
also M=127 when diameter<120 for Track7 comparability), and exact uniform
capacity quantities:
  r(s) ordered representations (incl. diagonal), E_num = sum r(s)^2,
  E_unif = E_num/n^4, D_unif = (1/n)/E_unif = n^3/E_num,
  W_unif_lb = 1/E_unif (rigorous feasible-point lower bound on W).
W optimisation (capacity.py SLSQP + exact rational bracket) for selected hosts:
  W_lo (rigorous) <= W <= W_hi_dual (rigorous given phase2 dual sufficiency),
  plus float D_opt = sum p^2/E(p) for the candidate p (heuristic label).
Baselines: interval and random (same n/U) Fourier/D summaries at selected n.
"""
import sys, os, json, random, math, time
from fractions import Fraction
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import structure_metrics, fourier_metrics
import capacity as cap

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def fourier_choose_M(A):
    diam = max(A) - min(A)
    for M in (127, 257, 521, 1031, 2053):
        if M > 2 * diam + 11:
            return M
    return 2053

def ap_runs_d(A, d):
    S = set(A); cnt = 0; covered = set()
    for v in A:
        if v in covered: continue
        lo = v
        while lo - d in S: lo -= d
        if lo != v: continue
        hi = v
        while hi + d in S: hi += d
        cnt += 1; x = lo
        while x <= hi: covered.add(x); x += d
    return cnt

def uniform_DW(A):
    A = sorted(A); n = len(A)
    cnt = Counter()
    for a in A:
        for b in A:
            cnt[a + b] += 1
    E_num = sum(v * v for v in cnt.values())
    # D_unif = n^3/E_num (exact Fraction)
    D_frac = Fraction(n ** 3, E_num)
    Wlo_frac = Fraction(n ** 4, E_num)
    return {"n": n, "E_num": E_num, "sumset_size": len(cnt), "max_rep": max(cnt.values()),
            "D_unif_exact_fraction": f"{D_frac.numerator}/{D_frac.denominator}",
            "D_unif": D_frac.numerator / D_frac.denominator,
            "W_unif_lb_exact_fraction": f"{Wlo_frac.numerator}/{Wlo_frac.denominator}",
            "W_unif_lb": Wlo_frac.numerator / Wlo_frac.denominator,
            "E_unif_float": E_num / n ** 4}

def analyse_host(A, label, M_alpha=None):
    A = sorted(A)
    sm = structure_metrics(A)
    diam = sm["diameter"]
    M = fourier_choose_M(A)
    fm = fourier_metrics(A, M)
    fm127 = fourier_metrics(A, 127) if diam < 120 else None
    dw = uniform_DW(A)
    longest_run = max((e - s + 1) for s, e in sm["runs"]) if sm["runs"] else 0
    hyps = {
        "runs_le_3": sm["num_runs_integer_intervals"] <= 3,
        "runs_le_5": sm["num_runs_integer_intervals"] <= 5,
        "symmetric": bool(sm["is_symmetric"]),
        "sym_frac_ge_0.9": sm["symmetric_fraction"] >= 0.9,
        "core_ge_half": longest_run >= len(A) / 2,
        "ap_d2_le_4": sm["ap_runs_d2"] <= 4,
        "sidon_like_collision_lt_0.1": sm["pair_sum_collision_frac"] < 0.1,
        "fourier_D025_ge_20": fm["D_tau0.25"] >= 20,
    }
    return {"label": label, "A": A, "M": M_alpha, "diameter": diam,
            "structure": sm, "longest_run": longest_run, "ap_runs_d4": ap_runs_d(A, 4),
            "fourier": fm, "fourier127": fm127, "uniform_DW": dw, "hypotheses": hyps}

def w_estimate(A, label):
    t0 = time.time()
    prob, p, Ebest, infos = cap.optimize(A, seed=0)
    eb = cap.exact_bounds(A, p, M=10000)
    Eopt = prob.energy(p)
    sumsq = float((p * p).sum())
    D_opt = sumsq / Eopt if Eopt > 0 else None
    return {"label": label, "A": sorted(A), "optimizer_E_float": Ebest, "D_opt_float_heuristic": D_opt,
            "sum_p2_float": sumsq, "support_gt_1e-4": int((p > 1e-4).sum()),
            "W_lo_rational_rigorous": eb["W_lower_rational"], "W_hi_dual_rigorous": eb["W_upper_dual"],
            "c_min_exact_float": eb["c_min_float"], "sumset_size": uniform_DW(A)["sumset_size"],
            "seconds": time.time() - t0,
            "W_lo_over_n": eb["W_lower_rational"] / len(A),
            "W_lo_over_sumset": eb["W_lower_rational"] / uniform_DW(A)["sumset_size"]}

def main():
    with open(os.path.join(BASE, "results", "search_results2.json")) as f: S = json.load(f)
    rows = []
    for uname in ("SYM64", "SYM48", "SYM32", "POS128", "POS64", "POS96", "UNRESTRICTED"):
        if uname not in S["universes"]: continue
        for n in range(25, 65):
            pn = S["universes"][uname]["per_n"].get(str(n))
            if not pn or not pn.get("best"): continue
            b = pn["best"]
            r = analyse_host(b["host"], f"{uname}-n{n}", b["alpha"])
            rows.append(r)
            print(f"{r['label']} M={r['M']} runs={r['structure']['num_runs_integer_intervals']} longest={r['longest_run']} symfrac={r['structure']['symmetric_fraction']:.2f} D_unif={r['uniform_DW']['D_unif']:.3f} |F+F|={r['uniform_DW']['sumset_size']} fourierD.25={r['fourier']['D_tau0.25']}", flush=True)
    # W estimates selected
    w_rows = []
    sel = []
    for uname in ("UNRESTRICTED", "SYM64", "POS128"):
        for n in (25, 32, 40, 48, 56, 64):
            pn = S["universes"][uname]["per_n"].get(str(n))
            if pn and pn.get("best"):
                sel.append((f"{uname}-n{n}", pn["best"]["host"]))
    sel.append(("interval-n32", list(range(1, 33))))
    sel.append(("interval-n64", list(range(1, 65))))
    for label, A in sel:
        print(f"W estimate {label} n={len(A)}...", flush=True)
        try:
            w = w_estimate(A, label); w_rows.append(w)
            print(f"  W in [{w['W_lo_rational_rigorous']:.2f}, {w['W_hi_dual_rigorous']}] D_opt={w['D_opt_float_heuristic']:.3f} D_unif={uniform_DW(A)['D_unif']:.3f} ({w['seconds']:.1f}s)", flush=True)
        except Exception as exc:
            w_rows.append({"label": label, "A": sorted(A), "error": str(exc)})
            print(f"  W FAILED {exc}", flush=True)
    # baselines Fourier / D_unif: interval + random median at selected n/U
    baselines = []
    rng = random.Random(20261215)
    for uname, U in [("SYM64", list(range(-64, 65))), ("POS128", list(range(1, 129)))]:
        for n in (25, 32, 48, 64):
            if uname.startswith("SYM"):
                lo = -(n // 2); Aint = list(range(lo, lo + n))
            else:
                Aint = list(range(1, n + 1))
            r_int = analyse_host(Aint, f"interval-{uname}-n{n}")
            rand_D = []; rand_Dunif = []
            for t in range(10):
                Ar = sorted(rng.sample(U, n))
                fm = fourier_metrics(Ar, fourier_choose_M(Ar))
                rand_D.append(fm["D_tau0.25"]); rand_Dunif.append(uniform_DW(Ar)["D_unif"])
            baselines.append({"universe": uname, "n": n,
                              "interval": {"fourier_D025": r_int["fourier"]["D_tau0.25"], "D_unif": r_int["uniform_DW"]["D_unif"], "sumset": r_int["uniform_DW"]["sumset_size"]},
                              "random10_median_D025": sorted(rand_D)[5], "random10_D025_all": rand_D,
                              "random10_median_Dunif": sorted(rand_Dunif)[5], "random10_Dunif_all": rand_Dunif})
            print(f"baseline {uname} n={n} interval D.25={r_int['fourier']['D_tau0.25']} D_unif={r_int['uniform_DW']['D_unif']:.3f} random median D.25={sorted(rand_D)[5]} D_unif={sorted(rand_Dunif)[5]:.3f}", flush=True)
    out = {"hosts": rows, "W_estimates": w_rows, "baselines": baselines}
    with open(os.path.join(BASE, "results", "structure2.json"), "w") as f: json.dump(out, f, indent=2)
    # hypothesis tallies per universe
    print("\nHypothesis tallies:")
    for uname in ("SYM64", "POS128", "UNRESTRICTED"):
        sub = [r for r in rows if r["label"].startswith(uname + "-")]
        if not sub: continue
        print(f" {uname} ({len(sub)} hosts):")
        for h in sub[0]["hypotheses"]:
            c = sum(1 for r in sub if r["hypotheses"][h])
            print(f"   {h}: {c}/{len(sub)}")
    # D_unif vs interval ratio summary for SYM64/UNRESTRICTED
    print("\nD_unif summary (best hosts):")
    for uname in ("SYM64", "UNRESTRICTED", "POS128"):
        sub = [r for r in rows if r["label"].startswith(uname + "-")]
        if sub:
            vals = [round(r["uniform_DW"]["D_unif"], 3) for r in sub]
            print(f" {uname}: min={min(vals)} max={max(vals)} at n=25:{vals[0]} n=32:{vals[7] if len(vals)>7 else None} n=48:{vals[23] if len(vals)>23 else None} n=64:{vals[-1]}")

if __name__ == "__main__":
    main()
