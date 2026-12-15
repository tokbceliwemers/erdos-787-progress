"""Analytic (log10) scaling for Round 8 Track B literal asymptotic family.

[Numerical-exact] log-arithmetic only (no random construction at these
sizes).  Family: lam=log(2N) (natural), A=C0*lam^3 with C0=1 (labelled;
C0 only shifts log10 A by a constant), k=ceil(lam/log lam),
P=ceil(k*A^6), t_R=ceil(4*log2(2A)), Pi=(2A+1)^t_R, thr=N/(8*A^2).
All margins are ratios whose ->infinity / ->0 behaviour is the statement;
lambda=100 row is crossover for several margins and is labelled as such.

Reproduce: python scripts/analytic_scaling.py
"""
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "results", "analytic_scaling.json")
C0 = 1.0


def row(lam):
    A = C0 * lam ** 3
    k = math.ceil(lam / math.log(lam))
    P = k * A ** 6  # ceil irrelevant at log scale (kept in note)
    tR = math.ceil(4 * math.log2(2 * A))
    ln = math.log
    log10 = math.log10
    # log10 N: lam = log(2N) natural => N = exp(lam)/2
    log10N = lam / math.log(10) - log10(2)
    log10A = log10(A)
    log10P = log10(k) + 6 * log10A
    log10Pi = tR * log10(2 * A + 1)
    log10G = tR * log10(A + 1)          # maxgap budget (A+1)^t_R
    # window (iii): N*4^-tR <= n <= N*2^-tR ; typical n ~ |U|/3 ~ N/(3 A^6)
    log10_n_typ = log10N - log10(3) - 6 * log10A
    win_lo = log10N - tR * log10(4)
    win_hi = log10N - tR * log10(2)
    # W(U) <= 4 k^3 N/P  vs thr; ratio log10
    log10_Wratio = log10(4) + 3 * log10(k) + log10N - log10P - (log10N - log10(8) - 2 * log10A)
    # alpha bound 8*k*t^2, t=ceil(12 lam) (optimized exact-log choice in
    # THINNED-AP.md Section C; the prompt's t=ceil(36 lam) gives a bound exactly
    # 9x larger) vs A ; and k*lam^2 vs A.  Positive log10 here = crossover:
    # ratio ~1152/(C0*log lam) -> 0 only at astronomically large lam.
    t_sub = math.ceil(12 * lam)
    log10_alpha_over_A = log10(8 * k * t_sub * t_sub) - log10A
    log10_klam2_over_A = log10(k) + 2 * log10(lam) - log10A
    # (i)/(ii) margin: G / (P * lam)  (run scale (10 lam+1)*2P is same order)
    log10_gap_margin = log10G - log10P - log10(lam)
    # RP: Pi/(2P) vs lam (union-bound exponent scale), and prod p_j vs N
    log10_Pi_over_P = log10Pi - log10P
    log10_prod_lower = k * log10P     # prod p_j >= P^k
    return {
        "lambda": lam,
        "log10A": log10A,
        "k": k,
        "t_R": tR,
        "log10P": log10P,
        "log10Pi": log10Pi,
        "log10(Pi/P)": log10_Pi_over_P,
        "log10(Pi/(2P*lambda))_RP_exponent_margin": log10_Pi_over_P - log10(2 * lam),
        "window": {
            "log10_n_typical_N/(3A^6)": log10_n_typ,
            "log10_lower_N4^-tR": win_lo,
            "log10_upper_N2^-tR": win_hi,
            "margin_above_lower_dex": log10_n_typ - win_lo,
            "margin_below_upper_dex": win_hi - log10_n_typ,
        },
        "log10(W_bound/thr)": log10_Wratio,
        "log10(alpha_bound_8kt^2/A)": log10_alpha_over_A,
        "log10(k*lambda^2/A)": log10_klam2_over_A,
        "log10(G/(P*lambda))_gap_margin": log10_gap_margin,
        "log10_Dunif_lower_scale_k^2": 2 * log10(k),
        "log10_prod_pj_lower_P^k": log10_prod_lower,
        "log10N": log10N,
        "prod_vs_N_dex": log10_prod_lower - log10N,
        "crossover_note": "lambda=100 is crossover for Pi/P and gap margins; "
                          "lambda>=1000 rows are the asymptotic regime being proved.",
    }


def main():
    rows = [row(lam) for lam in (100, 1000, 10000, 100000)]
    out = {
        "note": "[Numerical-exact] log10 arithmetic, C0=1. P=ceil(kA^6) replaced by kA^6 in logs "
                "(ceil changes log10P by <1e-300 relative). W_bound uses W(U)<=(sum W_j^{1/3})^3 "
                "<=4*k^3*N/P from THINNED-AP.md Section D. alpha_bound uses t=ceil(12*lambda), "
                "alpha<=8*k*t^2 whp (THINNED-AP.md Section C); prompt's t=ceil(36*lambda) "
                "multiplies this bound by 9. Positive log10(alpha/A) at displayed "
                "lambda is crossover (bound only beats A once log lam >~ 1152/C0).",
        "C0": C0,
        "rows": rows,
    }
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        json.dump(out, f, indent=2)
    for r in rows:
        w = r["window"]
        print(f"lam={r['lambda']:>6} log10A={r['log10A']:.1f} k={r['k']} tR={r['t_R']} "
              f"log10(Pi/P)={r['log10(Pi/P)']:.1f} "
              f"winMargins=({w['margin_above_lower_dex']:.1f},{w['margin_below_upper_dex']:.1f}) "
              f"log10W/thr={r['log10(W_bound/thr)']:.1f} "
              f"log10(alphaBd/A)={r['log10(alpha_bound_8kt^2/A)']:.2f} "
              f"log10(G/(P*lam))={r['log10(G/(P*lambda))_gap_margin']:.1f} "
              f"prod-Ndex={r['prod_vs_N_dex']:.1f}")
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
