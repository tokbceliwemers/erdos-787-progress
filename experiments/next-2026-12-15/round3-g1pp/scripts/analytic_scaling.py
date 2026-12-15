"""Literal-regime analytic scaling for G1'' (checked arithmetic only).
Formulas derived in G1PP.md; this script only evaluates them.
"""
import json, math
from pathlib import Path
from scipy.optimize import brentq

OUT = Path(__file__).resolve().parent.parent / "results"

def I1(x):  # rate for Exp(1) mean x (x<1)
    return x - 1 - math.log(x)

x_top = brentq(lambda x: I1(x) - math.log(2), 1e-9, 0.99)  # ~0.2320

rows = []
for lam in (160, 320, 1280, 5120):
    A = lam ** 3  # C=1
    lnA = math.log(A)
    d_cand = 2.16 * lnA          # candidate d (4^d ~ A^3)
    d_max = lnA / x_top          # top-label necessary bound ~4.31 lnA
    pow4 = d_cand * math.log(4) / lnA   # exponent of A in 4^d_cand
    pow2 = d_cand * math.log(2) / lnA   # exponent in 2^d
    tR = math.ceil(4 * math.log2(2 * A))
    log10N = lam / math.log(10)
    # W exponents: n_tR ~ N * 4^{-tR} .. N*2^{-tR}; candidate at final step
    # n_X ~ N/A^8 (up to 256 constant), |Y|~n_X/3, D~4^d~A^3
    # W ~ |Y|*D ~ N/A^5 ; retention threshold N/(8A^2); ratio W/thr ~ 8/A^3
    # corner column: base pool density (1/3)*2^{-d}; needed >=1/A (Turán col)
    base_density = (1/3) * 2 ** (-d_cand)
    col_needed = 1.0 / A
    ratio_needed_over_base = col_needed / base_density  # ~3*2^d/A ~3 sqrt(A)
    # alpha_lb from corner column with only base density:
    # f_col ~ 2*k_d*base_density (labels per offset ~2k_d... order), alpha>=k_d/(f+1)
    # alpha/A ~ (3*2^d)/(2A) ~ 1.5*2^d/A
    alpha_col_over_A_base = 1.5 * (2 ** d_cand) / A
    rows.append({
        "lambda": lam, "A": A, "lnA": round(lnA, 3), "t_R": tR,
        "log10N": round(log10N, 1),
        "d_candidate=2.16lnA": round(d_cand, 2),
        "d_max_top=lnA/x_top": round(d_max, 2), "x_top": round(x_top, 4),
        "4^d exponent_in_A": round(pow4, 4),
        "2^d exponent_in_A": round(pow2, 4),
        "log10(A^3)": round(3 * math.log10(A), 2),
        "W_exponent: |Y|*D ~ N/A^5 (log10 of ratio W*8A^2/N ~ 8/A^3)":
            round(math.log10(8) - 3 * math.log10(A), 2),
        "base_pool_density=(1/3)2^-d": base_density,
        "col_needed_density=1/A": col_needed,
        "needed/base ratio ~3*2^d/A": round(ratio_needed_over_base, 3),
        "alpha_cornercol_base / A ~1.5*2^d/A": round(alpha_col_over_A_base, 3),
        "log10_kd~lambda/ln2 (top coord)": round(lam / math.log(2), 1),
    })

lines = ["# Analytic scaling (checked computation)",
         f"x_top (I1(x)=ln2): {x_top:.6f}",
         "", "| lambda | A=lambda^3 | t_R | d_cand=2.16lnA | d_max=lnA/x_top | 4^d exp | 2^d exp | log10 W/thr offset (8/A^3) | needed/base col density | alpha_cornercol_base/A |",
         "|---|---|---|---|---|---|---|---|---|---|"]
for r in rows:
    lines.append(f"| {r['lambda']} | {r['A']:.3g} | {r['t_R']} | {r['d_candidate=2.16lnA']} | {r['d_max_top=lnA/x_top']} | {r['4^d exponent_in_A']} | {r['2^d exponent_in_A']} | {r['W_exponent: |Y|*D ~ N/A^5 (log10 of ratio W*8A^2/N ~ 8/A^3)']} | {r['needed/base ratio ~3*2^d/A']} | {r['alpha_cornercol_base / A ~1.5*2^d/A']} |")
(OUT / "analytic.json").write_text(json.dumps({"x_top": x_top, "rows": rows}, indent=2))
(OUT / "analytic.md").write_text("\n".join(lines) + "\n")
print("\n".join(lines))
