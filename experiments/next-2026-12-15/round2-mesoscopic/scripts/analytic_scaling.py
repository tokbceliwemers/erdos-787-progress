"""Analytic scaling tables for MESOSCOPIC.md (Round2 R2-D).
All formulas are those derived in the note; this script only evaluates
them numerically (checked computation)."""
import json, math
from pathlib import Path
from scipy.optimize import brentq

OUT = Path(__file__).resolve().parent.parent / "results"

def I(x):  # large-deviation rate for Exp(1) mean x
    return x - 1 - math.log(x)

x_top = brentq(lambda x: I(x) - math.log(2), 1e-9, 0.99)
rows = []
for lam in (160, 320, 1280, 5120):
    A = lam**3
    tR = math.ceil(4*math.log2(2*A))
    log10N = lam/math.log(10)  # N ~ exp(lam)/2
    log10_nmin = log10N - tR*math.log10(4)
    log10_nmax = log10N - tR*math.log10(2)
    log10_Gmax = tR*math.log10(A)  # A^{t_R}
    d_energy = 2*math.log(A)/math.log(1.5)
    d_top = math.log(A)/x_top
    rows.append({
        "lambda": lam, "A": A, "t_R": tR,
        "log10N": round(log10N,2), "log10_n_tR_min": round(log10_nmin,2), "log10_n_tR_max": round(log10_nmax,2),
        "log10_A^3": round(3*math.log10(A),2), "log10_Gmax=A^tR": round(log10_Gmax,2),
        "log10_k_min(nmin/A)": round(log10_nmin-math.log10(A),2),
        "d_energy(3/2)^d=A^2": round(d_energy,2),
        "d_top(I=ln2)": round(d_top,2),
        "exp_DY_4^d_top (log10)": round(d_top*math.log10(4),2),
        "exp_DY_5^d_energy (log10)": round(d_energy*math.log10(5),2),
        "s_needed_regime2_A^9/Bmin_log10": round(9*math.log10(A)-log10_nmin,2),
        "Bmin_over_A6_log10": round(log10_nmin-6*math.log10(A),2),
    })

lines = ["# Analytic scaling (checked computation)",
         f"x_top solving I(x)=ln2: x={x_top:.6f}  (I(x)=x-1-ln x)",
         "", "| lambda | A=lambda^3 | t_R | log10 N | log10 n_min(tR) | log10 n_max | log10 A^3 | log10 Gmax=A^tR | log10 k_min | d_energy | d_top | log10 4^d_top | log10 5^d_energy | log10(A^9/Bmin) | log10(Bmin/A^6) |",
         "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
for r in rows:
    lines.append(f"| {r['lambda']} | {r['A']} | {r['t_R']} | {r['log10N']} | {r['log10_n_tR_min']} | {r['log10_n_tR_max']} | {r['log10_A^3']} | {r['log10_Gmax=A^tR']} | {r['log10_k_min(nmin/A)']} | {r['d_energy(3/2)^d=A^2']} | {r['d_top(I=ln2)']} | {r['exp_DY_4^d_top (log10)']} | {r['exp_DY_5^d_energy (log10)']} | {r['s_needed_regime2_A^9/Bmin_log10']} | {r['Bmin_over_A6_log10']} |")
(OUT/"analytic.json").write_text(json.dumps({"x_top": x_top, "rows": rows}, indent=2))
(OUT/"analytic.md").write_text("\n".join(lines)+"\n")
print("\n".join(lines))
