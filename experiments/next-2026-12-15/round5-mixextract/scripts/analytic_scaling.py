"""Analytic scaling at large lambda for the Round5 counterexample family.
Pure log10 arithmetic (C=1, A=lambda^3). Parameters from MIXEXTRACT.md sec.3:
k=A^(2/5), X0=k*A^6, L=A^2, b=floor(sqrt(N)/A^3), delta_AP ~ A^-6, N=e^lambda/2.
Labels: [Numerical-exact] log-arithmetic only; crossover flagged where
polynomial-in-A margins have not yet beaten constants.
Run from this folder: python scripts/analytic_scaling.py
"""
import json, math, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "analytic_scaling.json")

def row(lam):
    A = lam ** 3
    logN = lam - math.log(2)  # N ~ e^lam/2, loge N
    def L10(xloge):  # log10 of quantity given loge
        return xloge / math.log(10)
    # log_e quantities
    le = {}
    le["A"] = math.log(A)
    le["k"] = 0.4 * math.log(A)
    le["X0"] = math.log(A) * 6.4
    le["n_AP"] = logN - 6 * math.log(A)
    le["b"] = 0.5 * logN - 3 * math.log(A)
    le["L"] = 2 * math.log(A)
    le["n_B"] = le["b"] + le["L"]
    le["n"] = le["n_AP"]  # dominates
    le["thr"] = logN - math.log(8) - 2 * math.log(A)
    le["W_bound"] = math.log(128) + logN - 4 * math.log(A)  # crude 128 N A^-4 upper bound used in text (dominant term)
    le["D_unif_lb_exp"] = 0.8 * math.log(A)  # c*A^0.8, c omitted (constant factor)
    # natural cover rho: dominant term (N/2)S1^2 in bracket, S1~A^-6
    # rho_nat ~ A * (A * N A^-12) * b / n  = A^2 * N A^-12 * b / (N A^-6) = b * A^-4
    # Wait recompute in text: A*(SigmaB)*(r+1)/(2n-|U|), SigmaB~A*N*A^-12, r=b, denom~n~N A^-6
    # rho ~ A * A N A^-12 * b / (N A^-6) = b * A^-4.  loge:
    le["rho_nat_dom"] = le["b"] - 4 * math.log(A)
    # Kr-term-only lower bound for rho in interval case: A^2 k b^2 / n
    le["rho_Kr_lb"] = 2*math.log(A) + le["k"] + 2*le["b"] - le["n"]
    # G_tR log: t_R ~ 4*log2(2A), log G ~ t_R log A
    tR = math.ceil(4 * math.log2(2 * A))
    le["G"] = tR * math.log(A + 1)
    le["tR"] = math.log(tR) if tR > 0 else 0.0
    out = {"lambda": lam, "A": A, "tR": tR}
    for kk, v in le.items():
        out[f"log10_{kk}"] = v / math.log(10)
    out["log10_Wbound_over_thr"] = out["log10_W_bound"] - out["log10_thr"]
    out["window_low_log10_N4minus_tR"] = (logN - tR * math.log(4)) / math.log(10)
    out["window_high_log10_N2minus_tR"] = (logN - tR * math.log(2)) / math.log(10)
    out["log10_n_over_window_low"] = out["log10_n"] - out["window_low_log10_N4minus_tR"]
    out["window_high_log10_n"] = out["window_high_log10_N2minus_tR"] - out["log10_n"]
    out["log10_G_over_X0"] = (le["G"] - (6.4 * math.log(A))) / math.log(10)
    out["log10_Delta_over_L"] = ((0.5*logN + 3*math.log(A)) - 2*math.log(A)) / math.log(10)
    return out

def main():
    rows = [row(l) for l in [100.0, 1000.0, 10000.0, 100000.0]]
    with open(OUT, "w") as f:
        json.dump({"note": "C=1, A=lambda^3, log-arithmetic; constants omitted where noted; crossover at lambda=100 flagged in MIXEXTRACT.md.",
                   "rows": rows}, f, indent=2)
    for r in rows:
        print(f"lam={r['lambda']:.0f} A={r['A']:.3g} log10(Wbd/thr)={r['log10_Wbound_over_thr']:.1f} "
              f"log10(rho_nat_dom)={r['log10_rho_nat_dom']:.1f} log10(rho_Kr_lb)={r['log10_rho_Kr_lb']:.1f} "
              f"log10(Dlb~A^0.8)={r['log10_D_unif_lb_exp']:.1f} win_lo_margin={r['log10_n_over_window_low']:.1f} "
              f"win_hi_margin={r['window_high_log10_n']:.1f}")
    print("wrote", OUT)

if __name__ == "__main__":
    main()
