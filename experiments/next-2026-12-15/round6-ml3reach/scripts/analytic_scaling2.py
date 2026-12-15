"""Round6 R6-A analytic scaling (pure log10 arithmetic, C=1, A=lambda^3).

Two-level family F^{2lvl} of ML3REACH.md S3.4 (exponents only; constants in text):
  k=A^{2/5}, p_i~kA^6, AP density ~A^{-6}
  coarse period S0=A^{11}, coarse block Lc=A^8 (density A^{-3})
  fine block Lf=A^{9/2}, |D|~N A^{-13/2}, eps=|D|/n ~ A^{-1/2}
Checks: W_bd/thr, D_unif lower bound exponent, rho_crude natural dominant,
rho_gap natural dominant, pullback margins (2A)^{t_R}/p_i and
N/(P(2A)^{t_R}) for P=A^8 (dyadic periodic block RP failure), N/(2A)^{t_R} vs |D|.
All quantities computed in log10 domain (N=e^lambda/2 overflows float).
"""
import json, math

rows = []
for lam in [100, 1000, 10000, 100000]:
    log10A = 3 * math.log10(lam)
    A = 10 ** log10A if log10A < 300 else float('inf')
    log10N = lam / math.log(10) - math.log10(2)
    log10k = 0.4 * log10A
    log10p = log10k + 6 * log10A          # p_i ~ k A^6 (upper range times const ignored)
    log10n = log10N - 6 * log10A          # n ~ N/A^6
    log10thr = log10N - math.log10(8) - 2 * log10A
    # W_bd ~ 20 N/A^3 (S3.4 (iv))
    log10Wbd = math.log10(20) + log10N - 3 * log10A
    # D_unif >= A^{4/5}/60000
    log10Dlb = 0.8 * log10A - math.log10(60000)
    # t_R = ceil(4 log2(2A))
    tR = math.ceil(4 * math.log2(2 * 10 ** log10A)) if log10A < 300 else None
    if tR is None:
        tR = math.ceil(4 * (log10A + math.log10(2)) / math.log10(2))
    log10_2At = tR * (math.log10(2) + log10A)   # (2A)^{t_R}
    # rho_crude natural: dominant A*Jtot/n with Jtot=|D|~N A^{-13/2}
    log10_rho_crude_dom = log10A + (log10N - 6.5 * log10A) - log10n  # ~ A^{1/2}
    # rho_gap natural: dominant A^2 K r^2 / n, r~N/A^{11}, K=k
    log10_rho_gap_dom = (2 * log10A + log10k + 2 * (log10N - 11 * log10A)) - log10n
    # pullback margin (2A)^{t_R}/p_i
    log10_pull_margin = log10_2At - log10p
    # dyadic periodic P=A^8: RP required min log10(N/(P(2A)^t))
    log10_RPmin_P = log10N - 8 * log10A - log10_2At
    # N/(2A)^{t_R} vs |D| : log10 ratio
    log10_Nover2At_minus_D = (log10N - log10_2At) - (log10N - 6.5 * log10A)
    rows.append({
        "lambda": lam, "log10A": log10A, "log10N": log10N, "tR": tR,
        "log10(W_bd/thr)": log10Wbd - log10thr,
        "log10(D_lb)": log10Dlb,
        "log10(rho_crude_dom~A^{1/2})": log10_rho_crude_dom,
        "log10(rho_gap_dom)": log10_rho_gap_dom,
        "log10((2A)^tR/p_i)": log10_pull_margin,
        "log10(RPmin_P=A^8)": log10_RPmin_P,
        "log10(N/(2A)^tR / |D|)": log10_Nover2At_minus_D,
    })
    print(rows[-1])

with open("results/analytic_scaling2.json", "w") as f:
    json.dump(rows, f, indent=2)
print("wrote results/analytic_scaling2.json")
