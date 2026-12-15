"""Round7 R7-A analytic scaling (pure log10 arithmetic, C=1, A=lambda^3).

Exponents for F^{2lvl} (ML3REACH S3.4) and the gap-local proof (HCAP.md S2):
  k=A^{2/5}, p_i~kA^6, n~N/A^6, S=A^{11}, Lc=A^8, Lf=A^{9/2}
  b_c~N/A^{11}, |D|~N A^{-13/2}, eps=|D|/n~A^{-1/2}
  trivial avg deg_D <= |D| ; Turan needs avg < |P|/A ~ N/A^7 ; ratio = A^{1/2}
  Cauchy (global): avg <= |P| sqrt(eps) ~ N A^{-25/4}; ratio to needed A^{3/4}
  coarse-S attempt (R6 S4.3a): Lc*T_S ~ N A^{-11/2}; ratio to needed A^{3/2}
  gap-local: pool/gap ~ A^5 ; T_i^gap ~ A k ; sum T_i ~ A k^2 ~ A^{9/5}
             local Turan alpha_lb ~ A^{16/5}; margin over A: A^{11/5}
  random length-S window: D-deg inside ~ Lf = A^{9/2}; pool/deg ~ A^{1/2} (sqrtA loss)
  RP: Prod=(2A+1)^{t_R}; log10 Prod/p_i margin; prod p_i vs N (A^{2/5} log A >> lambda)
All in log10 domain; A=lambda^3, N=e^lambda/2.
"""
import json, math

rows = []
for lam in [100, 1000, 10000, 100000]:
    log10A = 3 * math.log10(lam)
    log10N = lam / math.log(10) - math.log10(2)
    log10k = 0.4 * log10A
    log10p = log10k + 6 * log10A
    log10n = log10N - 6 * log10A
    log10D = log10N - 6.5 * log10A
    log10eps = log10D - log10n                      # ~ -0.5 log10A
    # trivial loss factor: |D| / (n/A) = A*eps
    log10_trivial_loss = log10A + log10eps          # ~0.5 log10A
    # Cauchy global avg bound N A^{-25/4} vs needed N A^{-7}: ratio A^{3/4}
    log10_cauchy_loss = 0.75 * log10A
    # coarse-S attempt degree ~ N A^{-11/2} vs needed N A^{-7}: ratio A^{3/2}
    log10_coarseS_loss = 1.5 * log10A
    # gap-local exponents (pure A powers, N cancels)
    pool_per_gap_exp = 5.0                          # A^5
    sumTi_exp = 1.0 + 2 * 0.4                       # A k^2 ~ A^{9/5}
    local_alpha_exp = pool_per_gap_exp - sumTi_exp  # 16/5
    local_margin_exp = local_alpha_exp - 1.0        # 11/5 over budget A
    # random window: pool A^5, Ddeg ~ Lf=A^{9/2} (+AP A^{9/5} negligible); alpha~A^{1/2}
    random_window_alpha_exp = pool_per_gap_exp - 4.5  # 1/2
    # RP margins
    tR = math.ceil(4 * (log10A + math.log10(2)) / math.log10(2))
    log10Prod = tR * (math.log10(2) + log10A)       # (2A)^{t_R} lower-ish (2A+1 ignored)
    log10_prod_pi = None
    # log10 prod p_i >= k log10 X0, X0~k A^6: use A^{2/5} * (log10 k+6 log10A) in natural log ratio vs lambda
    # compute log10(prod) = k * log10(p_typ) huge (k=A^{0.4}); report log10(log10(prod)/log10(N)) style:
    k_val_exp = log10k
    # log10(k) = 0.4 log10A ; k itself =10^{0.4 log10A}
    log10_k = 0.4 * log10A
    log10_log10prod = log10_k + math.log10(log10p) if log10p > 0 else float('nan')
    row = {
        "lambda": lam,
        "log10A": log10A,
        "log10N": log10N,
        "log10_eps": log10eps,
        "log10_trivial_loss_A*eps(~sqrtA)": log10_trivial_loss,
        "log10_cauchy_loss(A^{3/4})": log10_cauchy_loss,
        "log10_coarseS_loss(A^{3/2})": log10_coarseS_loss,
        "pool_per_gap_exp_in_A": pool_per_gap_exp,
        "sum_Ti_gap_exp_in_A": sumTi_exp,
        "local_alpha_exp_in_A": local_alpha_exp,
        "local_margin_over_A_exp": local_margin_exp,
        "log10_local_alpha_lb": local_alpha_exp * log10A,
        "log10_(local_alpha_lb/A)": local_margin_exp * log10A,
        "random_window_alpha_exp_in_A": random_window_alpha_exp,
        "log10_(random_window_alpha/A)": (random_window_alpha_exp - 1.0) * log10A,
        "tR": tR,
        "log10_Prod_minus_p": log10Prod - log10p,
        "log10log10prod_pi_minus_log10N": log10_log10prod - math.log10(log10N) if log10N > 0 else None,
        "log10_(Eunif/(1/thr))_countermodel": (26/5 - 2) * log10A,  # A^{16/5}/8 up to const
    }
    rows.append(row)
    print(row)

with open("results/analytic_scaling_hcap.json", "w") as f:
    json.dump(rows, f, indent=2)
print("wrote results/analytic_scaling_hcap.json")
