"""Round 8 Track A [Analytic scaling]: log10-domain exponent/upper-bound checks.

Conventions as HCAP analytic_scaling_hcap.py: C=1, A=lambda^3, N=e^lambda/2,
log10N = lambda/ln(10) - log10(2). Constants from LG-AUDIT.md Sec.3 are
tracked in the named upper bounds; the dominant content is the A-exponent
and, for MIXEXTRACT, the A^{29/5}/sqrt(N) term. This script is supporting
scaling evidence only; proofs are in LG-AUDIT.md.

Computes:
 (a) F^2lvl tight split (U=F_AP subset F, D=fine blocks):
     Gamma <= 2N/A^11, pair sum <= A^{-12}, n >= N/(8A^6),
     RHS_sum <= term1 + term2 (closed formula), pool >= n, margin pool/RHS.
 (b) MIXEXTRACT tight split (U=F_AP subset F, D=random blocks):
     Gamma <= 2 sqrt(N)/A^3, pair sum <= A^{-12}, n >= N/(8A^6),
     same RHS bound; margin pool/RHS. (AP-HIT not used.)
 (c) Wasteful AP-only overcover (audit Sec.1.3/3.3): 5 primes in
     [X0,2X0], X0=A^7, F = one AP class (n ~ N/X0), U = union of all 5,
     D empty. (n-|D|)/Gamma = n exceeds the averaged threshold by
     ~X0/A^2 = A^5, yet |U| >= 2n for large N so min pool over |X|>=2n
     is 0: the (n-|D|)/Gamma inference fails. Tight subcover compared.
"""
import json
import math
from pathlib import Path


def logsumexp10(a, b):
    m = max(a, b)
    return m + math.log10(10 ** (a - m) + 10 ** (b - m))


rows = []
for lam in [100, 1000, 10000, 100000]:
    log10A = 3 * math.log10(lam)
    log10N = lam / math.log(10) - math.log10(2)
    A = 10.0 ** log10A
    log10k = 0.4 * log10A                      # k = A^{2/5}
    log10n_lb = log10N - 6 * log10A - math.log10(8)   # n >= N/(8 A^6)
    # 1 + A k^2 <= 5 A^{9/5} for A large (audit bound); log10:
    log10_1Ak2_ub = math.log10(5) + (9 / 5) * log10A
    pair_ub_log10 = -12 * log10A               # sum_{i!=j} 1/(p_i p_j) <= S1^2 <= A^-12
    # term2 (both families): (A^2 N / 2) * pair
    term2_log10 = 2 * log10A + log10N - math.log10(2) + pair_ub_log10

    # (a) F^2lvl: Gamma <= 2N/A^11
    gamma2_log10 = math.log10(2) + log10N - 11 * log10A
    t1_2lvl = log10A + gamma2_log10 + log10_1Ak2_ub
    rhs_2lvl = logsumexp10(t1_2lvl, term2_log10)
    # |U|/n in [1/(1+16 A^{-1/2}), 1]
    deficit_2lvl = 16 * A ** -0.5

    # (b) MIXEXTRACT tight: Gamma <= 2 sqrt(N)/A^3
    gammaM_log10 = math.log10(2) + 0.5 * log10N - 3 * log10A
    t1_mix = log10A + gammaM_log10 + log10_1Ak2_ub
    rhs_mix = logsumexp10(t1_mix, term2_log10)
    log10_deficit_mix = math.log10(16) + 5 * log10A - 0.5 * log10N  # <=16 A^5/sqrt(N), in log10

    # (c) Wasteful overcover: X0 = A^7, n ~ N/X0 (within factor 2; exponent-level)
    log10X0 = 7 * log10A
    log10n_waste = log10N - log10X0            # scale only (factor <=2 ignored, labelled)
    thr_waste_log10 = log10N - 12 * log10A     # A * sum T_i(N) ~ A^2 N / X0^2, exponent-level
    ratio_thr_over_n_log10 = thr_waste_log10 - log10n_waste  # ~ -5 log10A
    # tight subcover RHS = A(1+A) ~ A^2
    margin_tight_log10 = log10n_waste - 2 * log10A

    rows.append({
        "lambda": lam,
        "log10A": log10A,
        "log10N": log10N,
        "F2lvl": {
            "log10_Gamma_ub": gamma2_log10,
            "log10_term1_ub": t1_2lvl,
            "log10_term2_ub": term2_log10,
            "log10_RHSsum_ub": rhs_2lvl,
            "log10_n_lb": log10n_lb,
            "log10_(pool_lb/RHS_ub)_margin": log10n_lb - rhs_2lvl,
            "U_over_n_lower_bound": 1.0 / (1.0 + deficit_2lvl),
            "residual_deficit_ub_16A^-1/2": deficit_2lvl,
        },
        "MIX_tight": {
            "log10_Gamma_ub": gammaM_log10,
            "log10_term1_ub": t1_mix,
            "log10_term2_ub": term2_log10,
            "log10_RHSsum_ub": rhs_mix,
            "log10_n_lb": log10n_lb,
            "log10_(pool_lb/RHS_ub)_margin": log10n_lb - rhs_mix,
            "log10_residual_deficit_ub_16A^5/sqrtN": log10_deficit_mix,
        },
        "wasteful_overcover": {
            "log10X0": log10X0,
            "log10n_scale": log10n_waste,
            "log10_threshold_scale": thr_waste_log10,
            "log10_(threshold/n)_scale": ratio_thr_over_n_log10,
            "min_pool_over_n": 0.0,
            "note": "|U|>=2n for large N (5 APs in [X0,2X0], overlaps o(n)); "
                    "X subseteq U, |X|=2n gives pool 0",
            "tight_subcover_log10_(n/RHS_tight)_scale": margin_tight_log10,
        },
    })

summary = {
    "label": "Analytic scaling (log10 upper bounds/exponents, C=1); paper proof in LG-AUDIT.md",
    "rows": rows,
}
out = Path(__file__).resolve().parent.parent / "results" / "analytic_scaling_lg.json"
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
for r in rows:
    print(r["lambda"],
          "2lvl margin dex %.2f" % r["F2lvl"]["log10_(pool_lb/RHS_ub)_margin"],
          "MIX margin dex %.2f" % r["MIX_tight"]["log10_(pool_lb/RHS_ub)_margin"],
          "waste thr/n dex %.2f" % r["wasteful_overcover"]["log10_(threshold/n)_scale"])
print(f"wrote {out}")
