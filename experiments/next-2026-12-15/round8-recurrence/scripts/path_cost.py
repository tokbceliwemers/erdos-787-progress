"""Round 8 Track C: analytic path-cost numerics for the 2D recurrence.

Parameters (R4/R5 family B, C=1): A = lam^3, k = ceil(A^{2/5}),
P0 = ceil(k A^6) (smallest prime modulus lower bound), p_j in [P0, 2 P0],
t_R = ceil(4 log2(2A)), lam = log(2N) (natural log), so log N ~ lam.

Computes (all logarithms natural):
  * R = smallest r with P0^r > span (integral case), R_t for scaled span 2^t (N-1)
  * crude path bound:  logB <= log(2(t+R+1)) + (t+R)log2 + (t+R+1)logA + sum_{r<R} log(k-r)
  * exact DP solution B(i,r) of B = A + A B(i+1,r) + A(k-r) B(i,r+1),
    B(t,r<R)=0, B(i,R)=1, evaluated in log-domain (logsumexp).
  * terminal-weighted DP for MIXEXTRACT / 2lvl with U = APs only, using proved
    occupancy bounds b(t,0) <= |residual|, b(t,r>=1) <= #blocks (block length < P0).
  * AP + coarse-periodic-mask DP for F^{2lvl} (doubled cells, factor 2 per step,
    w_coarse <= L_c, w_AP <= 1), terminal 0.
  * AP + block-prime-mask DP for MIXEXTRACT (one block mask mod M>N reaches
    spatial boundary; sum over blocks of w = b*L), terminal 0.

These are exponent checks for the bounds proved in RECURRENCE.md, not
independent proofs.  Crossover at small lam is expected and reported.
"""
import json
import math
import os

OUT = os.path.join(os.path.dirname(__file__), "..", "results", "path_cost.json")
NEG = -1e100


def logsumexp(terms):
    m = max(terms)
    if m <= NEG / 2:
        return NEG
    return m + math.log(sum(math.exp(t - m) for t in terms if t > NEG / 2))


def dp_ap(t, R, k, logA, terminal_logs=None):
    """log B(0,0) for AP recurrence. terminal_logs[r] = log b(t,r) for r<R
    (default -inf i.e. 0). B(i,R)=0 in log (value 1)."""
    # Bnext[r] = log B(i+1, r); Bright not needed separate: iterate r descending
    if terminal_logs is None:
        terminal_logs = [NEG] * R
    # i = t row
    Brow = [NEG] * (R + 1)
    for r in range(R):
        Brow[r] = terminal_logs[r]
    Brow[R] = 0.0  # value 1 (spatial bound; also upper bound at i=t)
    for i in range(t - 1, -1, -1):
        new = [NEG] * (R + 1)
        new[R] = 0.0
        for r in range(R - 1, -1, -1):
            terms = [logA]  # A * 1
            if Brow[r] > NEG / 2:
                terms.append(logA + Brow[r])
            if new[r + 1] > NEG / 2 and k - r > 0:
                terms.append(logA + math.log(k - r) + new[r + 1])
            new[r] = logsumexp(terms)
        Brow = new
    return Brow[0]


def dp_ap_coarse(t, R, Rc, k, logA, logLc):
    """Doubled-cell DP for AP masks + one coarse mask (factor 2 per step).
    State (i, eps, r): eps=1 if coarse mask already fixed.
    Spatial: r>=R (eps=0) or r>=Rc (eps=1) -> value 1.
    Terminal i=t: value 0 unless spatial.
    Transitions (aggregated): vertical A*2; AP horiz A*2*(k-r);
    coarse horiz (eps=0 only) A*2*L_c.  Source term A."""
    log2 = math.log(2.0)
    # rows i=t: log values [eps][r]
    def spatial(eps, r):
        return r >= (Rc if eps else R)
    row = {0: [NEG] * (R + 1), 1: [NEG] * (R + 1)}
    for eps in (0, 1):
        for r in range(R + 1):
            row[eps][r] = 0.0 if spatial(eps, r) else NEG
    for i in range(t - 1, -1, -1):
        new = {0: [NEG] * (R + 1), 1: [NEG] * (R + 1)}
        for eps in (0, 1):
            for r in range(R + 1):
                if spatial(eps, r):
                    new[eps][r] = 0.0
        # eps=1 first? transitions only increase r or eps, and i+1 row is old.
        # AP horiz goes r->r+1 same eps, coarse eps 0->1 same r (new row just computed for eps=1 at same i? coarse goes to new[1][r] which depends on new[1][r+1] ...)
        # Compute eps=1 descending r, then eps=0 descending r using new[1].
        for eps in (1, 0):
            for r in range(R - 1, -1, -1):
                if spatial(eps, r):
                    continue
                terms = [logA]
                if row[eps][r] > NEG / 2:
                    terms.append(logA + log2 + row[eps][r])
                if new[eps][r + 1] > NEG / 2 and k - r > 0:
                    terms.append(logA + log2 + math.log(k - r) + new[eps][r + 1])
                if eps == 0 and new[1][r] > NEG / 2:
                    terms.append(logA + log2 + logLc + new[1][r])
                new[eps][r] = logsumexp(terms)
        row = new
    return row[0][0]


def dp_ap_blockmask(t, R, k, logA, log_bL):
    """AP masks (odd, factor 1) + block masks mod M>N (odd primes, w=L each,
    b blocks; adding one reaches spatial boundary value 1).
    At node (i,r) the block contribution is A * (sum_j w_j) * 1 = A*b*L."""
    Brow = [NEG] * (R + 1)
    Brow[R] = 0.0
    for i in range(t - 1, -1, -1):
        new = [NEG] * (R + 1)
        new[R] = 0.0
        for r in range(R - 1, -1, -1):
            terms = [logA, logA + log_bL]  # source A ; A*b*L*1
            if Brow[r] > NEG / 2:
                terms.append(logA + Brow[r])
            if new[r + 1] > NEG / 2 and k - r > 0:
                terms.append(logA + math.log(k - r) + new[r + 1])
            new[r] = logsumexp(terms)
        Brow = new
    return Brow[0]


def analyse(lam):
    logA = 3.0 * math.log(lam)
    A = lam ** 3
    k = int(math.ceil(math.exp(0.4 * logA)))
    logk = math.log(k)
    logP0 = math.log(k) + 6.0 * logA  # log(k A^6), ceil ignored (<<1 level)
    t = int(math.ceil(4.0 * math.log2(2.0 * A)))
    logN = lam - math.log(2.0)
    logspan = logN  # log(N-1) ~ logN
    R = int(math.floor(logspan / logP0)) + 1
    logspan_t = logspan + t * math.log(2.0)
    Rt = int(math.floor(logspan_t / logP0)) + 1

    fall = sum(math.log(k - r) for r in range(R))
    log_crude = (math.log(2.0 * (t + R + 1)) + (t + R) * math.log(2.0)
                 + (t + R + 1) * logA + fall)
    log_dp = dp_ap(t, R, k, logA)
    log_dp_scaled = dp_ap(t, Rt, k, logA)

    # --- MIXEXTRACT terminal-weighted, U = APs only ---
    # log b_blocks = 0.5*logN - 3 logA ; L = A^2
    logb_mix = 0.5 * logN - 3.0 * logA
    logL_mix = 2.0 * logA
    occ_mix = [logb_mix + logL_mix] + [logb_mix] * (R - 1) if R >= 1 else []
    log_mix_term = dp_ap(t, R, k, logA, terminal_logs=occ_mix)
    # MIX with block masks included (terminal 0)
    log_mix_blockmask = dp_ap_blockmask(t, R, k, logA, logb_mix + logL_mix)

    # --- 2lvl terminal-weighted, U = APs only ---
    # b_c ~ N / A^11 ; |D| = b_c * L_f, L_f = A^{9/2}
    logbc = logN - 11.0 * logA
    logLf = 4.5 * logA
    occ_2lvl = [logbc + logLf] + [logbc] * (R - 1) if R >= 1 else []
    log_2lvl_term = dp_ap(t, R, k, logA, terminal_logs=occ_2lvl)

    # --- 2lvl with coarse mask, U' = APs + coarse periodic (mod S~A^11, |R|=L_c~A^8) ---
    logS = 11.0 * logA
    logLc = 8.0 * logA
    Rc = int(math.floor(max(logspan - logS, 0.0) / logP0)) + 1 if logspan > logS else 0
    Rc = min(Rc, R)
    log_2lvl_coarse = dp_ap_coarse(t, R, Rc, k, logA, logLc)

    # --- Phase-1 hybrid natural singleton estimate (reachable; must fail) ---
    # h ~ log(lam)/(2 log 3); |F_h| ~ N / sqrt(lam); A^h factor.
    h = math.log(lam) / (2.0 * math.log(3.0))
    log_hybrid_singleton = (logN - 0.5 * math.log(lam)) + h * logA

    return {
        "lam": lam, "logA": logA, "k": k, "t_R": t, "logP0": logP0,
        "R": R, "R_scaled": Rt, "logN": logN,
        "pred_exponent_ratio": (logA + logk) / logP0,
        "log_crude": log_crude, "log_crude_over_lam": log_crude / lam,
        "log_dp": log_dp, "log_dp_over_lam": log_dp / lam,
        "log_dp_scaled": log_dp_scaled, "log_dp_scaled_over_lam": log_dp_scaled / lam,
        "mix_aponly_terminal_logdp": log_mix_term,
        "mix_aponly_over_lam": log_mix_term / lam,
        "mix_blockmask_logdp": log_mix_blockmask,
        "mix_blockmask_over_lam": log_mix_blockmask / lam,
        "lvl2_aponly_terminal_logdp": log_2lvl_term,
        "lvl2_aponly_over_lam": log_2lvl_term / lam,
        "lvl2_coarse_logdp": log_2lvl_coarse,
        "lvl2_coarse_Rc": Rc,
        "lvl2_coarse_over_lam": log_2lvl_coarse / lam,
        "hybrid_singleton_log_est": log_hybrid_singleton,
        "hybrid_singleton_over_lam": log_hybrid_singleton / lam,
        "verdicts_vs_logN": {
            "ap_dp_lt_logN": bool(log_dp < logN),
            "mix_aponly_lt_logN": bool(log_mix_term < logN),
            "mix_blockmask_lt_logN": bool(log_mix_blockmask < logN),
            "lvl2_aponly_lt_logN": bool(log_2lvl_term < logN),
            "lvl2_coarse_lt_logN": bool(log_2lvl_coarse < logN),
            "hybrid_singleton_lt_logN": bool(log_hybrid_singleton < logN),
        },
    }


def main():
    rows = [analyse(lam) for lam in (1e3, 1e4, 1e5)]
    out = {"rows": rows, "note": "C=1; logs natural; see RECURRENCE.md"}
    with open(OUT, "w") as f:
        json.dump(out, f, indent=2)
    for r in rows:
        print(f"lam={r['lam']:.0f} k={r['k']} t_R={r['t_R']} R={r['R']} R_t={r['R_scaled']} "
              f"logP0={r['logP0']:.2f} pred_ratio={r['pred_exponent_ratio']:.4f}")
        print(f"  AP crude logB/lam={r['log_crude_over_lam']:.4f}  DP logB/lam={r['log_dp_over_lam']:.4f}  "
              f"scaled DP/lam={r['log_dp_scaled_over_lam']:.4f}  logN={r['logN']:.1f} logDP={r['log_dp']:.1f}")
        print(f"  MIX AP-only terminal/lam={r['mix_aponly_over_lam']:.4f}  MIX blockmask/lam={r['mix_blockmask_over_lam']:.4f}")
        print(f"  2lvl AP-only terminal/lam={r['lvl2_aponly_over_lam']:.4f}  2lvl coarse(Rc={r['lvl2_coarse_Rc']})/lam={r['lvl2_coarse_over_lam']:.4f}")
        print(f"  hybrid singleton est/lam={r['hybrid_singleton_over_lam']:.4f}  verdicts={r['verdicts_vs_logN']}")


if __name__ == "__main__":
    main()
