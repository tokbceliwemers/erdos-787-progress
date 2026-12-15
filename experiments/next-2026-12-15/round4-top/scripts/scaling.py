"""Analytic scaling for TOP.md sec.5 [Arithmetic]: naive shape-sum vs
coverage-corrected budget ratio, density-cap check.  Log-domain arithmetic.
Scenarios for L_i=log2 k_i (i<d): (A) balanced: sum_{i<d} L_i = 4*(log2 A)^2
(t_R bound saturated, spread evenly); (B) G1PP sec.3.3 reading: each
L_i=(log lambda)^2/ln2.  L_d fixed by log2 k = lambda/ln2 - 8*log2 A.
Only asymptotics-large lambda are valid (Ld>0); small lambda are crossover.
"""
import json, math
from pathlib import Path


def analyse(lam, scenario):
    A = lam ** 3
    logA = math.log(A); log2A = math.log2(A)
    d = int(math.floor(2.16 * logA))
    total_L = lam / math.log(2) - 8 * log2A
    if scenario == "balanced":
        sum_low = 4 * log2A ** 2
        Ls_low = [sum_low / max(1, d - 1)] * (d - 1)
    else:
        each = (math.log(lam) ** 2) / math.log(2)
        Ls_low = [each] * (d - 1)
    Ld = total_L - sum(Ls_low)
    Ls = Ls_low + [Ld]
    if Ld <= 0 or any(L < 0 for L in Ls):
        return {"lambda": lam, "scenario": scenario, "valid": False, "Ld": Ld, "d": d}
    # log P, P = prod_i (1+2L_i)  [shape sum of 2^s]
    logP = sum(math.log1p(2 * L) for L in Ls)
    # weighted sum_j L_j(L_j+1)/(1+2L_j)  (log-sum-exp not needed; terms moderate)
    wsum = sum(L * (L + 1) / (1 + 2 * L) for L in Ls)
    log_weighted = logP + math.log(wsum) + math.log(math.log(2))  # sum_e (log|T|)2^s
    log_naive_cost_over_k = log_weighted - math.log(A)            # c=1
    log_naive_ratio = log_naive_cost_over_k - math.log(0.5)
    log_maxcov = sum(math.log1p(L) for L in Ls)
    log_cov_corr_ratio = log_naive_ratio - log_maxcov
    global_density = total_L * math.log(2) * (2 ** d) / A if d < 900 else float("inf")
    # restricted sum: only shapes with (log|T|)2^s <= A (density<=1 at c=1):
    # brute force only when shape count small is impossible here; report via
    # per-support bound instead in TOP.md text. Here: max over s of count_s *
    # (max log|T| 2^s /A) restricted s.t. 2^s * (d*maxL*ln2) <= A.
    return {"lambda": lam, "scenario": scenario, "valid": True, "A": A, "d": d,
            "log2k": total_L, "Ld": Ld, "L_low_each": Ls_low[0],
            "log_naive_cost_over_k": log_naive_cost_over_k,
            "log_naive_ratio_to_budget": log_naive_ratio,
            "log_maxcov": log_maxcov,
            "log_coverage_corrected_ratio": log_cov_corr_ratio,
            "coverage_corrected_ratio": math.exp(log_cov_corr_ratio) if abs(log_cov_corr_ratio) < 700 else None,
            "global_shape_density_needed_c1": global_density,
            "log_global_density": math.log(global_density) if global_density > 0 else None}


def main():
    out = []
    for lam in [10 ** 4, 10 ** 5, 10 ** 6]:
        for sc in ["balanced", "g1pp33"]:
            r = analyse(lam, sc)
            out.append(r)
            print(json.dumps(r, indent=1))
    p = Path(__file__).resolve().parent.parent / "results" / "scaling.json"
    p.write_text(json.dumps(out, indent=2))
    print("wrote", p)


if __name__ == "__main__":
    main()
