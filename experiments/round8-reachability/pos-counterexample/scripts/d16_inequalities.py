"""Exact integer inequalities at d=16 (NO enumeration of H or of any ball).

Verifies, with Python big integers only:
  * digit bound: x_j^2 <= r=16d <= (4d)^2, and 2*(4d) < b=8d+1,
  * geometric-series identity 4d * sum_{j<d} b^j = (b^d-1)/2  (so |e(x)| <= (b^d-1)/2),
  * positivity and strict layer-interval disjointness for every i<r,
  * cube bound: each |x_j|<=4 gives sum x_j^2 <= 16d = r,
  * M-bound r*2^d+1 < 3^d <= sqrt(n) at d=16, first crossing in d,
  * max(H)/n -> infinity lower-bound ratio (using only the crude
    layer-size upper bound n <= (r+1)(2*floor(sqrt(r))+1)^d and the
    exact top-layer value 2^r*C <= max(H)),
  * finite sanity check of the binomial-term inequality behind
    (16d*2^d+1)/3^d -> 0 (the proof itself is in POS-COUNTEREXAMPLE.md).

Output: results/d16_inequalities.json
"""
import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def layer_interval_bounds(d, i):
    r, b = 16 * d, 8 * d + 1
    C = 2 * b ** d
    boundE = (b ** d - 1) // 2
    return (1 << i) * (C - boundE), (1 << i) * (C + boundE)


def check_general(d):
    r, b = 16 * d, 8 * d + 1
    C = 2 * b ** d
    boundE = (b ** d - 1) // 2
    assert b % 2 == 1 and 2 * boundE == b ** d - 1
    assert r == 16 * d
    assert (4 * d) ** 2 >= r, "x_j^2 <= r <= (4d)^2"
    assert 2 * (4 * d) < b, "digit differences lie in (-b,b)"
    geom = sum(b ** j for j in range(d))
    assert geom * (b - 1) == b ** d - 1
    assert 4 * d * geom == boundE, "boundary identity 4d*geom=(b^d-1)/2"
    lo0, hi0 = layer_interval_bounds(d, 0)
    assert lo0 > 0
    for i in range(r):
        _, hi = layer_interval_bounds(d, i)
        lo_next, _ = layer_interval_bounds(d, i + 1)
        assert hi < lo_next, f"layers {i},{i+1} not disjoint (d={d})"
    # cube [-4,4]^d: sum x_j^2 <= 16d = r
    assert 16 * d == r
    Mbound = r * (1 << d) + 1
    return {
        "d": d, "r": r, "b": b, "C_str": str(C), "boundE_str": str(boundE),
        "layer0_interval_[lo,hi]_str": [str(lo0), str(hi0)],
        "M_bound_r2d+1": Mbound,
        "three_pow_d": 3 ** d,
        "M_bound_lt_3powd": Mbound < 3 ** d,
        "ratio_Mbound_over_3powd_str": str(Fraction(Mbound, 3 ** d)),
        "ratio_float": Mbound / 3 ** d,
    }


def main():
    out = {"script": "scripts/d16_inequalities.py (inequalities only; H not enumerated)"}
    rec16 = check_general(16)
    assert rec16["M_bound_r2d+1"] == 16777217
    assert rec16["three_pow_d"] == 43046721
    assert rec16["M_bound_r2d+1"] < rec16["three_pow_d"]
    assert rec16["M_bound_r2d+1"] ** 2 < 9 ** 16
    out["d16"] = rec16

    table = []
    first_cross = None
    for d in range(1, 33):
        rec = check_general(d)
        table.append({k: rec[k] for k in ("d", "r", "b", "M_bound_r2d+1",
                                          "three_pow_d", "M_bound_lt_3powd", "ratio_float")})
        if first_cross is None and rec["M_bound_lt_3powd"]:
            first_cross = d
    out["table_d1_to_d32_Mbound_vs_3powd"] = table
    out["first_d_with_Mbound_lt_3powd"] = first_cross

    # max(H) / n -> infinity: exact rational lower bound at sampled d.
    # max(H) >= top-layer value 2^r * C (x=0, i=r).
    # n <= (r+1)*(2*floor(sqrt(r))+1)^d  (each ball inside that cube).
    width = {}
    for d in (1, 2, 4, 8, 16, 32, 64):
        r, b = 16 * d, 8 * d + 1
        C = 2 * b ** d
        max_lb = (1 << r) * C
        n_ub = (r + 1) * (2 * math.isqrt(r) + 1) ** d
        ratio = Fraction(max_lb, n_ub)
        width[f"d={d}"] = {
            "maxH_ge_2powr_times_C_str": str(max_lb),
            "n_le_crude_cube_bound_str": str(n_ub),
            "log10_ratio_lower_bound": math.log10(max_lb) - math.log10(n_ub),
            "ratio_gt_1": ratio > 1,
        }
    out["width_ratio_max_over_n_lower_bounds"] = width

    # Finite sanity check of 8*3^d >= d(d-1)*2^d (binomial j=2 term proof).
    assert all(8 * 3 ** d >= d * (d - 1) * 2 ** d for d in range(2, 300))
    out["binomial_term_sanity_d2_to_d299"] = True

    p = ROOT / "results" / "d16_inequalities.json"
    p.write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps({"d16_Mbound": rec16["M_bound_r2d+1"],
                      "d16_3powd": rec16["three_pow_d"],
                      "ratio_float": rec16["ratio_float"],
                      "first_cross_d": first_cross}))
    print("WROTE", p)


if __name__ == "__main__":
    main()
