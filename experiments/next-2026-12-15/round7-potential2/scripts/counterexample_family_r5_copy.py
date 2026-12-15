"""Explicit family refuting (star) P_i <= 2i^2-2i (Round5 R5-D discovery).

Construction (see POTENTIAL.md Sec.4 for proof):
 integers a>=4, s>=1, M=10*a^2 (any M satisfying the listed inequalities works).
 Low  = {M+1+i : 0<=i<a}
 High = {2M-a^2+1+j*a : 0<=j<a}
 D    = {h-l : h in High, l in Low}  = interval [M-a^2-a+1, M-a], |D|=a^2
 P2   = {floor((M+a)/2)+1+t : 0<=t<s}
 A = Low | High | D | P2   (disjoint ranges, verified below)
Claim: greedy picks are exactly High, Low, P2 (in that descending order);
D elements are all blocked by a Low pick (d + l = h).
Each p in P2 has U_p >= |D| = a^2 (D subset (p,2p)), so at i=2a+s:
 P_i >= s*a^2 + a^2,   bound (star) = 2i(i-1).
With s=a: P_i >= (a+1)a^2 vs bound 18a^2-6a -> excess -> +infinity (~a^3).
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, check_increment_identity, check_R_identity

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def build(a, s=None, M=None):
    if s is None: s = a
    if M is None: M = 10 * a * a
    Low = [M + 1 + i for i in range(a)]
    High = [2 * M - a * a + 1 + j * a for j in range(a)]
    D = sorted({h - l for h in High for l in Low})
    p0 = (M + a) // 2 + 1
    P2 = [p0 + t for t in range(s)]
    A = sorted(set(Low) | set(High) | set(D) | set(P2))
    info = {"a": a, "s": s, "M": M, "Low": Low, "High": High, "D": D, "P2": P2, "p0": p0}
    return A, info

def check_claims(a, s=None, M=None):
    A, info = build(a, s, M)
    Low, High, D, P2, Mv = info["Low"], info["High"], info["D"], info["P2"], info["M"]
    # disjointness + sizes
    assert len(D) == a * a, len(D)
    assert D == list(range(Mv - a * a - a + 1, Mv - a + 1))
    assert len(A) == len(Low) + len(High) + len(D) + len(P2)
    assert max(P2) < min(D) and max(D) < min(Low) and max(Low) < min(High)
    assert max(P2) <= 5 * Mv // 8 + 1
    # pairwise sums of P2 exceed M+a (max Low) and are below min High: not blocked by earlier P2
    assert min(P2) * 2 > Mv + a or (2 * min(P2) > Mv + a)
    p = profile(A)
    assert not check_increment_identity(p) and not check_R_identity(p)
    expected_picks = sorted(High, reverse=True) + sorted(Low, reverse=True) + sorted(P2, reverse=True)
    picks_ok = (p["B"] == expected_picks)
    i = 2 * a + len(P2)
    P_i = p["P"][i - 1]; bound = 2 * i * (i - 1); exc = P_i - bound
    # exact per-pick U for P2
    U_P2 = p["U"][2 * a:]
    row = {"a": a, "s": len(P2), "M": Mv, "n": p["n"], "k": p["k"], "i_target": i,
           "picks_exactly_as_claimed": picks_ok,
           "P_at_i": P_i, "bound_2i2_2i": bound, "excess_at_i": exc,
           "ratio_at_i": P_i / bound,
           "U_P2_min": min(U_P2) if U_P2 else None, "U_P2": U_P2,
           "R_at_i": p["R"][i - 1], "S_at_i": p["S"][i - 1],
           "max_excess_ge2": p["max_excess_i_ge2"], "argmax_excess": p["argmax_excess_1based"],
           "sumU": p["sumU"], "sumU_over_k2": p["sumU"] / p["k"] ** 2,
           "lower_bound_(s+1)a2": (len(P2) + 1) * a * a}
    print(f"a={a} s={len(P2)} M={Mv} n={p['n']} k={p['k']} picks_ok={picks_ok} "
          f"i={i} P_i={P_i} bound={bound} excess={exc} ratio={P_i/bound:.3f} U_P2_min={min(U_P2)} R_i={p['R'][i-1]} S_i={p['S'][i-1]}")
    assert picks_ok
    return row, A, p

def main():
    rows = []
    saved = {}
    for a in [4, 6, 8, 10, 12, 16, 17, 18, 20, 24, 30, 40]:
        row, A, p = check_claims(a)
        rows.append(row)
        if a in (16, 17, 18, 20):
            saved[f"a{a}"] = A
    # s=2a variant at a=12,20
    for a, s in [(12, 24), (20, 40), (20, 10)]:
        row, A, p = check_claims(a, s=s)
        rows.append(row)
    json.dump({"rows": rows}, open(os.path.join(ROOT, "results", "counterexample_family.json"), "w"), indent=1)
    for lab, A in saved.items():
        a = int(lab[1:])
        json.dump({"A": A, "family": "star-refuting two-cluster difference family", "a": a, "s": a, "M": 10 * a * a},
                  open(os.path.join(ROOT, "instances", f"star_refuting_a{a}.json"), "w"), indent=1)
    print("saved results/counterexample_family.json and instances/star_refuting_a{16,17,18,20}.json")

if __name__ == "__main__":
    main()
