"""Round 8 Track A [Toy / Numerical-exact]: brute-force mechanism check of the
corrected summed local bound on small finite analogues.

For random small instances (N<=18, moduli 3,5, U = AP classes residue 1,
D = 1-2 random intervals, F subseteq U union D random, X random):
  compute alpha(G(X,F)) EXACTLY by memoised branch-and-bound, and check
  alpha <= A_cap  ==>  |X\\(U union D)| <= sum_G A_cap*(1+sum_i T_i(|G|))
  (and the per-gap version). Equivalently pool > RHS ==> alpha > A_cap.

This is a finite mechanism sanity check only [Toy]: A_cap is a free toy
budget, not literal A=C*lambda^3. The paper proof (LG-AUDIT.md Sec.2) is
the general argument. Seed 20261215.
"""
import json
import random
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def gaps_of(N, D):
    gaps, cur = [], []
    for x in range(1, N + 1):
        if x in D:
            if cur:
                gaps.append(cur)
                cur = []
        else:
            cur.append(x)
    if cur:
        gaps.append(cur)
    return gaps


def alpha_exact(X, F):
    """Exact independence number of G(X,F) via memoised branching."""
    X = sorted(X)
    idx = {x: i for i, x in enumerate(X)}
    adj = [0] * len(X)  # bitmask of neighbours (excluding self)
    for a_pos, x in enumerate(X):
        for y in X:
            if y != x and (x + y) % 2 == 0 and (x + y) // 2 in F:
                adj[a_pos] |= 1 << idx[y]

    @lru_cache(maxsize=None)
    def solve(mask):
        if mask == 0:
            return 0
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        # exclude v
        best = solve(mask ^ (1 << v))
        # include v: drop v and its neighbours
        m2 = mask & ~(1 << v) & ~adj[v]
        cand = 1 + solve(m2)
        return cand if cand > best else best

    return solve((1 << len(X)) - 1)


def Ti(L, i, ps, A):
    return Fraction(A) * (1 + sum(Fraction(L, 2 * ps[i] * pj) + 1
                                  for j, pj in enumerate(ps) if j != i))


def main():
    rng = random.Random(20261215)
    ps = [3, 5]
    trials, violations = 0, 0
    n_alpha_le = 0
    n_pool_gt = 0
    examples = []
    for _ in range(400):
        N = rng.randint(12, 18)
        U = {x for x in range(1, N + 1) if x % 3 == 1 or x % 5 == 1}
        D = set()
        for _iv in range(rng.choice([1, 2])):
            a = rng.randint(1, N)
            b = min(N, a + rng.randint(0, 3))
            D.update(range(a, b + 1))
        cover = U | D
        F = {x for x in sorted(cover) if rng.random() < 0.7}
        if not F:
            continue
        xsize = rng.randint(max(1, len(F)), min(N, len(F) + 8))
        X = set(rng.sample(range(1, N + 1), xsize))
        A = rng.choice([2, 3])
        gaps = gaps_of(N, D)
        rhs = sum(Fraction(A) * (1 + sum(Ti(len(G), i, ps, A) for i in range(len(ps))))
                  for G in gaps)
        pool = X - cover
        per_gap_ok = all(
            len(pool & set(G)) <= Fraction(A) * (1 + sum(Ti(len(G), i, ps, A)
                                                         for i in range(len(ps))))
            for G in gaps)
        alpha = alpha_exact(X, F)
        trials += 1
        if alpha <= A:
            n_alpha_le += 1
            if len(pool) > rhs or not per_gap_ok:
                violations += 1
                examples.append({"N": N, "A": A, "alpha": alpha,
                                 "pool": len(pool), "rhs": str(rhs)})
        if len(pool) > rhs:
            n_pool_gt += 1
            assert alpha > A, "contrapositive violated"

    # Regime 2 [Toy]: large gaps, dense pool; alpha certified > A_cap by a
    # *verified greedy independent set* (alpha_lb), never by exact alpha.
    def greedy_alpha_lb(X, F):
        Xset = set(X)
        neigh = {}
        for x in X:
            s = set()
            for y in F:
                xp = 2 * y - x
                if xp != x and xp in Xset:
                    s.add(xp)
            neigh[x] = s
        selected, blocked = [], set()
        for x in sorted(X, key=lambda v: len(neigh[v])):
            if x not in blocked:
                selected.append(x)
                blocked.add(x)
                blocked.update(neigh[x])
        # verify independence exactly
        S = set(selected)
        assert all(not (neigh[x] & S) for x in selected)
        return len(selected)

    ps2 = [101, 103]
    N2, A2 = 3000, 10
    U2 = {x for x in range(1, N2 + 1) if x % ps2[0] == 1 or x % ps2[1] == 1}
    D2 = set(range(1000, 1100)) | set(range(2000, 2100))
    F2 = U2 | D2
    gaps2 = gaps_of(N2, D2)
    rhs2 = sum(Fraction(A2) * (1 + sum(Ti(len(G), i, ps2, A2)
                                       for i in range(len(ps2))))
               for G in gaps2)
    eligible = sorted(set(range(1, N2 + 1)) - F2)
    reg2 = []
    for _t in range(10):
        X2 = set(rng.sample(eligible, 2000))
        alb = greedy_alpha_lb(sorted(X2), F2)
        reg2.append({"pool": len(X2), "rhs": str(rhs2),
                     "pool_gt_rhs": len(X2) > rhs2, "alpha_lb_greedy": alb,
                     "alpha_lb_gt_Acap": alb > A2})
    reg2_pool_gt = sum(1 for r in reg2 if r["pool_gt_rhs"])
    reg2_both = sum(1 for r in reg2 if r["pool_gt_rhs"] and r["alpha_lb_gt_Acap"])
    summary = {
        "label": "Toy finite analogue; alpha exact by branch-and-bound; "
                 "A_cap free (not literal A=C lambda^3)",
        "trials": trials,
        "trials_with_alpha_le_Acap": n_alpha_le,
        "trials_with_pool_gt_RHS": n_pool_gt,
        "violations_alpha_le_but_pool_gt_RHS": violations,
        "first_counterexamples": examples[:5],
        "seed": 20261215,
        "N_range": "12..18 (regime 1)",
        "moduli": ps,
        "regime2_large_gap": {
            "N": N2, "moduli": ps2, "A_cap": A2, "gap_lengths": [len(G) for G in gaps2],
            "rhs": str(rhs2), "trials": reg2,
            "pool_gt_rhs_count": reg2_pool_gt,
            "pool_gt_rhs_and_alpha_lb_gt_Acap_count": reg2_both,
            "note": "alpha_lb is a verified greedy independent set (rigorous lower "
                    "bound on alpha); pool>RHS trials certify alpha>A_cap via the "
                    "contrapositive and independently via alpha_lb",
        },
    }
    out = Path(__file__).resolve().parent.parent / "results" / "toy_gap_bound.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
