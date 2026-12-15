"""Round 8 Track A [Numerical-exact]: exact rational check of the summed-RHS algebra.

Identity checked (LG-AUDIT.md Sec.2):
  sum_{G in gaps(D)} A*(1 + sum_i T_i(|G|))
    = A*Gamma*(1 + A*k^2) + (A^2*(N-|D|)/2) * sum_{i != j} 1/(p_i p_j)
where T_i(L) = A*(1 + sum_{j != i} (L/(2*p_i*p_j) + 1))  (HCAP.md Sec.2).

All arithmetic is exact (fractions.Fraction). Random small cases plus edge
cases (k=0, k=1, D empty, D full). This checks the algebra only; the theorem
also needs pairwise-coprime odd moduli for the joint-class proof step.
Seed 20261215. Python 3.11.9. No numpy needed.
"""
import json
import random
from fractions import Fraction
from pathlib import Path


def gaps_of(N, D):
    """Connected components (as sorted lists) of [1..N] \\ D."""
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


def rhs_summed(N, D, ps, A):
    total = Fraction(0)
    for G in gaps_of(N, D):
        L = len(G)
        s = Fraction(0)
        for i, pi in enumerate(ps):
            Ti = Fraction(A) * (1 + sum(Fraction(L, 2 * pi * pj) + 1
                                       for j, pj in enumerate(ps) if j != i))
            s += Ti
        total += Fraction(A) * (1 + s)
    return total


def rhs_closed(N, D, ps, A):
    k = len(ps)
    gamma = len(gaps_of(N, D))
    pair = sum(Fraction(1, pi * pj)
               for i, pi in enumerate(ps) for j, pj in enumerate(ps) if i != j)
    return (Fraction(A * gamma * (1 + A * k * k))
            + Fraction(A * A * (N - len(D)), 2) * pair)


def main():
    rng = random.Random(20261215)
    cases = []
    # Edge cases deterministic.
    edge = [
        (20, set(), [3, 5, 7], 4),          # D empty, Gamma=1
        (20, set(range(1, 21)), [3, 5], 4),  # D full, Gamma=0
        (30, {5, 6, 17}, [], 3),             # k=0
        (30, {5, 6, 17}, [7], 3),            # k=1, pair sum empty
        (30, {1, 30}, [3, 5, 11, 13], 2),    # gaps touching boundaries
    ]
    for (N, D, ps, A) in edge:
        cases.append((N, D, ps, A))
    # Random small cases.
    pool_ps = [[], [3], [3, 5], [3, 5, 7], [5, 7, 11, 13], [3, 7, 11]]
    for _ in range(300):
        N = rng.randint(5, 60)
        ps = rng.choice(pool_ps)
        A = rng.choice([1, 2, 3, 4, 7, 10])
        density = rng.choice([0.0, 0.15, 0.4, 0.7, 1.0])
        D = {x for x in range(1, N + 1) if rng.random() < density}
        cases.append((N, D, ps, A))

    violations = 0
    examples = []
    for idx, (N, D, ps, A) in enumerate(cases):
        lhs, rhs = rhs_summed(N, D, ps, A), rhs_closed(N, D, ps, A)
        if lhs != rhs:
            violations += 1
            examples.append({"case": idx, "N": N, "k": len(ps), "A": A,
                             "lhs": str(lhs), "rhs": str(rhs)})
    summary = {
        "label": "Numerical-exact (Fraction); algebra identity only",
        "trials": len(cases),
        "violations": violations,
        "first_counterexamples": examples[:5],
        "seed": 20261215,
    }
    out = Path(__file__).resolve().parent.parent / "results" / "algebra_identity.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
