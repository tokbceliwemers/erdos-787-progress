"""Cross-check the exact MIS solver against certified hosts with known M.

A43 (Lean: HasExactMaxSumAvoiding A43 6), A59 = famSeq 1 (Lean: exact 7),
and the 29/30-positive pieces. Also assembles the symmetric host
-P30 u {0} u P30 and computes its M exactly.
"""

import sys

sys.path.insert(0, ".")
from exact_indep import M  # noqa: E402

A43 = [-42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
       1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42]
P29 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 44, 48, 52, 84]
P30 = sorted(P29 + [17])

# famSeq 1 = oddBlock(7) ++ 2*A43 ; oddBlock(7) = [-15,-13,...,-1,1,...,15]
odd7 = [-(2 * j + 1) for j in range(8)] + [2 * j + 1 for j in range(8)]
A59 = sorted(odd7 + [2 * x for x in A43])


def main():
    print(f"|A43|={len(A43)} M={M(A43)} (Lean-certified 6)")
    print(f"|A59|={len(A59)} M={M(A59)} (Lean-certified 7)")
    print(f"|P29|={len(P29)} M={M(P29)}")
    print(f"|P30|={len(P30)} M={M(P30)}")

    # symmetric host of 61 elements
    S = sorted(set([-x for x in P30] + [0] + P30))
    print(f"|S|={len(S)} M={M(S)}   <- symmetric host built from P30")

    # also try the direct host P30 u (-P30) without zero, and P30 u {0}
    S2 = sorted(set([-x for x in P30] + P30))
    print(f"|S2|={len(S2)} M={M(S2)}")
    S3 = sorted(P30 + [0])
    print(f"|S3|={len(S3)} M={M(S3)}")


if __name__ == "__main__":
    main()
