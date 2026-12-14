"""Can the certified A59 host (M = 7) be extended or perturbed to 60+ elements?

A hit -- a host of size >= 60 with M <= 7 -- would prove n_max(7) >= 61.
A miss is search evidence only. Exact MIS, cross-checked on A59 itself.
"""

import sys
import time

sys.path.insert(0, ".")
from exact_indep import M  # noqa: E402

A43 = [-42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
       1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42]
odd7 = [-(2 * j + 1) for j in range(8)] + [2 * j + 1 for j in range(8)]
A59 = sorted(odd7 + [2 * x for x in A43])


def main():
    assert len(A59) == 59
    m = M(A59)
    print(f"M(A59) = {m} (Lean-certified 7)")
    assert m == 7
    best = (99, None)
    t0 = time.time()
    for x in range(-200, 201):
        if x in A59:
            continue
        cand = sorted(A59 + [x])
        mm = M(cand)
        if mm < best[0]:
            best = (mm, x)
            print(f"  A59 + {{{x}}}: M = {mm}  ({time.time() - t0:.1f}s)")
    print(f"best extension M = {best[0]} at x = {best[1]}")


if __name__ == "__main__":
    main()
