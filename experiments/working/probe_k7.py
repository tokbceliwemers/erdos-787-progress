"""Sanity check + first probe: can a 30-element positive host have M <= 7?

Seeds: the 29-positive part of the verified A59 host (famSeq 1) and local
neighbourhoods of it. This is only a search probe; a hit is a proof
(n_max(7) >= 61), a miss proves nothing.
"""

import sys
import time

sys.path.insert(0, ".")
from exact_indep import M  # noqa: E402

# famSeq 1 = oddBlock(7) ++ 2*A43 ; its positive part (from k7_feasibility_pilot):
P29 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 44, 48, 52, 84]


def main():
    t0 = time.time()
    m29 = M(P29)
    print(f"M(P29) = {m29}   ({time.time() - t0:.3f}s)")
    assert len(set(P29)) == 29

    # Probe: add one element x; report the best (smallest) M over a range.
    best = (10**9, None)
    t0 = time.time()
    cnt = 0
    for x in range(1, 400):
        if x in P29:
            continue
        m = M(P29 + [x])
        cnt += 1
        if m < best[0]:
            best = (m, x)
            print(f"  P29 + {{{x}}}: M = {m}")
            if m <= 7:
                print("HIT", sorted(P29 + [x]))
                return
    print(f"best single addition: M={best[0]} at x={best[1]}  ({cnt} probes, {time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
