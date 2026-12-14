"""Local search for a 30-element positive host with M <= 7.

A hit would prove n_+(7) >= 30 and hence n_max(7) >= 61 > 59.
A miss proves nothing (it is a search probe).
"""

import random
import sys
import time

sys.path.insert(0, ".")
from exact_indep import M  # noqa: E402

P29 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 44, 48, 52, 84]


def search(seed, budget, rng, max_val=200):
    cur = sorted(set(seed))
    assert len(cur) == 30
    cur_m = M(cur)
    best = (cur_m, cur)
    t0 = time.time()
    it = 0
    while it < budget and time.time() - t0 < 60:
        it += 1
        i = rng.randrange(30)
        x = rng.randint(1, max_val)
        if x in cur:
            continue
        cand = cur[:i] + cur[i + 1:] + [x]
        cand = sorted(cand)
        m = M(cand)
        # simulated annealing on M with occasional restarts of moves
        if m <= cur_m or rng.random() < 0.02:
            cur, cur_m = cand, m
            if m < best[0]:
                best = (m, cand)
                if m <= 7:
                    return best
    return best


def main():
    rng = random.Random(20261207)
    best = (99, None)
    for trial in range(400):
        # seeds: P29 + one element, or random perturbations
        if trial % 2 == 0:
            seed = P29 + [rng.choice([17, 19, 21, 23, 25, 27, 30, 31, 34, 38, 42, 46, 50, 56, 60, 72, 90])]
        else:
            seed = sorted(rng.sample(range(1, 120), 30))
        m, host = search(seed, 4000, rng)
        if m < best[0]:
            best = (m, host)
            print(f"trial {trial}: best M={m}")
    print(f"final best M={best[0]}")
    print(best[1])


if __name__ == "__main__":
    main()
