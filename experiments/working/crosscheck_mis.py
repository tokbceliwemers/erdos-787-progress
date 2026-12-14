"""Stronger cross-check of the exact MIS solver vs brute force.

Random graphs, n up to 16, many densities, thousands of trials.
"""

import random
import sys

sys.path.insert(0, ".")
from exact_indep import max_independent_set_size  # noqa: E402


def brute(adj, n):
    best = 0
    for mask in range(1 << n):
        if mask.bit_count() <= best:
            continue
        ok = True
        m = mask
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if adj[v] & m:
                ok = False
                break
        if ok:
            best = mask.bit_count()
    return best


def main():
    rng = random.Random(20261207)
    trials = 0
    for _ in range(2000):
        n = rng.randint(1, 16)
        p = rng.choice([0.1, 0.2, 0.3, 0.5, 0.7, 0.9])
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        a = max_independent_set_size(adj, n)
        b = brute(adj, n)
        assert a == b, f"MISMATCH n={n} p={p} bb={a} brute={b} adj={adj}"
        trials += 1
    print(f"exact MIS solver: {trials} random graphs (n<=16) agree with brute force")


if __name__ == "__main__":
    main()
