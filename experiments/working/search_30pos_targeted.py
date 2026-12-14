"""Targeted local search for a 30-element positive host with M <= 7.

Move: pick a maximum independent set I (size M), replace one x in I by a
fresh y. Accept if M does not increase (with occasional uphill moves).
A hit would prove n_max(7) >= 61; a miss is search evidence only.
"""

import random
import sys
import time

sys.path.insert(0, ".")
from exact_indep import conflict_graph, max_independent_set_size  # noqa: E402

P29 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 44, 48, 52, 84]


def max_indep_set(adj, n):
    """Return one maximum independent set as a list of vertices."""
    best = [[]]

    def rec(P, chosen):
        if not P:
            if len(chosen) > len(best[0]):
                best[0] = list(chosen)
            return
        if len(chosen) + P.bit_count() <= len(best[0]):
            return
        v = (P & -P).bit_length() - 1
        rec(P & ~(adj[v] | (1 << v)), chosen + [v])
        rec(P & ~(1 << v), chosen)

    rec((1 << n) - 1, [])
    return best[0]


def M_and_set(elems):
    adj, n = conflict_graph(elems)
    a = max_independent_set_size(adj, n)
    return a, max_indep_set(adj, n)


def search(seed, seconds, rng):
    host = sorted(seed)
    cur, cur_set = M_and_set(host)
    best = cur
    t0 = time.time()
    it = 0
    while time.time() - t0 < seconds:
        it += 1
        i = rng.choice(cur_set)
        x = host[i]
        y = rng.randint(1, 150)
        if y in host:
            continue
        cand = sorted([z for z in host if z != x] + [y])
        m, mset = M_and_set(cand)
        if m <= cur or rng.random() < 0.01:
            host, cur, cur_set = cand, m, mset
            if m < best:
                best = m
                if m <= 7:
                    return m, cand, it
    return best, host, it


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 120
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    seed = P29 + [rng.choice([17, 19, 21, 23, 25, 27, 30])] if rng.random() < 0.5 else rng.sample(range(1, 120), 30)
    m, host, it = search(seed, seconds, rng)
    print(f"seed_process={sys.argv[2] if len(sys.argv)>2 else 1} best_M={m} iterations={it}")
    print(host)


if __name__ == "__main__":
    main()
