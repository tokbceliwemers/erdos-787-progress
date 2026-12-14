"""Independent finite audit of the phase-concentration lemma.

Claim (luna_adaptive_grid_phase_barrier_2026-12-06.md, eq. (2)):
Let S subset Z^r finite, b' >= 1 integer, A subset Z^r/b'Z^r with s = |A|
distinct phases, and T subseteq union_{a in A} (a + b' Z^r).  Let G be the
exact witness graph on S: x ~ y (x != y) iff (x+y)/2 in T.
Then  |S \ {x : x mod b' in A}| <= (s+1) * alpha(G).

Also audits the weighted version (3) with random integer weights.
"""

import itertools
import random
import sys

sys.path.insert(0, ".")
from exact_indep import max_independent_set_size  # noqa: E402


def witness_graph(S, T):
    n = len(S)
    Tset = set(T)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            s = S[i] + S[j]
            if s % 2 == 0 and s // 2 in Tset:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj, n


def alpha_weighted(adj, n, w):
    # brute force for small n
    best = 0
    for mask in range(1 << n):
        m, tot, ok = mask, 0, True
        while m:
            v = (m & -m).bit_length() - 1
            m &= m - 1
            if adj[v] & m:
                ok = False
                break
            tot += w[v]
        if ok and tot > best:
            best = tot
    return best


def check_once(rng):
    b = rng.randint(1, 6)
    s = rng.randint(1, min(b, 3))
    phases = rng.sample(range(b), s)
    S = rng.sample(range(-12, 13), rng.randint(1, 7))
    T = []
    for a in phases:
        for x in range(-14, 15):
            if x % b == a % b and rng.random() < 0.7:
                T.append(x)
    adj, n = witness_graph(S, T)
    alpha = max_independent_set_size(adj, n)
    outside = [i for i, x in enumerate(S) if x % b not in phases]
    bound = (s + 1) * alpha
    w = [rng.randint(0, 4) for _ in range(n)]
    aw = alpha_weighted(adj, n, w)
    wout = sum(w[i] for i in outside)
    return len(outside), bound, wout, (s + 1) * aw


def sharpness_example():
    """s=1 sharpness: b'=3, A={0}, S={1,2,4,5}, T={3} gives |outside| = (s+1) alpha."""
    b, phases = 3, [0]
    S = [1, 2, 4, 5]
    T = [3]
    adj, n = witness_graph(S, T)
    alpha = max_independent_set_size(adj, n)
    outside = [i for i, x in enumerate(S) if x % b not in phases]
    return len(outside), (len(phases) + 1) * alpha, alpha


def main():
    rng = random.Random(20261207)
    bad = 0
    for trial in range(3000):
        c, b, wc, wb = check_once(rng)
        if c > b or wc > wb:
            bad += 1
            print(f"VIOLATION unweighted={c}>{b} weighted={wc}>{wb}")
            if bad > 5:
                return
    print(f"phase-concentration lemma: 3000 random instances, violations={bad}")
    c, b, a = sharpness_example()
    print(f"sharpness s=1 example: |outside|={c} bound={b} alpha={a} "
          f"(bound attained: {c == b})")


if __name__ == "__main__":
    main()
