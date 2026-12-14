"""Independent finite audit of the filled-phase corollary.

Claim (luna_adaptive_grid_phase_barrier_2026-12-06.md, eq. (8), rank 1):
T subseteq Ttilde = union_{a in A} ((a + b'Z) cap P_a), |A| = s distinct
phases, P_a intervals (h = 2 halfspaces), E = |Ttilde \ T|.
G = exact witness graph on S for T, alpha = alpha(G).
Then |S \ Ttilde| <= h(s+1) alpha and |S| <= |T| + E + h(s+1) alpha.
"""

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


def main():
    rng = random.Random(787787)
    violations = 0
    for trial in range(3000):
        b = rng.randint(2, 7)
        s = rng.randint(1, min(b, 3))
        phases = rng.sample(range(b), s)
        S = rng.sample(range(-15, 16), rng.randint(1, 8))
        # intervals P_a (integer ranges), possibly narrow
        P = {}
        for a in phases:
            lo = rng.randint(-10, 4)
            hi = lo + rng.randint(0, 14)
            P[a] = (lo, hi)
        Ttilde = [x for x in range(-20, 21) if any(x % b == a % b and P[a][0] <= x <= P[a][1]
                                                    for a in phases)]
        T = [x for x in Ttilde if rng.random() < 0.75]
        E = len(Ttilde) - len(set(T))
        adj, n = witness_graph(S, T)
        alpha = max_independent_set_size(adj, n)
        h = 2
        outside = [i for i, x in enumerate(S) if x not in set(Ttilde)]
        bound1 = h * (s + 1) * alpha
        bound2 = len(set(T)) + E + h * (s + 1) * alpha
        if len(outside) > bound1 or len(S) > bound2:
            violations += 1
            print(f"VIOLATION s={s} b={b} outside={len(outside)}>{bound1} "
                  f"total={len(S)}>{bound2} alpha={alpha}")
            if violations > 4:
                break
    print(f"filled-phase corollary: 3000 random instances, violations={violations}")


if __name__ == "__main__":
    main()
