"""How large can the chromatic number of the quotient graph be?

The phase-concentration proof colours the outside quotient classes; each class
has at most s neighbours (s = number of phases) and edges respect parity.
On one parity part the quotient is the sum graph on Z/b':
    u ~ v  iff  u != v  and  u + v in A   (mod b').
This computes its chromatic number exactly for all b' <= 14 and all A,
and reports max chi - s.
"""

import itertools
import sys


def chi(n, edges):
    # exact chromatic number by decreasing-k check (n small)
    adj = [[False] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = True
    for k in range(1, n + 1):
        color = [-1] * n

        def bt(i):
            if i == n:
                return True
            used = {color[j] for j in range(i) if adj[i][j]}
            for c in range(k):
                if c not in used:
                    color[i] = c
                    if bt(i + 1):
                        return True
                    color[i] = -1
            return False

        if bt(0):
            return k
    return n


def main():
    worst = []
    for b in range(1, 15):
        best = (0, None)
        pers = {}
        for s in range(0, min(b, 5) + 1):
            for A in itertools.combinations(range(b), s):
                Aset = set(A)
                edges = {(u, v) for u in range(b) for v in range(u + 1, b) if u + v in Aset and u != v}
                n = b
                c = chi(n, edges)
                if c - s > best[0]:
                    best = (c - s, (A, c, s))
                pers[s] = max(pers.get(s, 0), c)
        worst.append((b, best))
        print(f"b'={b:2d}: max(chi - s) = {best[0]}  at A={best[1][0]} chi={best[1][1]} s={best[1][2]}   per-s max chi: {pers}")
    print("max over all:", max(w[1][0] for w in worst))


if __name__ == "__main__":
    main()
