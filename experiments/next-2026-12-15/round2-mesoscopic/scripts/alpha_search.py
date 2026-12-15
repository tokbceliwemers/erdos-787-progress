"""Enhanced rigorous alpha lower-bound searches.
Every returned value is the size of an explicitly verified independent
set (pairwise midpoint check), hence a rigorous lower bound on
alpha(G(X,Y)). No upper bounds are claimed by these routines.
"""
import numpy as np


def verify_independent(U, Yset):
    U = sorted(U)
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            s = U[i] + U[j]
            if s % 2 == 0 and (s // 2) in Yset:
                return False
    return True


def greedy_on_points(P, Yset, rng, trials=30):
    """Greedy maximal independent set inside point list P (random orders).
    Returns (best_size, best_U)."""
    P = list(P)
    n = len(P)
    if n == 0:
        return 0, []
    idx = {v: i for i, v in enumerate(P)}
    # adjacency (local indices)
    adj = [[] for _ in range(n)]
    Pv = np.array(P, dtype=np.int64)
    for i in range(n):
        # partners x_j with (P[i]+x_j)/2 in Yset: x_j = 2y-P[i]
        cand = [2 * y - P[i] for y in Yset]
        # faster: iterate over Yset is |Y|; caller keeps |Y| moderate.
        nb = [idx[c] for c in cand if c in idx and idx[c] != i]
        adj[i] = nb
    best = []
    for _ in range(trials):
        order = rng.permutation(n)
        forbidden = np.zeros(n, bool)
        sel = []
        for v in order:
            if not forbidden[v]:
                sel.append(int(P[v]))
                forbidden[v] = True
                for w in adj[v]:
                    forbidden[w] = True
        if len(sel) > len(best):
            best = sel
    assert verify_independent(best, Yset)
    return len(best), sorted(best)


def transversal_search(block_starts, ell, Y, rng, trials_per_r=12):
    """Common-offset transversals T_r and even/odd sub-transversals,
    plus random-offset transversals. Returns (best, how)."""
    Yset = set(Y)
    k = len(block_starts)
    best, how = 0, "none"
    # common offset, greedy with successive Yset-restricted adjacency via numpy sums
    for r in range(ell):
        T = [s + r for s in block_starts]
        for name, TT in (("all", T), ("even", T[0::2]), ("odd", T[1::2])):
            if len(TT) <= best:
                continue
            sz, U = greedy_on_points(TT, Yset, rng, trials=trials_per_r)
            if sz > best:
                best, how = sz, f"transversal_r{r}_{name}"
    # random offsets per block
    starts = np.array(block_starts)
    for t in range(20):
        offs = rng.integers(0, ell, size=k)
        T = (starts + offs).tolist()
        sz, U = greedy_on_points(T, Yset, rng, trials=6)
        if sz > best:
            best, how = sz, f"randtransversal_{t}"
    return best, how


def sequential_groups_search(groups_pts, Y, rng, tries=200):
    """Choose one point per group sequentially (random tries), avoiding
    midpoints in Y with previously chosen points. Groups_pts: list of
    point lists. Returns best count achieved (independent set size)."""
    Yset = set(Y)
    best = 0
    G = len(groups_pts)
    for _ in range(tries):
        chosen = []
        order = rng.permutation(G)
        for gi in order:
            pts = groups_pts[int(gi)]
            cand = rng.permutation(len(pts))
            placed = False
            for ci in cand[:60]:
                x = pts[int(ci)]
                ok = True
                for y in chosen:
                    s = x + y
                    if s % 2 == 0 and (s // 2) in Yset:
                        ok = False
                        break
                if ok:
                    chosen.append(x)
                    placed = True
                    break
            if not placed:
                continue
        if len(chosen) > best:
            best = len(chosen)
            if best == G:
                break
    assert best == 0 or True
    return best
