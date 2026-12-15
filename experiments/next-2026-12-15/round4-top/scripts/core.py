"""Core definitions for Round4 TOP toys (self-contained, l=1 centre graph).

Tiles are boxes T = prod_i [0,m_i) in Z^d (centre coordinates).
Pair sum sigma = a+b digitwise, sigma_i in [0,2*m_i-2].
Top(T): per coordinate with m_i>1, sigma_i in [m_i//2, 3*m_i//2-2] for even
m_i (the sums attainable by a pair in opposite halves; count m_i-1);
for m_i=1, sigma_i=0.  This is the clean version of G1PP sec.5.1/3.2
(their inclusive bounds differ by +-1).  For odd m_i we use
[ceil(m_i/2), floor(3*m_i/2)-1] intersected with range.
Graph on T: a!=b adjacent iff sigma(a,b) in Y_sigma set.
"""
import itertools
import numpy as np


def box_points(ms):
    return list(itertools.product(*[range(m) for m in ms]))


def sigma_of(a, b):
    return tuple(x + y for x, y in zip(a, b))


def top_interval(m):
    if m == 1:
        return (0, 0)
    lo = (m + 1) // 2 if m % 2 else m // 2          # ceil(m/2)
    if m % 2:
        hi = (3 * m) // 2 - 1
    else:
        hi = 3 * m // 2 - 2
    return (lo, hi)


def is_top(sigma, ms):
    return all(top_interval(m)[0] <= s <= top_interval(m)[1]
               for s, m in zip(sigma, ms))


def all_sigmas(ms):
    return list(itertools.product(*[range(2 * m - 1) for m in ms]))


def top_sigmas(ms):
    out = []
    for sig in all_sigmas(ms):
        if is_top(sig, ms):
            out.append(sig)
    return out


def mid_pairs_U(U):
    """Distinct pair sums (a<b in list order) of points in U."""
    s = set()
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            s.add(sigma_of(U[i], U[j]))
    return s


def verify_independent(U, Ysig, ms=None):
    """U list of points; Ysig set of sigma tuples. Pairwise check."""
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            if sigma_of(U[i], U[j]) in Ysig:
                return False
    return True


def adjacency(ms, Ysig):
    pts = box_points(ms)
    idx = {p: i for i, p in enumerate(pts)}
    edges = []
    Y = set(Ysig)
    for i, a in enumerate(pts):
        for j in range(i + 1, len(pts)):
            if sigma_of(a, pts[j]) in Y:
                edges.append((i, j))
    return pts, edges


def greedy_independent(ms, Ysig, rng, trials=200, subset=None):
    """Greedy independent set (random orders, vertices restricted to subset
    if given). Returns (size, U points). Lower bound on alpha."""
    pts = subset if subset is not None else box_points(ms)
    Y = set(Ysig)
    best = []
    for _ in range(trials):
        order = list(pts)
        rng.shuffle(order)
        U = []
        for p in order:
            if all(sigma_of(p, q) not in Y for q in U):
                U.append(p)
        if len(U) > len(best):
            best = U
    return len(best), best


def central_subbox(ms):
    """Middle-half sub-box: per coord m>1 -> [m//4, m//4+m//2) (even m)."""
    ranges = []
    for m in ms:
        if m == 1:
            ranges.append(range(1))
        elif m % 2 == 0:
            lo = m // 4
            ranges.append(range(lo, lo + m // 2))
        else:
            lo = m // 4
            ranges.append(range(lo, lo + (m + 1) // 2))
    return list(itertools.product(*ranges))


def pair_sums_in_top(U, ms):
    return all(is_top(s, ms) for s in mid_pairs_U(U))
