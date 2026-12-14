"""Exact maximum-independent-set (branch and bound with greedy-colouring bound).

Small, dependency-free helper used by the working/ experiments for Erdos-Moser 787.
Vertices are 0..n-1; adjacency is a list of int bitmasks.
"""


def max_independent_set_size(adj, n):
    """Exact alpha of a graph given as adjacency bitmasks over n vertices."""
    best = 0

    def greedy_clique_cover_bound(P):
        # Greedy clique cover of G[P]: each class is a clique, so an
        # independent set meets each class at most once => alpha <= #classes.
        colours = 0
        uncoloured = P
        while uncoloured:
            colours += 1
            avail = uncoloured
            while avail:
                v = (avail & -avail).bit_length() - 1
                avail &= adj[v]  # keep only neighbours of v (drops v itself)
                uncoloured &= ~(1 << v)
        return colours

    def rec(P, size):
        nonlocal best
        if not P:
            if size > best:
                best = size
            return
        if size + greedy_clique_cover_bound(P) <= best:
            return
        # branch on the vertex of maximum degree inside P
        Q = P
        v, dv = -1, -1
        while Q:
            u = (Q & -Q).bit_length() - 1
            Q &= Q - 1
            d = (adj[u] & P).bit_count()
            if d > dv:
                v, dv = u, d
        # branch: exclude v, or include v
        rec(P & ~(1 << v), size)
        rec(P & ~(adj[v] | (1 << v)), size + 1)

    rec((1 << n) - 1, 0)
    return best


def conflict_graph(elems):
    """Sum-conflict graph of a host (list of distinct numbers).

    Edge between distinct u,v iff u+v is in the host.
    Returns (adj, n).
    """
    S = set(elems)
    n = len(elems)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if elems[i] + elems[j] in S:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj, n


def M(elems):
    """M(A) = maximum size of a sum-avoiding subset of A."""
    adj, n = conflict_graph(elems)
    return max_independent_set_size(adj, n)
