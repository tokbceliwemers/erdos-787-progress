"""Fast alpha screening/exact utilities for Round2 (n up to 64).
- build_masks(A): conflict-graph adjacency bitmasks (edge iff distinct x,y in A, x+y in A).
- greedy_lb(masks, A, rng, trials): randomized greedy maximal independent sets
  (bitmask, several deterministic orders + random orders). Valid LOWER bound on alpha.
- coloring_ub(masks): greedy coloring of complement graph => partition into cliques
  of conflict graph => valid UPPER bound on alpha. (Color classes of complement are
  independent in complement = cliques in conflict graph.)
- exact_alpha_capped(masks, A, node_cap): branch-and-bound (include/exclude branching
  on a max-degree candidate vertex, popcount bound, greedy incumbent). Returns
  (alpha, witness_values) exact, or (None, (lb, lb_witness)) if node cap exceeded.
  This is an independent implementation from Track7 core.exact_alpha_bb
  (different branching/bound), cross-checked vs CP-SAT in tests/verify2.
"""
import random

def build_masks(A):
    A = list(A); S = set(A); n = len(A); adj = [0] * n
    for i in range(n):
        ai = A[i]; m = 0
        # unrolled loop over j
        for j in range(n):
            if i != j and (ai + A[j]) in S:
                m |= 1 << j
        adj[i] = m
    return adj

def edge_count_masks(adj):
    return sum(m.bit_count() for m in adj) // 2

def greedy_one(adj, order):
    chosen = 0; forbidden = 0; chosen_mask = 0
    for v in order:
        if not (forbidden >> v) & 1:
            chosen_mask |= 1 << v; chosen += 1
            forbidden |= (1 << v) | adj[v]
    return chosen, chosen_mask

def greedy_lb(adj, A, rng, random_trials=12):
    n = len(A)
    deg = [m.bit_count() for m in adj]
    orders = []
    orders.append(sorted(range(n), key=lambda v: deg[v]))          # low degree first
    orders.append(sorted(range(n), key=lambda v: -deg[v]))
    orders.append(list(range(n)))                                   # value order
    orders.append(list(reversed(range(n))))
    best = -1; best_mask = 0
    for order in orders:
        c, mask = greedy_one(adj, order)
        if c > best: best, best_mask = c, mask
    for _ in range(random_trials):
        order = list(range(n)); rng.shuffle(order)
        # bias: sort by degree + noise
        order.sort(key=lambda v: deg[v] + rng.random() * 4)
        c, mask = greedy_one(adj, order)
        if c > best: best, best_mask = c, mask
    wit = tuple(A[i] for i in range(n) if (best_mask >> i) & 1)
    return best, wit

def coloring_ub(adj):
    """Greedy coloring of complement graph. Returns (ub, num_colors).
    Color classes in complement = independent sets in complement = cliques in G.
    alpha(G) <= number of cliques needed to partition = #colors here."""
    n = len(adj)
    full = (1 << n) - 1
    cadj = [full ^ adj[i] ^ (1 << i) for i in range(n)]
    uncolored = list(range(n))
    colors = 0
    # order by complement degree descending for better coloring
    uncolored.sort(key=lambda v: -cadj[v].bit_count())
    while uncolored:
        colors += 1
        avail = list(uncolored); this = []
        for v in list(uncolored):
            if all(not ((cadj[v] >> u) & 1) for u in this):
                this.append(v)
        for v in this:
            uncolored.remove(v)
    return colors

def exact_alpha_capped(adj, A, node_cap=60000, incumbent=None):
    """Exact MIS via include/exclude B&B on conflict graph.
    incumbent: (size, witness_values) optional lower bound.
    Returns (alpha, witness_tuple) or (None, (lb, lb_witness))."""
    n = len(A)
    # initial incumbent from greedy defaults done by caller; compute simple greedy here if none
    import random as _r
    if incumbent is None:
        lb, wit = greedy_lb(adj, A, _r.Random(12345), random_trials=8)
    else:
        lb, wit = incumbent
    best = [lb]; best_wit = [tuple(wit)]
    nodes = [0]
    full = (1 << n) - 1
    # order candidates initially all
    def rec(cand_mask, chosen_list):
        nodes[0] += 1
        if nodes[0] > node_cap:
            raise TimeoutError
        # bound
        if len(chosen_list) + cand_mask.bit_count() <= best[0]:
            return
        if cand_mask == 0:
            if len(chosen_list) > best[0]:
                best[0] = len(chosen_list); best_wit[0] = tuple(A[i] for i in chosen_list)
            return
        # pick vertex in cand with max degree within cand
        v_best = -1; d_best = -1; mm = cand_mask
        while mm:
            lsb = mm & -mm; v = lsb.bit_length() - 1; mm ^= lsb
            d = (adj[v] & cand_mask).bit_count()
            if d > d_best: d_best = d; v_best = v
        v = v_best
        # branch include v
        rec(cand_mask & ~(1 << v) & ~adj[v], chosen_list + [v])
        # branch exclude v
        rec(cand_mask & ~(1 << v), chosen_list)
    try:
        rec(full, [])
    except RecursionError:
        return None, (best[0], best_wit[0])
    except TimeoutError:
        return None, (best[0], best_wit[0])
    return best[0], best_wit[0]
