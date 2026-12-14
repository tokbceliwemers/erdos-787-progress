"""Phase5 capacity core: exact brackets for W(F)=1/min_p E(p) and alpha lower bounds.

Definitions (as given in RETENTION-NOTES / task):
  E(p) = sum_s (p*p)(s)^2,  p a probability on F (finite subset of Z),
  W(F) = 1 / min_p E(p).
Rigorous bracket for every finite F computed here:
  1/E(p) <= W(F) <= |F+F|   for ANY exhibited p (left) and by Cauchy-Schwarz
  on the support of p*p (right).  E(p) for exhibited p (uniform on F or on a
  subset, block-uniform, optimizer-found) is computed by FFT convolution and
  rounded; |F+F| is counted exactly from the same convolution.
alpha_lb is a FOUND independent set size: rigorous LOWER bound on alpha only.
Exact alpha (small n) via OR-Tools CP-SAT where called; solver bound is rigorous.
"""
import math
import numpy as np
from scipy.signal import fftconvolve


def indicator(F):
    F = np.asarray(sorted(F), dtype=np.int64)
    lo, hi = int(F[0]), int(F[-1])
    a = np.zeros(hi - lo + 1)
    a[F - lo] = 1.0
    return F, lo, a


def sum_counts(F):
    """Ordered pair-sum counts r(s), s = 2lo..2hi. Returns (r, lo)."""
    _, lo, a = indicator(F)
    c = fftconvolve(a, a)
    r = np.rint(c).astype(np.int64)
    assert np.max(np.abs(c - r)) < 1e-4, "FFT rounding error too large"
    return r, lo


def sumset_size(F):
    r, _ = sum_counts(F)
    return int(np.sum(r > 0))


def E_uniform(F):
    """E(uniform on F) = sum_s r(s)^2 / n^4, r ordered counts."""
    F = list(F)
    n = len(F)
    r, _ = sum_counts(F)
    return float(np.sum(r.astype(np.float64) ** 2) / n ** 4)


def E_of_p(F, p):
    F, lo, _ = indicator(F)
    span = int(F[-1] - lo + 1)
    pa = np.zeros(span)
    pa[np.asarray(F) - lo] = p
    q = fftconvolve(pa, pa)
    return float(np.sum(q ** 2))


def grad_E(F, p):
    """Gradient of E at p (values on F): g_x = 4 * sum_s (p*p)(s) p(s-x)."""
    F, lo, _ = indicator(F)
    F = np.asarray(F)
    span = int(F[-1] - lo + 1)
    pa = np.zeros(span)
    pa[F - lo] = p
    q = fftconvolve(pa, pa)
    pr = pa[::-1].copy()
    conv = fftconvolve(q, pr)
    idx = (span - 1) + (F - lo)
    return 4.0 * conv[idx]


def proj_simplex(v):
    u = np.sort(v)[::-1]
    css = np.cumsum(u) - 1.0
    ind = np.arange(1, len(v) + 1)
    cond = u - css / ind > 0
    rho = ind[cond][-1]
    theta = css[cond][-1] / rho
    return np.maximum(v - theta, 0.0)


def optimize_minE(F, n_random=2, seed=0, mult_iters=250, pg_iters=120, return_p=False):
    """Numerical minimization of E over simplex. Returns best E found (upper
    bound on min E, hence lower bound on W) + diagnostics. Heuristic, not a
    proof of optimality."""
    F = np.asarray(sorted(F), dtype=np.int64)
    n = len(F)
    rng = np.random.default_rng(seed)
    best_E, best_p, best_how = np.inf, None, None

    def consider(p, how):
        nonlocal best_E, best_p, best_how
        E = E_of_p(F, p)
        if E < best_E:
            best_E, best_p, best_how = E, p.copy(), how
        return E

    # subset-uniform candidates: whole F, each maximal consecutive block, backbone=complement of union of long blocks
    p_unif = np.full(n, 1.0 / n)
    consider(p_unif, "uniform")
    # consecutive runs
    runs = []
    start = 0
    for i in range(1, n + 1):
        if i == n or F[i] != F[i - 1] + 1:
            runs.append((start, i))
            start = i
    long_runs = [(a, b) for a, b in runs if b - a >= 8]
    for (a, b) in long_runs:
        p = np.zeros(n); p[a:b] = 1.0 / (b - a)
        consider(p, f"uniform_on_block[{a}:{b}]")
    if long_runs:
        mask = np.ones(n, bool)
        for (a, b) in long_runs:
            mask[a:b] = False
        if mask.sum() >= 2:
            p = np.zeros(n); p[mask] = 1.0 / mask.sum()
            consider(p, "uniform_on_backbone(complement of long blocks)")

    def multiplicative(p0, iters, eta_scale):
        p = p0.copy()
        loc_E = E_of_p(F, p)
        loc_best_p, loc_best_E = p.copy(), loc_E
        for _ in range(iters):
            g = grad_E(F, p)
            rng_g = g.max() - g.min()
            if rng_g <= 0:
                break
            eta = eta_scale / rng_g
            w = p * np.exp(-eta * (g - g.min()))
            s = w.sum()
            if not np.isfinite(s) or s <= 0:
                break
            p = w / s
            E = E_of_p(F, p)
            if E < loc_best_E:
                loc_best_E, loc_best_p = E, p.copy()
        return loc_best_p, loc_best_E

    def projected_gradient(p0, iters):
        p = p0.copy()
        Ecur = E_of_p(F, p)
        step = 1.0
        for _ in range(iters):
            g = grad_E(F, p)
            # scale step by gradient magnitude: E ~ 1/n, g ~ 4/n
            accepted = False
            st = step
            for _ls in range(30):
                pn = proj_simplex(p - st * g)
                En = E_of_p(F, pn)
                if En <= Ecur:
                    p, Ecur, accepted = pn, En, True
                    step = st * 1.5
                    break
                st *= 0.5
            if not accepted:
                break
        return p, Ecur

    inits = [(p_unif, "uniform")]
    for k in range(n_random):
        d = rng.dirichlet(np.full(n, 0.5))
        inits.append((d, f"dirichlet{k}"))
    for p0, tag in inits:
        for eta_scale in (0.7, 2.0):
            pm, Em = multiplicative(p0, mult_iters, eta_scale)
            if Em < best_E:
                best_E, best_p, best_how = Em, pm, f"multiplicative from {tag} eta={eta_scale}"
        pg, Eg = projected_gradient(p0, pg_iters)
        if Eg < best_E:
            best_E, best_p, best_how = Eg, pg, f"projected-gradient from {tag}"
    # polish best with multiplicative
    pm, Em = multiplicative(best_p, mult_iters, 1.0)
    if Em < best_E:
        best_E, best_p, best_how = Em, pm, "multiplicative polish"
    g = grad_E(F, best_p)
    kkt_gap = float(g[best_p > 1e-12].max() - g.min()) if np.any(best_p > 1e-12) else float("nan")
    out = {
        "E_best_found": float(best_E),
        "W_lower_from_best": float(1.0 / best_E),
        "how": best_how,
        "kkt_grad_spread_on_support": kkt_gap,
        "kkt_grad_spread_rel_to_4E": float(kkt_gap / (4 * best_E)) if best_E > 0 else None,
        "effective_support_1_over_sump2": float(1.0 / np.sum(best_p ** 2)),
    }
    if return_p:
        out["p_best"] = best_p
    return out


def W_bracket(F, do_optimize=False, seed=0):
    F = sorted(F)
    ss = sumset_size(F)
    E_unif = E_uniform(F)
    out = {
        "n": len(F),
        "span": int(F[-1] - F[0] + 1),
        "sumset_size_|F+F|": ss,
        "E_uniform": E_unif,
        "W_lower_uniform(=1/E_unif)": 1.0 / E_unif,
        "W_upper_sumset": float(ss),
        "bracket_ratio_unif": ss * E_unif,
    }
    if do_optimize:
        opt = optimize_minE(F, seed=seed)
        out["optimizer"] = opt
        out["W_lower_best"] = opt["W_lower_from_best"]
        out["bracket_ratio_best"] = ss * opt["E_best_found"]
    return out


# ---------------- alpha lower bound (found independent set) ----------------

def adjacency_bitsets(X, Y):
    """X,Y sorted int arrays. Edge i-j (i!=j) iff X[i]+X[j] in 2Y.
    Returns list of neighbor bitmasks (Python ints)."""
    X = np.asarray(sorted(X), dtype=np.int64)
    Y = np.asarray(sorted(Y), dtype=np.int64)
    n = len(X)
    neigh = [0] * n
    if len(Y) == 0 or n == 0:
        return neigh
    targets = 2 * Y
    for i in range(n):
        partners = targets - X[i]
        pos = np.searchsorted(X, partners)
        pos_c = np.clip(pos, 0, n - 1)
        hit = (pos < n) & (X[pos_c] == partners)
        idxs = pos[hit]
        m = 0
        xi = X[i]
        for j in idxs:
            if X[j] != xi:
                m |= (1 << int(j))
        neigh[i] = m
    return neigh


def greedy_mis(neigh, order, allowed_mask=None):
    n = len(neigh)
    avail = (1 << n) - 1 if allowed_mask is None else allowed_mask
    sel = []
    for v in order:
        v = int(v)
        if (avail >> v) & 1:
            sel.append(v)
            avail &= ~((neigh[v] | (1 << v)))
            if avail == 0:
                break
    return sel


def alpha_lb(X, Y, seed=0, n_trials=14):
    """Heuristic search: random orders + targeted restrictions.
    Returns (size, strategy). Size is a rigorous lower bound on alpha."""
    X = np.asarray(sorted(X), dtype=np.int64)
    Y = np.asarray(sorted(Y), dtype=np.int64)
    n = len(X)
    if n == 0:
        return 0, "empty"
    neigh = adjacency_bitsets(X, Y)
    rng = np.random.default_rng(seed)
    best, best_how = [], "none"
    # explicit gap/slab candidates: X in an open interval containing no Y point
    # is independent (pair midpoints stay in the interval). Rigorous sizes.
    bounds = [None] + [int(y) for y in Y] + [None]
    gap_best, gap_how = 0, None
    edges = [int(X[0]) - 1] + [int(y) for y in Y] + [int(X[-1]) + 1]
    for a, b in zip(edges[:-1], edges[1:]):
        cnt = int(np.sum((X > a) & (X < b)))
        if cnt > gap_best:
            gap_best, gap_how = cnt, f"gap_between({a},{b})"
    if gap_best > 0:
        best = list(range(gap_best))
        best_how = gap_how + f" [size-only candidate; indices placeholder]"
    orders = []
    for t in range(n_trials):
        orders.append(rng.permutation(n))
    for oi, order in enumerate(orders):
        sel = greedy_mis(neigh, order)
        if len(sel) > len(best):
            best, best_how = sel, f"random_greedy_{oi}"
    # targeted: windows in sorted order
    for frac in (0.05, 0.1, 0.25, 0.5):
        w = max(2, int(n * frac))
        for start_frac in (0.0, 0.25, 0.5, 0.75):
            s0 = int(start_frac * (n - w)) if n > w else 0
            idxs = list(range(s0, min(n, s0 + w)))
            mask = 0
            for i in idxs:
                mask |= (1 << i)
            for t in range(3):
                sel = greedy_mis(neigh, rng.permutation(idxs), mask)
                if len(sel) > len(best):
                    best, best_how = sel, f"window_frac{frac}_start{start_frac}"
    # targeted: residue classes
    for s in (2, 3, 4, 6, 8, 12, 16, 24, 32, 48):
        for r in range(s):
            idxs = [i for i in range(n) if int(X[i] % s) == r]
            if len(idxs) <= len(best):
                continue
            mask = 0
            for i in idxs:
                mask |= (1 << i)
            sel = greedy_mis(neigh, rng.permutation(idxs), mask)
            if len(sel) > len(best):
                best, best_how = sel, f"residue_mod{s}_r{r}"
    return len(best), best_how


def verify_independent(X, Y, U_idx):
    X = sorted(X)
    Yset = set(Y)
    U = [X[i] for i in U_idx]
    for a in range(len(U)):
        for b in range(a + 1, len(U)):
            s = U[a] + U[b]
            if s % 2 == 0 and (s // 2) in Yset:
                return False
    return True


def alpha_lb_fast(X, Y, seed=0, n_trials=10):
    """Greedy maximal independent sets with on-demand neighborhoods + boolean
    forbidden array. Returns (size, strategy, U_values). Rigorous lower bound
    on alpha (independence re-verified by convolution in caller if needed)."""
    X = np.asarray(sorted(X), dtype=np.int64)
    Y = np.asarray(sorted(Y), dtype=np.int64)
    n = len(X)
    if n == 0:
        return 0, "empty", []
    rng = np.random.default_rng(seed)
    targets = 2 * Y

    def neighbors_idx(i):
        partners = targets - X[i]
        pos = np.searchsorted(X, partners)
        pos_c = np.clip(pos, 0, n - 1)
        hit = (pos < n) & (X[pos_c] == partners) & (pos != i)
        return pos[hit]

    def run_greedy(order, allowed=None):
        forbidden = np.ones(n, bool) if allowed is None else ~allowed.copy()
        sel = []
        for v in order:
            v = int(v)
            if not forbidden[v]:
                sel.append(v)
                forbidden[v] = True
                if len(targets):
                    forbidden[neighbors_idx(v)] = True
        return sel

    best, best_how = [], "none"
    # gap/slab exact candidates
    edges = [int(X[0]) - 1] + [int(y) for y in Y] + [int(X[-1]) + 1]
    for a, b in zip(edges[:-1], edges[1:]):
        idxs = np.where((X > a) & (X < b))[0]
        if len(idxs) > len(best):
            best, best_how = list(idxs), f"gap_between({a},{b})_exact_by_gap_lemma"
    for t in range(n_trials):
        sel = run_greedy(rng.permutation(n))
        if len(sel) > len(best):
            best, best_how = sel, f"random_greedy_{t}"
    for frac in (0.05, 0.1, 0.25, 0.5):
        w = max(2, int(n * frac))
        for start_frac in (0.0, 0.25, 0.5, 0.75):
            s0 = int(start_frac * (n - w)) if n > w else 0
            idxs = list(range(s0, min(n, s0 + w)))
            allowed = np.zeros(n, bool); allowed[idxs] = True
            for t in range(2):
                sel = run_greedy(rng.permutation(idxs), allowed)
                if len(sel) > len(best):
                    best, best_how = sel, f"window_frac{frac}_start{start_frac}"
    for s in (2, 3, 4, 6, 8, 12, 16, 24, 32, 48):
        for r in range(s):
            idxs = [i for i in range(n) if int(X[i] % s) == r]
            if len(idxs) <= len(best):
                continue
            allowed = np.zeros(n, bool); allowed[idxs] = True
            sel = run_greedy(rng.permutation(idxs), allowed)
            if len(sel) > len(best):
                best, best_how = sel, f"residue_mod{s}_r{r}"
    # verify independence via convolution with diagonal removed:
    # distinct ordered count for sum s is r(s) - [s even and s/2 in U].
    if best and len(Y):
        U = sorted(int(X[i]) for i in best)
        Uset = set(U)
        r, lo = sum_counts(U)
        Yset2 = set((2 * Y).tolist())
        verified = True
        for i in np.where(r > 0)[0]:
            ssum = 2 * lo + int(i)
            distinct = int(r[i]) - (1 if (ssum % 2 == 0 and (ssum // 2) in Uset) else 0)
            if distinct > 0 and ssum in Yset2:
                verified = False
                break
        assert verified, "greedy independent set failed verification (bug)"
    return len(best), best_how, [int(X[i]) for i in best]


def exact_alpha_cpsat(X, Y, time_limit_s=25.0):
    """Exact alpha via CP-SAT (rigorous optimum or rigorous bound). Small n only."""
    from ortools.sat.python import cp_model
    X = np.asarray(sorted(X), dtype=np.int64)
    n = len(X)
    neigh = adjacency_bitsets(X, Y)
    model = cp_model.CpModel()
    v = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        m = neigh[i] >> (i + 1)
        j = i + 1
        while m:
            if m & 1:
                model.Add(v[i] + v[j] <= 1)
            m >>= 1
            j += 1
    model.Maximize(sum(v))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    st = solver.StatusName(status)
    out = {"status": st, "n": int(n)}
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["feasible_value"] = int(round(solver.ObjectiveValue()))
        out["bound"] = float(solver.BestObjectiveBound())
        if st == "OPTIMAL":
            out["exact_alpha"] = out["feasible_value"]
    return out


def int_midpoint_pool(X):
    """Set of integer midpoints of distinct pairs of X (exact, via FFT counts)."""
    X = sorted(set(X))
    r, lo = sum_counts(X)
    Xset = set(X)
    pool = set()
    # sum s (index i -> s = 2lo+i); midpoint z=s/2 integer if s even.
    for i, c in enumerate(r):
        s = 2 * lo + i
        if s % 2 != 0:
            continue
        z = s // 2
        distinct_ordered = int(c) - (1 if z in Xset else 0)
        if distinct_ordered > 0:
            pool.add(z)
    return pool
