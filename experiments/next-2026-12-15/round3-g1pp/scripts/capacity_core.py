"""Track2 capacity core. Copied/adapted (not edited in place) from
experiments/overnight-2026-12-15/phase5-constructions/scripts/capacity_core.py
(Phase 5 track, same project; methods: FFT convolution counts, E(p),
greedy alpha lower bounds with independence re-verification, integer
midpoint pool). Definitions: E(p)=sum_s (p*p)(s)^2 ordered pairs,
W(F)=1/min_p E(p), D(p)=(sum p^2)/E(p).
alpha_lb returned here is a FOUND independent-set size (rigorous lower
bound on alpha), never an upper bound. Optimizer outputs are heuristic
candidates, labelled as such by callers.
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
    """Ordered pair-sum counts r(s), s=2lo..2hi."""
    _, lo, a = indicator(F)
    c = fftconvolve(a, a)
    r = np.rint(c).astype(np.int64)
    assert np.max(np.abs(c - r)) < 1e-4, "FFT rounding error too large"
    return r, lo


def sumset_size(F):
    r, _ = sum_counts(F)
    return int(np.sum(r > 0))


def Rmax_ordered(F):
    r, _ = sum_counts(F)
    return int(r.max())


def E_uniform(F):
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


def D_of_p(F, p):
    p = np.asarray(p, dtype=float)
    E = E_of_p(F, p)
    P2 = float(np.sum(p ** 2))
    return P2 / E if E > 0 else float("inf")


def D_uniform(F):
    n = len(F)
    E = E_uniform(F)
    return (1.0 / n) / E


def proj_simplex(v):
    u = np.sort(v)[::-1]
    css = np.cumsum(u) - 1.0
    ind = np.arange(1, len(v) + 1)
    cond = u - css / ind > 0
    rho = ind[cond][-1]
    theta = css[cond][-1] / rho
    return np.maximum(v - theta, 0.0)


def grad_E(F, p):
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


def optimize_minE(F, n_random=1, seed=0, mult_iters=180, pg_iters=80, return_p=False):
    """Heuristic simplex minimisation of E (Phase5 method, trimmed).
    Returns best E FOUND (upper bound on min E, lower bound on W) and
    D at the best candidate found. Not a proof of optimality."""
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

    p_unif = np.full(n, 1.0 / n)
    consider(p_unif, "uniform")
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
            accepted = False
            st = step
            for _ls in range(25):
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
    pm, Em = multiplicative(best_p, mult_iters, 1.0)
    if Em < best_E:
        best_E, best_p, best_how = Em, pm, "multiplicative polish"
    P2 = float(np.sum(best_p ** 2))
    out = {
        "E_best_found": float(best_E),
        "W_lower_from_best": float(1.0 / best_E),
        "D_cand": float(P2 / best_E),
        "P2_cand": P2,
        "how": best_how,
        "effective_support_1_over_sump2": float(1.0 / P2),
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
        "D_uniform": (1.0 / len(F)) / E_unif,
        "Rmax_ordered": Rmax_ordered(F),
        "W_upper_sumset": float(ss),
    }
    if do_optimize:
        opt = optimize_minE(F, seed=seed)
        out["optimizer"] = opt
        out["W_lower_best"] = opt["W_lower_from_best"]
        out["D_cand"] = opt["D_cand"]
    return out


def alpha_lb_fast(X, Y, seed=0, n_trials=10):
    """Greedy maximal independent sets (Phase5 method). Returns
    (size, strategy, U_values); size is a rigorous LOWER bound on
    alpha(G(X,Y)), independence re-verified by convolution."""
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


def int_midpoint_pool(X):
    X = sorted(set(X))
    r, lo = sum_counts(X)
    Xset = set(X)
    pool = set()
    for i, c in enumerate(r):
        s = 2 * lo + i
        if s % 2 != 0:
            continue
        z = s // 2
        distinct_ordered = int(c) - (1 if z in Xset else 0)
        if distinct_ordered > 0:
            pool.add(z)
    return pool
