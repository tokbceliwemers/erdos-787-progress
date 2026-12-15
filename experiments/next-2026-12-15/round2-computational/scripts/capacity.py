"""Weighted additive-energy capacity W(F): numerics + exact rational certificates.

Definitions (exactly as in CAPACITY.md):
  (p*p)(s) = sum_{a+b=s} p(a) p(b)          (ordered pairs)
  E(p)     = sum_s (p*p)(s)^2
  W(F)     = 1 / min_{p prob. on F} E(p)

The float optimizer (SLSQP, multi-start) only *suggests* a minimizer.
Rigorous one-sided bounds reported alongside it:
  * lower bound on W: round the float candidate to rational counts k_i/M
    (sum k_i = M).  Then E(k/M) is computed in exact integer arithmetic,
    and W >= 1/E(k/M) because this is a feasible point.
  * upper bound on W: for the same rational p, psi_p(x) =
    (p*p*ptilde)(x)/E(p) is computed exactly (integer arithmetic).
    If c = min_{x in F} psi_p(x) > 0 then (CAPACITY.md, W3 dual
    sufficiency) every feasible q has E(q) >= c^4 E(p), hence
    W <= 1/(c^4 E(p)).  Also the unconditional W <= |F+F| is reported.
All float numbers are labelled heuristic in the outputs; the two
rational bounds are exact given the (proved-on-paper) inequalities.
"""
from __future__ import annotations

import numpy as np
from fractions import Fraction


# ---------------------------------------------------------------- problem
class Problem:
    def __init__(self, vals):
        vals = sorted(int(v) for v in vals)
        assert len(vals) >= 1 and len(set(vals)) == len(vals)
        self.vals = vals
        self.n = len(vals)
        self.index = {v: i for i, v in enumerate(vals)}
        # ordered pair sums
        sum_index = {}
        sums = []
        A = np.empty(self.n * self.n, dtype=np.int64)
        B = np.empty(self.n * self.n, dtype=np.int64)
        S = np.empty(self.n * self.n, dtype=np.int64)
        k = 0
        for i, a in enumerate(vals):
            for j, b in enumerate(vals):
                s = a + b
                si = sum_index.get(s)
                if si is None:
                    si = len(sums)
                    sum_index[s] = si
                    sums.append(s)
                A[k] = i; B[k] = j; S[k] = si; k += 1
        self.sums = sums
        self.nsums = len(sums)
        self.A = A; self.B = B; self.Sidx = S
        # matrix Dmat[s, t] = index of (s - vals[t]) in F, or -1
        D = np.full((self.nsums, self.n), -1, dtype=np.int64)
        for si, s in enumerate(sums):
            for ti, tv in enumerate(vals):
                ci = self.index.get(s - tv)
                if ci is not None:
                    D[si, ti] = ci
        self.Dmat = D
        self.Dclip = np.clip(D, 0, self.n - 1)
        self.Dmask = (D >= 0).astype(float)

    def conv(self, p):
        """q = p*p over the distinct pair sums."""
        w = p[self.A] * p[self.B]
        return np.bincount(self.Sidx, weights=w, minlength=self.nsums)

    def energy(self, p):
        q = self.conv(p)
        return float(q @ q)

    def triple_F(self, p):
        """triple_p(t) = (p*p*ptilde)(t) for t in F only.

        triple(t) = sum_s q(s) p(s-t)   (see CAPACITY.md W3)."""
        q = self.conv(p)
        gathered = p[self.Dclip] * self.Dmask          # [s, t]
        return q @ gathered

    def energy_grad(self, p):
        q = self.conv(p)
        E = float(q @ q)
        gathered = p[self.Dclip] * self.Dmask
        triple = q @ gathered
        return E, 4.0 * triple

    def psi_F(self, p):
        E = self.energy(p)
        return self.triple_F(p) / E


def clean(p):
    p = np.clip(np.asarray(p, dtype=float), 0.0, None)
    s = p.sum()
    if s <= 0:
        return np.full_like(p, 1.0 / len(p))
    return p / s


# ---------------------------------------------------------------- optimizer
def optimize(vals, seed=0, n_starts=None, maxiter=None, verbose=False):
    """Multi-start SLSQP on the simplex. Returns (best_p, best_E, info_list)."""
    from scipy.optimize import minimize

    prob = Problem(vals)
    n = prob.n
    if n == 1:
        p = np.array([1.0])
        return prob, p, 1.0, [{"start": "singleton", "E": 1.0, "success": True}]
    if n_starts is None:
        n_starts = 4 if n <= 70 else 2
    if maxiter is None:
        maxiter = 800 if n <= 70 else 400
    rng = np.random.default_rng(seed)

    starts = []
    starts.append(("uniform", np.full(n, 1.0 / n)))
    for r in range(max(0, n_starts - 1)):
        if r % 2 == 0:
            starts.append((f"dirichlet{r}", rng.dirichlet(np.ones(n))))
        else:
            # uniform on a random contiguous (in sorted order) sub-block,
            # thickened a little so SLSQP can move mass back in.
            lo = int(rng.integers(0, n))
            hi = int(rng.integers(lo + 1, n + 1))
            p0 = np.full(n, 0.02 / n)
            p0[lo:hi] += 0.98 / (hi - lo)
            starts.append((f"block{r}[{lo}:{hi}]", clean(p0)))

    cons = [{"type": "eq",
             "fun": lambda p: np.sum(p) - 1.0,
             "jac": lambda p: np.ones_like(p)}]
    bounds = [(0.0, None)] * n
    best_p, best_E, infos = None, np.inf, []
    for name, p0 in starts:
        def fg(p):
            E, g = prob.energy_grad(p)
            return E, g
        try:
            res = minimize(fg, clean(p0), jac=True, method="SLSQP",
                           bounds=bounds, constraints=cons,
                           options={"maxiter": maxiter, "ftol": 1e-12})
            p_c = clean(res.x)
            E_c = prob.energy(p_c)
            infos.append({"start": name, "E": E_c,
                          "success": bool(res.success),
                          "nit": int(getattr(res, "nit", -1))})
            if E_c < best_E:
                best_E, best_p = E_c, p_c
        except Exception as exc:  # keep going with other starts
            infos.append({"start": name, "E": None, "success": False,
                          "error": str(exc)})
            if verbose:
                print("start failed", name, exc)
    return prob, best_p, best_E, infos


# ---------------------------------------------------------------- exact rational bounds
def round_counts(p, M=10000):
    """Largest-remainder rounding of p to counts k_i >= 0 with sum k_i = M."""
    p = np.asarray(p, dtype=float)
    raw = p * M
    k = np.floor(raw).astype(np.int64)
    rem = int(M - k.sum())
    order = np.argsort(-(raw - np.floor(raw)))
    for i in order[:rem]:
        k[i] += 1
    assert k.sum() == M and (k >= 0).all()
    return k


def exact_bounds(vals, p, M=10000):
    """Exact rational lower/upper bounds on W from a float candidate p.

    Returns dict with:
      W_lower_rational : float(M^4 / E_num)          (rigorous, feasible point)
      c_min            : float of min_F psi_{k/M}    (exact Fraction min)
      W_upper_dual     : W_lower_rational / c^4 if c>0 else None
                         (rigorous given W3 dual sufficiency)
      E_num_str, M, support
    """
    vals = list(vals)
    n = len(vals)
    kcounts = round_counts(p, M)
    # exact pair-sum counts of k (integers)
    pair_counts = {}
    nz = [(i, int(kcounts[i])) for i in range(n) if kcounts[i] > 0]
    for i, ka in nz:
        va = vals[i]
        for j, kb in nz:
            s = va + vals[j]
            pair_counts[s] = pair_counts.get(s, 0) + ka * kb
    E_num = sum(c * c for c in pair_counts.values())          # E(k/M) = E_num / M^4
    # exact triple numerators over F: triple_num(t) = sum_s pair_counts[s]*k[s-t]
    triple_num = {v: 0 for v in vals}
    kbyval = {vals[i]: int(kcounts[i]) for i in range(n)}
    for s, cs in pair_counts.items():
        for vc, kc in kbyval.items():
            if kc == 0:
                continue
            t = s - vc
            if t in triple_num:
                triple_num[t] += cs * kc
    # psi(t) = triple_num(t) * M / E_num   (exact Fraction)
    psi_fracs = [Fraction(triple_num[v] * M, E_num) for v in vals]
    c_frac = min(psi_fracs)
    c_float = c_frac.numerator / c_frac.denominator if c_frac.denominator else 0.0
    # float(c_frac) can overflow for huge ints in some versions; use true division
    try:
        c_float = float(c_frac)
    except OverflowError:
        c_float = c_frac.numerator / c_frac.denominator
    W_lower = (M ** 4) / E_num
    W_upper_dual = (W_lower / c_float ** 4) if c_float > 0 else None
    return {
        "M": int(M),
        "support_rational": int(sum(1 for kk in nz)),
        "E_num_str": str(E_num),
        "E_rational_float": E_num / float(M) ** 4,
        "W_lower_rational": W_lower,
        "c_min_exact_str": f"{c_frac.numerator}/{c_frac.denominator}",
        "c_min_float": c_float,
        "W_upper_dual": W_upper_dual,
    }
