"""Round5 R5-A toy mixed-cover utilities.

Toy parameters only: A_cap is a free parameter, NOT literal A=C*log(2N)^3.
All cover ratios rho are exact Fractions for the stated toy cover;
the search for a minimum over covers is heuristic (greedy), labelled as such.
Indices are 0-based internally; x = idx+1 in [1,N].
"""
import math
from fractions import Fraction
import numpy as np


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:n + 1:step] = b"\x00" * ((n - start) // step + 1)
    return [i for i, v in enumerate(sieve) if v]


def build_family(N, orig_primes, L, b, mode="random", seed=20261215):
    """F = (union of APs x==1 mod p_i) union b interval blocks length L.
    Slots of length Delta=N//b; block offset in middle half of slot.
    mode='random': uniform offset in [Delta//4, 3Delta//4-L] per slot.
    mode='periodic': offset = Delta//4 in every slot.
    Returns Fbool (len N), blocks list of (lo,hi) inclusive 0-based.
    """
    rng = np.random.default_rng(seed)
    F = np.zeros(N, dtype=bool)
    x = np.arange(1, N + 1)
    for p in orig_primes:
        F |= (x % p == 1)
    Delta = N // b
    blocks = []
    for t in range(b):
        lo_off = Delta // 4
        hi_off = (3 * Delta) // 4 - L
        if hi_off < lo_off:
            raise ValueError("slot too small for block/middle range")
        if mode == "random":
            off = int(rng.integers(lo_off, hi_off + 1))
        elif mode == "periodic":
            off = lo_off
        else:
            raise ValueError(mode)
        lo = t * Delta + off
        hi = lo + L - 1
        blocks.append((lo, hi))
        F[lo:hi + 1] = True
    return F, blocks, Delta


def cover_union(N, aps, intervals):
    """aps: list of (m, a) with x% m == a, x in [1,N]. intervals inclusive 0-based."""
    U = np.zeros(N, dtype=bool)
    x = np.arange(1, N + 1)
    for (m, a) in aps:
        U |= (x % m == a)
    for (lo, hi) in intervals:
        U[lo:hi + 1] = True
    return U


def cover_stats(N, F, aps, intervals, A_cap):
    """Exact Fraction rho for a stated cover. Returns dict; rho=None if not a cover
    or denominator <=0 (then star fails automatically, except coverage flag)."""
    n = int(F.sum())
    U = cover_union(N, aps, intervals)
    covered = bool(np.all(U[F]))
    Usize = int(U.sum())
    K = len(aps)
    r = len(intervals)
    # pairwise coprime check
    mods = [m for m, a in aps]
    coprime = all(math.gcd(mods[i], mods[j]) == 1
                  for i in range(K) for j in range(i + 1, K))
    Jtot = sum(hi - lo + 1 for lo, hi in intervals)
    # intervals disjoint check (sorted)
    iv = sorted(intervals)
    disjoint = all(iv[i][1] < iv[i + 1][0] for i in range(len(iv) - 1)) if r > 1 else True
    S1 = sum(Fraction(1, m) for m, a in aps)
    S2 = sum(Fraction(1, m * m) for m, a in aps)
    # Sigma B_i^mix = A * [K^2 + N/2*(S1^2-S2) + Jtot*S1 + K*r]
    bracket = Fraction(K * K) + Fraction(N, 2) * (S1 * S1 - S2) + Jtot * S1 + K * r
    SigmaB = A_cap * bracket
    denom = 2 * n - Usize
    if covered and denom > 0:
        rho = Fraction(A_cap) * (SigmaB + 1) * (r + 1) / denom
    else:
        rho = None
    return {
        "covered": covered,
        "coprime": coprime,
        "intervals_disjoint": disjoint,
        "n": n,
        "Usize": Usize,
        "K": K, "r": r, "Jtot": Jtot,
        "S1": float(S1),
        "bracket_sigmaB_over_A": str(bracket),
        "bracket_float": float(bracket),
        "SigmaB_float": float(SigmaB),
        "denom_2n_minus_U": denom,
        "rho": (float(rho) if rho is not None else None),
        "rho_fraction": (str(rho) if rho is not None else None),
        "star_holds": (rho is not None and rho < 1),
        "A_cap": A_cap,
    }


def metrics(F):
    idx = np.flatnonzero(F)
    gaps = np.diff(idx)
    return {
        "n": int(len(idx)),
        "span": int(idx[-1] - idx[0] + 1) if len(idx) else 0,
        "maxgap_diff": int(gaps.max()) if len(gaps) else 0,
        "first": int(idx[0] + 1) if len(idx) else None,
        "last": int(idx[-1] + 1) if len(idx) else None,
    }


def uniform_energy(F):
    """E_unif, D_unif, W_lb=1/E_unif (lower bound on W) via exact FFT convolution
    rounded to nearest integer counts."""
    a = F.astype(float)
    n = int(F.sum())
    size = 1
    while size < 2 * len(a):
        size *= 2
    fa = np.fft.rfft(a, size)
    conv = np.rfft_inv if False else np.fft.irfft(fa * fa, size)[:2 * len(a) - 1]
    r = np.rint(conv).astype(np.int64)
    # sanity: sum r = n^2
    E = float(np.sum((r.astype(float) / (n * n)) ** 2))
    return {
        "E_unif": E,
        "D_unif": (1.0 / n) / E if E > 0 else None,
        "W_lb_1_over_Eunif": 1.0 / E if E > 0 else None,
        "R_max_repr": int(r.max()) if len(r) else 0,
        "sum_r_check": int(r.sum()),
        "n2_check": n * n,
    }


def _ap_best(uncovered_idx, used_mods, cand_primes):
    """uncovered_idx: 0-based indices; x=idx+1. Return (covered, m, a) best over primes."""
    if len(uncovered_idx) == 0:
        return (0, None, None)
    xs = uncovered_idx + 1
    best = (0, None, None)
    for m in cand_primes:
        if m in used_mods:
            continue
        counts = np.bincount(xs % m, minlength=m)
        a = int(np.argmax(counts))
        c = int(counts[a])
        if c > best[0]:
            best = (c, m, a)
    return best


def greedy_ap_completion(N, F, forced_aps, forced_intervals, cand_primes, max_add=300):
    aps = list(forced_aps)
    intervals = list(forced_intervals)
    U = cover_union(N, aps, intervals)
    used = {m for m, a in aps}
    added = 0
    while True:
        uncovered = np.flatnonzero(F & ~U)
        if len(uncovered) == 0:
            return aps, intervals, {"added_aps": added, "completed": True}
        if added >= max_add:
            return aps, intervals, {"added_aps": added, "completed": False}
        c, m, a = _ap_best(uncovered, used, cand_primes)
        if m is None or c == 0:
            return aps, intervals, {"added_aps": added, "completed": False}
        aps.append((m, a)); used.add(m); added += 1
        x = np.arange(1, N + 1)
        U |= (x % m == a)


def greedy_mixed(N, F, forced_aps, blocks, cand_primes, score="eff", max_iter=600):
    """Greedy: repeatedly add best AP class or single block interval.
    score='eff': maximize covered/(1+delta_U); 'abs': maximize covered.
    Heuristic search only."""
    aps = list(forced_aps)
    intervals = []
    used_mods = {m for m, a in aps}
    used_blocks = set()
    U = cover_union(N, aps, intervals)
    xall = np.arange(1, N + 1)
    it = 0
    while it < max_iter:
        uncovered_mask = F & ~U
        if not uncovered_mask.any():
            return aps, intervals, {"iters": it, "completed": True}
        unc_idx = np.flatnonzero(uncovered_mask)
        # best block interval
        best_block = (-1, None, 0, 0)  # score, t, covered, deltaU
        for t, (lo, hi) in enumerate(blocks):
            if t in used_blocks:
                continue
            cov = int(uncovered_mask[lo:hi + 1].sum())
            if cov == 0:
                continue
            delta = int((~U[lo:hi + 1]).sum())
            sc = cov / (1 + delta) if score == "eff" else cov
            if sc > best_block[0]:
                best_block = (sc, t, cov, delta)
        # best AP
        c_ap, m_ap, a_ap = _ap_best(unc_idx, used_mods, cand_primes)
        delta_ap = 0
        sc_ap = -1
        if m_ap is not None and c_ap > 0:
            mask = (xall % m_ap == a_ap)
            delta_ap = int((mask & ~U).sum())
            sc_ap = c_ap / (1 + delta_ap) if score == "eff" else c_ap
        # choose
        if best_block[1] is not None and best_block[0] >= sc_ap:
            t = best_block[1]
            lo, hi = blocks[t]
            intervals.append((lo, hi)); used_blocks.add(t)
            U[lo:hi + 1] = True
        elif m_ap is not None:
            aps.append((m_ap, a_ap)); used_mods.add(m_ap)
            U |= (xall % m_ap == a_ap)
        else:
            return aps, intervals, {"iters": it, "completed": False}
        it += 1
    return aps, intervals, {"iters": it, "completed": bool(not (F & ~U).any())}
