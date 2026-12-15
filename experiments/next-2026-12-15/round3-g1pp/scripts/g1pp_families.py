"""G1'' toy GAP_d families (Round3 R3-D). Copied/adapted ideas from
round2-mesoscopic/scripts/meso_families.py (attribution retained there);
this file is new for round3-g1pp: digitwise GAP centres, pool intervals
by centre-sum sigma, and Y profiles (top / random / fractal cube /
fractal rectangular incl. column tiles) sampled at interval level.
All Y are unions of whole pool intervals (length ~ell), hence block
unions inside Mid(X). Sets are sorted lists of ints.
"""
import itertools
import numpy as np


def gap_centres(ks, Ps):
    """Centres s = sum_i c_i P_i, c_i in [0,k_i). Returns array (k,d) digit
    tuples and starts array."""
    ranges = [range(k) for k in ks]
    digits = np.array(list(itertools.product(*ranges)), dtype=np.int64)
    starts = digits @ np.array(Ps, dtype=np.int64)
    return digits, starts


def make_X(ks, Ps, ell):
    digits, starts = gap_centres(ks, Ps)
    X = []
    for s in starts:
        X.extend(range(int(s), int(s) + ell))
    return sorted(set(X)), digits, starts


def sigma_list(ks):
    """All centre-sum digit tuples sigma_i in [0,2k_i-2]."""
    ranges = [range(2 * k - 1) for k in ks]
    return np.array(list(itertools.product(*ranges)), dtype=np.int64)


def pool_interval(sigma_val, ell):
    """Integer midpoints z with 2z in [sigma_val, sigma_val+2ell-2].
    Returns (lo,hi) inclusive, possibly empty."""
    lo = (sigma_val + 1) // 2
    hi = (sigma_val + 2 * ell - 2) // 2
    return lo, hi


def multiplicity(sigma_digits, ks):
    """m_sigma = prod_i mu_i(sigma_i), mu_i(t)=min(t+1,2k_i-1-t)."""
    mu = np.minimum(sigma_digits + 1, 2 * np.array(ks)[None, :] - 1 - sigma_digits)
    return np.prod(mu, axis=1)


def dyadic_scales(ks):
    """All rectangular dyadic side vectors m_i in {1,2,4,...<=k_i} (each
    capped also at largest power of two <=k_i; tile partition uses blocks
    of side m_i, last block may be shorter -- handled in top_mask)."""
    out = []
    choices = []
    for k in ks:
        ch = []
        m = 1
        while m <= k:
            ch.append(m)
            m *= 2
        choices.append(ch)
    for vec in itertools.product(*choices):
        out.append(tuple(vec))
    return out


def top_mask_for_scale(sigmas, ks, sides):
    """For each sigma (row), is sigma in Top(T) for the tile T (at this
    rectangular dyadic scale) whose Mid(T,T) contains sigma?
    Tile blocks: coord i partitioned into intervals [t, t+m_i) (m_i=sides[i],
    last may be short: effective length m_eff).
    sigma in Mid(T,T) iff sigma_i in [2t_i, 2t_i+2*m_eff_i-2] for block t_i.
    Top: sigma_i in central half [2t_i + m_eff_i//2, 2t_i + 3*m_eff_i//2]
    (for m_eff=1 this is the single value 2t_i, with the // convention
    giving [2t_i, 2t_i+1] intersected with Mid range = {2t_i}).
    Sigma in a gap between block sum-intervals gets False.
    """
    d = len(ks)
    ok = np.ones(len(sigmas), dtype=bool)
    for i in range(d):
        m = sides[i]
        k = ks[i]
        s = sigmas[:, i]
        t = (s // (2 * m)) * m if m > 0 else np.zeros_like(s)
        # effective block length: min(m, k-t); for blocks beyond data, t<k required
        m_eff = np.minimum(m, k - t)
        lo_mid = 2 * t
        hi_mid = 2 * t + 2 * m_eff - 2
        in_mid = (s >= lo_mid) & (s <= hi_mid) & (t < k)
        lo_top = 2 * t + m_eff // 2
        hi_top = 2 * t + (3 * m_eff) // 2
        if m_eff.min() == 1:
            # per-row adjust handled by formula: lo_top=2t, hi_top=2t+1, intersect Mid
            pass
        in_top = in_mid & (s >= lo_top) & (s <= hi_top)
        ok &= in_top
    return ok


def build_Y(ks, Ps, ell, profile, target_size, rng):
    """Sample Y as union of whole pool intervals.
    profile: 'top' | 'random' | 'fractal_cube' | 'fractal_rect'
    Score s_sigma:
      top:          1_{top global m_sigma by rank} handled separately
      random:       1 for all sigma
      fractal_cube: 1(base) + sum_{cube dyadic scales m} 1_{sigma in Top_m}
      fractal_rect: 1(base) + sum_{rect dyadic scales} 1_{sigma in Top}
    Inclusion prob delta_sigma = min(1, theta * s_sigma), theta chosen by
    bisection so E[#intervals] = target_size/ell (approx, interval lengths
    ell or ell-1; use exact expected size via interval lengths).
    Returns Y sorted list, info dict.
    """
    sig = sigma_list(ks)
    sig_vals = sig @ np.array(Ps, dtype=np.int64)
    mult = multiplicity(sig, ks)
    intervals = [pool_interval(int(v), ell) for v in sig_vals]
    lens = np.array([max(0, hi - lo + 1) for lo, hi in intervals], dtype=float)
    if profile == "top":
        # deterministic: take intervals in decreasing mult until target
        order = np.argsort(-mult + rng.random(len(mult)) * 1e-9)
        Y = set()
        chosen = []
        for idx in order:
            if len(Y) >= target_size:
                break
            lo, hi = intervals[int(idx)]
            for z in range(lo, hi + 1):
                Y.add(z)
            chosen.append(int(idx))
        return sorted(Y), {"profile": profile, "n_intervals_chosen": len(chosen),
                            "top_mult_threshold": float(mult[chosen].min()) if chosen else None}
    if profile == "random":
        score = np.ones(len(sig))
        scales_used = []
    elif profile in ("fractal_cube", "fractal_rect"):
        score = np.ones(len(sig))  # base
        if profile == "fractal_cube":
            mmax = min(ks)
            scales = []
            m = 1
            while m <= mmax:
                scales.append(tuple([m] * len(ks)))
                m *= 2
        else:
            scales = dyadic_scales(ks)
        scales_used = scales
        for sides in scales:
            score = score + top_mask_for_scale(sig, ks, sides).astype(float)
    else:
        raise ValueError(profile)
    # bisection for theta: E[size] = sum delta_i * len_i
    lo_t, hi_t = 0.0, 1.0
    # expand hi until E>=target or theta=... score>=1 so theta=1 gives subset of full pool
    for _ in range(60):
        mid = (lo_t + hi_t) / 2
        delta = np.minimum(1.0, mid * score)
        exp_size = float(delta @ lens)
        if exp_size < target_size:
            lo_t = mid
        else:
            hi_t = mid
    theta = (lo_t + hi_t) / 2
    delta = np.minimum(1.0, theta * score)
    keep = rng.random(len(sig)) < delta
    Y = set()
    for idx in np.where(keep)[0]:
        lo, hi = intervals[int(idx)]
        for z in range(lo, hi + 1):
            Y.add(z)
    return sorted(Y), {"profile": profile, "theta": float(theta),
                        "n_scales": len(scales_used) if profile != "random" else 0,
                        "expected_size": float(delta @ lens),
                        "score_max": float(score.max())}
