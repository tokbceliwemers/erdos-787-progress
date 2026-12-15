"""Mesoscopic family constructions for Round2 R2-D toys.
All sets are sorted lists of ints. Y constructions are subsets of the
integer distinct-pair midpoint pool of X (verified in caller where the
construction is interval-based; pool-random constructions select from
explicit pool intervals).
"""
import numpy as np


def blocks_from_starts(starts, ell):
    out = []
    for s in starts:
        out.extend(range(int(s), int(s) + ell))
    return sorted(set(out))


def pool_intervals(X_blocks):
    """X_blocks: list of (start, ell). Return list of (lo, hi) inclusive
    integer midpoint intervals for block pairs a<=b (a==b uses distinct
    point pairs inside the block). Interval length ~ell."""
    ivs = []
    B = len(X_blocks)
    for a in range(B):
        sa, la = X_blocks[a]
        for b in range(a, B):
            sb, lb = X_blocks[b]
            lo = (sa + sb + 1) // 2 if (sa + sb) % 2 else (sa + sb) // 2
            # sums range [sa+sb, sa+sb+la+lb-2]; midpoints z with 2z in range
            smin = sa + sb
            smax = sa + sb + la + lb - 2
            zlo = (smin + 1) // 2
            zhi = smax // 2
            if zhi >= zlo:
                ivs.append((zlo, zhi))
    return ivs


def random_pool_Y(X_blocks, target, ell_y_len, rng):
    """Place intervals of length ell_y_len inside random pool intervals
    until total size >= target (trim last). Returns Y list."""
    ivs = pool_intervals(X_blocks)
    order = rng.permutation(len(ivs))
    Y = set()
    for idx in order:
        if len(Y) >= target:
            break
        lo, hi = ivs[int(idx)]
        span = hi - lo + 1
        if span <= 0:
            continue
        L = min(ell_y_len, span)
        st = int(rng.integers(lo, hi - L + 2))
        for z in range(st, st + L):
            Y.add(z)
    return sorted(Y)


def top_pool_Y(X_blocks, target, ell_y_len, rng):
    """Rank pool intervals by number of block pairs mapping to them
    (multiplicity proxy: count of pairs (a,b) with same interval centre
    bucket is approximated by grouping intervals by (lo//? ) -- here we
    simply take pool intervals in order of a popularity score computed
    from centre coincidences: group intervals by round(centre) and count.
    Then place blocks in most popular intervals first (random order
    inside ties)."""
    ivs = pool_intervals(X_blocks)
    # popularity: number of intervals sharing (approximately) same centre
    centres = np.array([(lo + hi) / 2.0 for lo, hi in ivs])
    # score via sorting centres and counting neighbours within ell/2
    order_cent = np.argsort(centres)
    cs = centres[order_cent]
    ell_typ = np.median([hi - lo + 1 for lo, hi in ivs]) if ivs else 1
    pop = np.zeros(len(ivs), dtype=int)
    # two-pointer count within +-ell_typ/2
    j0 = 0
    for ii in range(len(cs)):
        while cs[ii] - cs[j0] > ell_typ / 2:
            j0 += 1
        j1 = ii
        while j1 + 1 < len(cs) and cs[j1 + 1] - cs[ii] <= ell_typ / 2:
            j1 += 1
        pop[order_cent[ii]] = j1 - j0 + 1
    rank = np.argsort(-pop + rng.random(len(ivs)) * 0.5)
    Y = set()
    for idx in rank:
        if len(Y) >= target:
            break
        lo, hi = ivs[int(idx)]
        span = hi - lo + 1
        L = min(ell_y_len, span)
        st = (lo + hi - L + 1) // 2
        for z in range(st, st + L):
            Y.add(z)
    return sorted(Y)


def nested_Y(blocks, ell, frac_len, mode, rng):
    """Y inside each source block [s, s+ell): mode align = central interval,
    randint = random-start interval, randsub = Bernoulli(frac_len/ell)."""
    Y = []
    for s in blocks:
        if mode == "align":
            st = s + (ell - frac_len) // 2
            Y.extend(range(st, st + frac_len))
        elif mode == "randint":
            st = s + int(rng.integers(0, ell - frac_len + 1))
            Y.extend(range(st, st + frac_len))
        elif mode == "randsub":
            p = frac_len / ell
            for z in range(s, s + ell):
                if rng.random() < p:
                    Y.append(z)
        else:
            raise ValueError(mode)
    return sorted(set(Y))


def cluster_offsets(C, span_c, span_max, rng, tries=200):
    """Greedy random offsets in [0, span_max] whose pair sums are
    separated >= 3*span_c (approx dissociated). Returns list or None."""
    offs = []
    # candidate pool: random positions, accept greedily
    cand = rng.integers(0, span_max + 1, size=20000)
    sums = []
    for o in cand:
        ok = True
        for p in offs:
            s = int(o) + int(p)
            for q in sums:
                if abs(s - q) < 3 * span_c:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            offs.append(int(o))
            sums.extend([int(o) + int(p) for p in offs])
            if len(offs) >= C:
                return sorted(offs)
    return None
