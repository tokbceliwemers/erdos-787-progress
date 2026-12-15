"""Explicit independent-set constructions for G1'' toys (Round3 R3-D).
Every returned size is a verified independent set (pairwise midpoint
check via alpha_search.verify_independent) or an exact gap count.
These are LOWER bounds on alpha(G(X,Y)); never upper bounds.
Constructions:
 - gap lemma: X points in a Y-free interval (incl. tails)
 - corner/central columns: fix all centre coords except direction i,
   offset r; greedy inside the column; also Turan count k_i/(f+1)
   where f = #Y-labels in the column midpoint set (exact count).
 - dyadic tiles: greedy inside X_T for sampled tiles (corner/centre).
 - parity transversal: one random point per parity class (greedy fix).
"""
import itertools
import numpy as np
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from alpha_search import verify_independent, greedy_on_points


def gap_alpha_lb(X, Y):
    Xs = np.array(sorted(X), dtype=np.int64)
    Ys = np.array(sorted(Y), dtype=np.int64)
    edges = np.concatenate([[Xs[0] - 1], Ys, [Xs[-1] + 1]])
    best, best_range = 0, None
    for a, b in zip(edges[:-1], edges[1:]):
        cnt = int(np.searchsorted(Xs, b) - np.searchsorted(Xs, a, side="right"))
        if cnt > best:
            best, best_range = cnt, (int(a), int(b))
    return best, best_range


def column_labels_and_f(digits_col_starts, r, Yset, Ps):
    """digits_col_starts: starts of centres in column. Midpoint labels for
    pairs (a,b) in column at offset r: (s_a+s_b)/2 + r when integer.
    f = #distinct such labels lying in Yset."""
    labs = set()
    S = list(digits_col_starts)
    for i in range(len(S)):
        for j in range(i, len(S)):
            tot = S[i] + S[j] + 2 * r
            if tot % 2 == 0:
                labs.add(tot // 2)
    f = sum(1 for z in labs if z in Yset)
    return f, len(labs)


def column_search(ks, Ps, ell, Xstarts_digits, Y, rng, which_vs="corners+centre+random"):
    """Xstarts_digits: (starts, digits). Search columns in each direction.
    Returns list of records (best per direction)."""
    starts, digits = Xstarts_digits
    Yset = set(Y)
    d = len(ks)
    records = []
    # candidate fixed-coordinate values per other coords: corners (0 or k_j-1)
    # choose a few patterns
    patterns = []
    patterns.append(tuple(0 for _ in range(d)))
    patterns.append(tuple(k - 1 for k in ks))
    patterns.append(tuple(k // 2 for k in ks))
    for _ in range(3):
        patterns.append(tuple(int(rng.integers(0, k)) for k in ks))
    for i in range(d):
        best = {"dir": i, "alpha_lb": 0, "turan_lb": 0.0, "f_col": None,
                "col_len": int(ks[i]), "n_labels": None, "how": None}
        for pat in patterns:
            mask = np.ones(len(digits), dtype=bool)
            for j in range(d):
                if j != i:
                    mask &= (digits[:, j] == pat[j])
            col_starts = starts[mask]
            if len(col_starts) == 0:
                continue
            for r in range(ell):
                pts = sorted(int(s) + r for s in col_starts)
                f, nlabs = column_labels_and_f(col_starts, r, Yset, Ps)
                turan = len(pts) / (f + 1)
                if turan > best["turan_lb"]:
                    best["turan_lb"] = float(turan)
                    best["f_col"], best["n_labels"] = int(f), int(nlabs)
                sz, U = greedy_on_points(pts, Yset, rng, trials=8)
                if sz > best["alpha_lb"]:
                    best.update({"alpha_lb": int(sz), "how": f"col_dir{i}_pat{pat}_r{r}_greedy",
                                 "f_col": int(f), "n_labels": int(nlabs),
                                 "turan_lb": float(turan)})
                    assert verify_independent(U, Yset)
        records.append(best)
    return records


def tile_search(ks, Ps, ell, Xstarts_digits, Y, rng, max_tiles=14):
    """Greedy inside sampled dyadic tiles (corner + centre positions,
    cube sides 2,4,...). Points in tile = centres in digit box + offsets."""
    starts, digits = Xstarts_digits
    Yset = set(Y)
    d = len(ks)
    best = {"alpha_lb": 0, "how": None, "tile": None}
    sides_list = []
    m = 2
    while m <= min(ks):
        sides_list.append(m)
        m *= 2
    origins_list = []
    for m in sides_list:
        origins_list.append(tuple(0 for _ in range(d)))
        origins_list.append(tuple(min(k - m, k // 2) for k in ks))
        origins_list.append(tuple(k - m for k in ks))
    count = 0
    for sides_m in sides_list:
        for org in origins_list[:3]:
            if count >= max_tiles:
                break
            mask = np.ones(len(digits), dtype=bool)
            for j in range(d):
                mask &= (digits[:, j] >= org[j]) & (digits[:, j] < org[j] + sides_m)
            pts_all = []
            for s in starts[mask]:
                pts_all.extend(range(int(s), int(s) + ell))
            pts_all = sorted(set(pts_all))
            if len(pts_all) <= best["alpha_lb"] or len(pts_all) > 2500:
                if len(pts_all) > 2500:
                    # subsample centres: use offset-0 transversal in tile
                    pts_all = sorted(int(s) for s in starts[mask])
            sz, U = greedy_on_points(pts_all, Yset, rng, trials=4)
            count += 1
            if sz > best["alpha_lb"]:
                best = {"alpha_lb": int(sz), "how": f"tile_side{sides_m}_org{org}",
                        "tile": (sides_m, org)}
                assert verify_independent(U, Yset)
    return best


def parity_transversal_search(starts, digits, ell, Y, rng, trials=30):
    """One point per parity class (classes present), random choices,
    then greedy deletion of bad pairs. Verified."""
    Yset = set(Y)
    d = digits.shape[1]
    classes = {}
    for idx in range(len(digits)):
        key = tuple(int(digits[idx, j] % 2) for j in range(d))
        classes.setdefault(key, []).append(idx)
    best = 0
    for _ in range(trials):
        chosen = []
        for key, idxs in classes.items():
            i = int(rng.choice(idxs))
            chosen.append(int(starts[i]) + int(rng.integers(0, ell)))
        # delete one endpoint per bad pair (greedy)
        keep = []
        for x in chosen:
            bad = False
            for yv in keep:
                if (x + yv) % 2 == 0 and ((x + yv) // 2) in Yset:
                    bad = True
                    break
            if not bad:
                keep.append(x)
        if len(keep) > best:
            best = len(keep)
            assert verify_independent(sorted(keep), Yset)
    return best
