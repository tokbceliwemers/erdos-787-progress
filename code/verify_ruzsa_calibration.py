"""Verify Ruzsa-calibration barriers for relation-height, cone-shell, and separator routes."""

from __future__ import annotations

import math
from fractions import Fraction
from math import gcd, lcm

from verify_cone_adapted_relation_coordinates import nullspace, primitive_oriented
from verify_freiman_relation_height_bound import coordinate_map, core_depth


def gen_ball(d: int, r: int) -> list[tuple[int, ...]]:
    if d == 1:
        lim = math.isqrt(r)
        return [(x,) for x in range(-lim, lim + 1)]
    out: list[tuple[int, ...]] = []
    lim = math.isqrt(r)
    for x in range(-lim, lim + 1):
        rem = r - x * x
        for sub in gen_ball(d - 1, rem):
            out.append((x,) + sub)
    return out


def gen_ball_dd(d: int, r: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(idx: int, rem: int, parity: int, cur: list[int]) -> None:
        if idx == d - 1:
            lim = math.isqrt(rem)
            for v in range(-lim, lim + 1):
                if (v & 1) == parity:
                    out.append(tuple(cur + [v]))
            return
        lim = math.isqrt(rem)
        for v in range(-lim, lim + 1):
            cur.append(v)
            rec(idx + 1, rem - v * v, parity ^ (v & 1), cur)
            cur.pop()

    rec(0, r, 0, [])
    return out


def make_sep_zd_ruzsa(d: int, r: int) -> tuple[list[tuple[int, tuple[int, ...]]], int]:
    c_val = 10 * r + 1
    pts: list[tuple[int, tuple[int, ...]]] = []
    for i in range(r + 1):
        scale = 1 << i
        for u in gen_ball(d, r - i):
            pts.append((i, tuple(scale * (c_val + u[t]) for t in range(d))))
    return pts, c_val


def make_sep_dd_ruzsa(d: int, levels: int) -> tuple[list[tuple[int, tuple[int, ...]]], int]:
    r = 2 * levels
    c_val = 10 * r + 1
    pts: list[tuple[int, tuple[int, ...]]] = []
    for i in range(levels + 1):
        scale = 1 << i
        for u in gen_ball_dd(d, r - 2 * i):
            pts.append((i, tuple(scale * (c_val + u[t]) for t in range(d))))
    return pts, c_val


def radix_embed(vec: tuple[int, ...], base: int) -> int:
    total = 0
    pow_q = 1
    for coord in vec:
        total += coord * pow_q
        pow_q *= base
    return total


def build_relation_rows(scalars: list[int]) -> list[dict[int, int]]:
    idx = {s: i for i, s in enumerate(scalars)}
    rows: list[dict[int, int]] = []
    n = len(scalars)
    for i in range(n):
        si = scalars[i]
        for j in range(i + 1, n):
            sm = si + scalars[j]
            k = idx.get(sm)
            if k is not None:
                rows.append({i: 1, j: 1, k: -1})
    return rows


def sparse_pivots(rows: list[dict[int, int]], mod: int = 1_000_000_007) -> tuple[dict[int, dict[int, int]], list[dict[int, int]]]:
    pivots: dict[int, dict[int, int]] = {}
    selected: list[dict[int, int]] = []
    for row in rows:
        w = {c: v % mod for c, v in row.items() if v % mod != 0}
        added = False
        while w:
            lead = min(w.keys())
            if lead in pivots:
                f = w[lead]
                p = pivots[lead]
                for c, pv in p.items():
                    nv = (w.get(c, 0) - f * pv) % mod
                    if nv:
                        w[c] = nv
                    else:
                        w.pop(c, None)
            else:
                inv = pow(w[lead], mod - 2, mod)
                pivots[lead] = {c: (v * inv) % mod for c, v in w.items()}
                added = True
                break
        if added:
            selected.append(row)
    return pivots, selected


def in_span_mod(pivots: dict[int, dict[int, int]], vec: dict[int, int], mod: int = 1_000_000_007) -> bool:
    w = {c: v % mod for c, v in vec.items() if v % mod != 0}
    while w:
        lead = min(w.keys())
        if lead not in pivots:
            return False
        f = w[lead]
        p = pivots[lead]
        for c, pv in p.items():
            nv = (w.get(c, 0) - f * pv) % mod
            if nv:
                w[c] = nv
            else:
                w.pop(c, None)
    return True


def fast_coordinate_map_from_basis(
    host: tuple[int, ...],
    relation_vectors: list[list[int]],
    independent_set: tuple[int, ...],
    quotient_rank: int,
) -> list[tuple[int, ...]]:
    """Compute the exact same integer coordinate map as verify_freiman via incremental selection + single inversion."""
    n = len(host)
    index = {value: i for i, value in enumerate(host)}
    labelled_rows: list[tuple[list[int], str | int]] = [
        (row, "relation") for row in relation_vectors
    ]
    labelled_rows.extend(
        ([int(i == index[value]) for i in range(n)], value)
        for value in independent_set
    )

    # Incremental Fraction pivot selection (O(n^3) once instead of O(n^4))
    selected: list[tuple[list[int], str | int]] = []
    pivots: dict[int, list[Fraction]] = {}
    for row, label in labelled_rows:
        vec = [Fraction(v) for v in row]
        for col in sorted(pivots.keys()):
            if vec[col] != 0:
                f = vec[col]
                piv = pivots[col]
                for j in range(col, n):
                    vec[j] -= f * piv[j]
        lead = next((c for c in range(n) if vec[c] != 0), None)
        if lead is not None:
            sc = vec[lead]
            pivots[lead] = [v / sc for v in vec]
            selected.append((row, label))
            if len(selected) == n:
                break

    assert len(selected) == n
    assert sum(label != "relation" for _, label in selected) == quotient_rank

    transposed = [
        [Fraction(selected[column][0][row]) for column in range(n)]
        + [Fraction(int(row == col)) for col in range(n)]
        for row in range(n)
    ]
    for column in range(n):
        pivot = next(row for row in range(column, n) if transposed[row][column])
        transposed[column], transposed[pivot] = transposed[pivot], transposed[column]
        scale = transposed[column][column]
        transposed[column] = [v / scale for v in transposed[column]]
        for row in range(n):
            if row == column or not transposed[row][column]:
                continue
            factor = transposed[row][column]
            piv_row = transposed[column]
            cur_row = transposed[row]
            for j in range(column, 2 * n):
                cur_row[j] -= factor * piv_row[j]

    ind_cols = [col for col, (_, label) in enumerate(selected) if label != "relation"]
    raw = [
        [transposed[col][n + a] for col in ind_cols]
        for a in range(n)
    ]

    integer_coordinates = [[0] * quotient_rank for _ in host]
    for coordinate in range(quotient_rank):
        denominator = 1
        for row in raw:
            denominator = lcm(denominator, row[coordinate].denominator)
        values = [int(row[coordinate] * denominator) for row in raw]
        divisor = 0
        for value in values:
            divisor = gcd(divisor, abs(value))
        assert divisor > 0
        values = [value // divisor for value in values]
        for row, value in zip(integer_coordinates, values):
            row[coordinate] = value
    return [tuple(row) for row in integer_coordinates]


def verify_parallelogram_scaling_and_separators() -> dict[str, int]:
    zd_checked = 0
    sep_cases = 0
    for d, r in ((2, 4), (2, 8), (2, 12), (3, 5), (3, 8), (3, 10), (4, 6)):
        pts, c_val = make_sep_zd_ruzsa(d, r)
        base = (1 << (r + 2)) * (c_val + r + 5) + 1
        scalars = [radix_embed(v, base) for _, v in pts]
        idx = {s: i for i, s in enumerate(scalars)}
        rows = build_relation_rows(scalars)
        pivots, _ = sparse_pivots(rows)

        c_idx = idx[radix_embed((c_val,) * d, base)]
        for i in range(1, r - 1):
            sc = 1 << i
            ci = idx[radix_embed((sc * c_val,) * d, base)]
            assert in_span_mod(pivots, {ci: 1, c_idx: -sc}), (d, r, i)

        shift_limit = r - 7 if d == 2 else r - 3
        if shift_limit >= 1:
            for ax in range(d):
                base_vec = tuple(c_val + (1 if t == ax else 0) for t in range(d))
                b_idx = idx[radix_embed(base_vec, base)]
                for i in range(1, shift_limit + 1):
                    sc = 1 << i
                    vi = idx[radix_embed(tuple(sc * x for x in base_vec), base)]
                    assert in_span_mod(pivots, {vi: 1, b_idx: -sc}), (d, r, ax, i)
        zd_checked += 1

        if r >= 6:
            layers: list[list[int]] = [[] for _ in range(r + 1)]
            for pos, (layer, _) in enumerate(pts):
                layers[layer].append(pos)
            cum = 0
            i_star = 0
            for layer_idx, group in enumerate(layers):
                cum += len(group)
                if cum >= len(pts) // 2:
                    i_star = layer_idx
                    break
            prev_layer = layers[i_star - 1]
            sep_set = set(layers[i_star])
            witnesses = set()
            for a_idx in range(len(prev_layer)):
                ia = prev_layer[a_idx]
                for b_idx in range(a_idx + 1, len(prev_layer)):
                    ib = prev_layer[b_idx]
                    sm = scalars[ia] + scalars[ib]
                    tgt = idx.get(sm)
                    if tgt is not None and tgt in sep_set:
                        witnesses.add(tgt)
            k_upper = r * (1 << d) + 1
            assert len(prev_layer) <= k_upper * (len(witnesses) + 1)
            sep_cases += 1

    dd_checked = 0
    for d, levels in ((4, 4), (4, 5), (4, 6)):
        pts, c_val = make_sep_dd_ruzsa(d, levels)
        r = 2 * levels
        base = (1 << (levels + 2)) * (c_val + r + 5) + 1
        scalars = [radix_embed(v, base) for _, v in pts]
        idx = {s: i for i, s in enumerate(scalars)}
        rows = build_relation_rows(scalars)
        pivots, _ = sparse_pivots(rows)
        c_idx = idx[radix_embed((c_val,) * d, base)]
        for i in range(1, levels - 1):
            sc = 1 << i
            ci = idx[radix_embed((sc * c_val,) * d, base)]
            assert in_span_mod(pivots, {ci: 1, c_idx: -sc}), (d, levels, i)
        dd_checked += 1

    return {"zd_hosts": zd_checked, "dd_hosts": dd_checked, "layer_cut_cases": sep_cases}


def verify_freiman_and_cone_calibration() -> dict[str, object]:
    # Cross-check fast_coordinate_map against reference coordinate_map on SepRuzsa(2, 4) (n=37).
    pts_sm, c_sm = make_sep_zd_ruzsa(2, 4)
    base_sm = (1 << 6) * (c_sm + 9) + 1
    sc_sm = [radix_embed(v, base_sm) for _, v in pts_sm]
    idx_sm = {s: i for i, s in enumerate(sc_sm)}
    rows_sm = build_relation_rows(sc_sm)
    _, sel_sm = sparse_pivots(rows_sm)
    q_sm = len(sc_sm) - len(sel_sm)
    basis_sm = [[row.get(c, 0) for c in range(len(sc_sm))] for row in sel_sm]
    ind_sm = {idx_sm[radix_embed((c_sm + 1, c_sm), base_sm)], idx_sm[radix_embed((c_sm, c_sm + 1), base_sm)]}
    adj_sm = [set() for _ in range(len(sc_sm))]
    for row in rows_sm:
        c2 = [c for c, val in row.items() if val == 1]
        if len(c2) == 2:
            adj_sm[c2[0]].add(c2[1])
            adj_sm[c2[1]].add(c2[0])
    for pos in range(len(sc_sm)):
        if pos not in ind_sm and not (adj_sm[pos] & ind_sm):
            ind_sm.add(pos)
    ind_sm_tuple = tuple(sc_sm[pos] for pos in sorted(ind_sm))
    assert (
        fast_coordinate_map_from_basis(tuple(sc_sm), basis_sm, ind_sm_tuple, q_sm)
        == coordinate_map(tuple(sc_sm), basis_sm, ind_sm_tuple, q_sm)
    )

    # Now audit SepRuzsa(d=2, r=8) (n=125) quickly.
    d, r = 2, 8
    pts, c_val = make_sep_zd_ruzsa(d, r)
    base = (1 << (r + 2)) * (c_val + r + 5) + 1
    scalars = [radix_embed(v, base) for _, v in pts]
    idx = {s: i for i, s in enumerate(scalars)}
    n = len(scalars)

    rows = build_relation_rows(scalars)
    _, selected = sparse_pivots(rows)
    q_rank = n - len(selected)
    basis_rel = [[row.get(c, 0) for c in range(n)] for row in selected]

    ind_set = {
        idx[radix_embed((c_val + 1, c_val), base)],
        idx[radix_embed((c_val, c_val + 1), base)],
    }
    adj = [set() for _ in range(n)]
    for row in rows:
        c2 = [c for c, val in row.items() if val == 1]
        if len(c2) == 2:
            adj[c2[0]].add(c2[1])
            adj[c2[1]].add(c2[0])
    for pos in range(n):
        if pos not in ind_set and not (adj[pos] & ind_set):
            ind_set.add(pos)

    ind_tuple = tuple(scalars[pos] for pos in sorted(ind_set))
    host_tuple = tuple(scalars)
    model = fast_coordinate_map_from_basis(host_tuple, basis_rel, ind_tuple, q_rank)
    depths = [core_depth([pt[c] for pt in model])[0] for c in range(q_rank)]
    assert max(depths) >= r - 2

    from itertools import combinations
    ind_rows = [model[host_tuple.index(v)] for v in ind_tuple]
    rays = set()
    for active in combinations(ind_rows, q_rank - 1):
        ker = nullspace(list(active), q_rank)
        if len(ker) != 1:
            continue
        vec = ker[0]
        dots = [sum(vec[t] * row[t] for t in range(q_rank)) for row in ind_rows]
        if all(dt >= 0 for dt in dots) and any(dt != 0 for dt in dots):
            rays.add(primitive_oriented(vec))
        elif all(dt <= 0 for dt in dots) and any(dt != 0 for dt in dots):
            rays.add(primitive_oriented(tuple(-c for c in vec)))

    ray_depths = []
    ray_shells = []
    for ray in sorted(rays):
        vals = [sum(ray[t] * pt[t] for t in range(q_rank)) for pt in model]
        dp, _ = core_depth(vals)
        ray_depths.append(dp)
        nz = [abs(v) for v in vals if v != 0]
        ray_shells.append(int(math.floor(math.log2(max(nz) / min(nz)))) + 1)

    assert q_rank >= d
    assert sum(1 for dp in depths if dp >= r - 7) >= d, (depths, q_rank)
    assert max(depths) >= r - 2
    assert sum(1 for dp in ray_depths if dp >= r - 7) >= d, ray_depths
    assert max(ray_shells) >= r - 1

    return {
        "host": f"SepRuzsa(d={d},r={r})",
        "n": n,
        "dim_VA": q_rank,
        "freiman_depths": depths,
        "cone_rays": len(rays),
        "cone_depths_summary": (min(ray_depths), max(ray_depths), sorted(ray_depths)),
        "cone_shells_summary": (min(ray_shells), max(ray_shells), sorted(ray_shells)),
    }


def verify_bresenham_routing() -> dict[str, int]:
    d_seg = 2
    s_ball = 64
    inner_radius = math.sqrt(s_ball - 1) - math.sqrt(d_seg)
    inner_bound = int(math.floor(inner_radius * inner_radius))
    assert inner_bound > 0
    pts_inner = gen_ball(d_seg, inner_bound)
    L_steps = 2 * math.ceil(math.sqrt(s_ball)) + 1
    pair_checks = 0
    parity = (0, 0)
    for step_u in range(0, len(pts_inner), max(1, len(pts_inner) // 8)):
        for step_v in range(0, len(pts_inner), max(1, len(pts_inner) // 8)):
            u = pts_inner[step_u]
            v = pts_inner[step_v]
            prev_w = None
            for step in range(L_steps + 1):
                t = Fraction(step, L_steps)
                w = tuple(
                    parity[c] + 2 * round(((1 - t) * u[c] + t * v[c] - parity[c]) / 2)
                    for c in range(d_seg)
                )
                assert sum(x * x for x in w) <= s_ball
                if t >= Fraction(1, 2):
                    for c in range(d_seg):
                        est = (w[c] - (1 - t) * u[c]) / t
                        assert abs(v[c] - est) <= 2
                else:
                    for c in range(d_seg):
                        est = (w[c] - t * v[c]) / (1 - t)
                        assert abs(u[c] - est) <= 2
                if prev_w is not None and prev_w != w:
                    assert all((prev_w[c] - w[c]) % 2 == 0 for c in range(d_seg))
                    mid = tuple((prev_w[c] + w[c]) // 2 for c in range(d_seg))
                    assert sum(x * x for x in mid) <= s_ball - 1
                prev_w = w
            pair_checks += 1
    return {"bresenham_segment_pairs_checked": pair_checks, "inner_bound": inner_bound}


def main() -> None:
    scaling = verify_parallelogram_scaling_and_separators()
    cone_info = verify_freiman_and_cone_calibration()
    routing = verify_bresenham_routing()
    print({"scaling_and_sep": scaling, "cone_info": cone_info, "routing": routing})


if __name__ == "__main__":
    main()
