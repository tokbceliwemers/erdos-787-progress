"""Exact enumeration of the brief's H_d for d=2,3,4.

H_d: r=16d, b=8d+1, C=2*b^d, e(x)=sum_j x_j b^j,
layer i (0<=i<=r): {2^i (C+e(x)) : sum_j x_j^2 <= r-i}.

Checks (all exact, no sampling):
  * coordinate/e bounds, e injective on the full union ball,
  * layer sets pairwise disjoint, all values > 0,
  * cube [-4,4]^d contained in layer 0 (hence n >= 9^d),
  * every (layer i<r, parity class) is a clique in G_H:
      d=2,3 by direct big-integer pair sums u+v in H (Method A),
      all d by vectorised all-pairs midpoint check (Method B):
      for every ordered pair (x,y) in a class, z=(x+y)/2 is integral,
      ||z||^2 <= (r-i)-1, and (C+e(x))+(C+e(y)) == 2(C+e(z))
      (so u+v is exactly the layer-(i+1) element for z).
  * top layer is the singleton x=0.

Method B enumerates every ordered pair (chunked with numpy); the
diagonal is excluded only when taking the max of ||z||^2.

Usage: python scripts/enumerate_small.py [d ...]   (default 2 3 4)
Output: results/small_enumeration.json
"""
import itertools
import json
import math
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent


def ball_vectors(d, smax):
    """All x in Z^d with sum x_j^2 <= smax, grouped by exact sum of squares."""
    R = math.isqrt(smax)
    by_s = [[] for _ in range(smax + 1)]
    for x in itertools.product(range(-R, R + 1), repeat=d):
        s = sum(v * v for v in x)
        if s <= smax:
            by_s[s].append(x)
    # cumulative balls B_s = {ssq <= s}
    balls = []
    cur = []
    for s in range(smax + 1):
        cur = cur + by_s[s]
        balls.append(list(cur))
    return by_s, balls


def parity_key(x):
    return tuple(v & 1 for v in x)


def check_d(d):
    t0 = time.time()
    r = 16 * d
    b = 8 * d + 1
    C = 2 * b ** d
    powers = [b ** j for j in range(d)]
    boundE = (b ** d - 1) // 2
    assert 2 * boundE == b ** d - 1, "b^d odd"
    # integer forms of the paper inequalities
    assert (4 * d) ** 2 >= r >= 16 * d  # |x_j| <= 4d from x_j^2 <= r
    assert 2 * (4 * d) < b  # digit differences < b (injectivity input)
    geom = sum(powers)
    assert geom * (b - 1) == b ** d - 1
    assert 4 * d * geom == boundE  # the boundary identity, exact

    by_s, balls = ball_vectors(d, r)
    ball_r = balls[r]

    def e_of(x):
        return sum(xj * pj for xj, pj in zip(x, powers))

    e_vals = {}
    for x in ball_r:
        e_vals[x] = e_of(x)
    # e injective on the union ball
    assert len(set(e_vals.values())) == len(ball_r), "e not injective"
    max_abs_e = max(abs(v) for v in e_vals.values())
    argmax_e = max(ball_r, key=lambda x: abs(e_vals[x]))
    assert max_abs_e <= boundE

    # layers
    layers_vals = []
    layers_vecs = []
    for i in range(r + 1):
        vecs = balls[r - i]
        layers_vecs.append(vecs)
        vals = {(1 << i) * (C + e_vals[x]) for x in vecs}
        assert len(vals) == len(vecs), f"layer {i} not injective"
        layers_vals.append(vals)
    seen = set()
    layer_minmax = []
    for i, vals in enumerate(layers_vals):
        assert seen.isdisjoint(vals), f"layer {i} overlaps an earlier layer"
        seen |= vals
        layer_minmax.append([min(vals), max(vals)])
        # theoretical interval containment with the universal bound
        lo_th = (1 << i) * (C - boundE)
        hi_th = (1 << i) * (C + boundE)
        assert lo_th <= min(vals) and max(vals) <= hi_th
        if i > 0:
            assert layer_minmax[i - 1][1] < min(vals)
    H = seen
    n = len(H)
    assert n == sum(len(v) for v in layers_vals)
    assert min(H) > 0

    # cube [-4,4]^d in layer 0
    cube = list(itertools.product(range(-4, 5), repeat=d))
    assert all(sum(v * v for v in x) <= r for x in cube)  # <=16d=r
    layer0_vals = {(C + e_vals[x]) for x in cube}
    assert len(layer0_vals) == 9 ** d
    assert layer0_vals <= layers_vals[0]
    assert n >= 9 ** d

    # top layer singleton
    assert layers_vecs[r] == [(0,) * d] or set(layers_vecs[r]) == {(0,) * d}
    assert len(layers_vals[r]) == 1

    # ---- Method A: direct big-int pair sums (d<=3 only) ----
    pairs_A = 0
    if d <= 3:
        for i in range(r):
            vecs = layers_vecs[i]
            scale = 1 << i
            groups = {}
            for x in vecs:
                groups.setdefault(parity_key(x), []).append(scale * (C + e_vals[x]))
            for vals in groups.values():
                for a_idx in range(len(vals)):
                    ua = vals[a_idx]
                    for b_idx in range(a_idx + 1, len(vals)):
                        pairs_A += 1
                        assert ua + vals[b_idx] in H, (d, i, ua, vals[b_idx])

    # ---- Method B: vectorised all-ordered-pairs midpoint/identity check ----
    V_of = {s: balls[s] for s in range(r + 1)}
    powers_np = np.array(powers, dtype=np.int64)
    pairs_B = 0
    nonempty_classes = 0
    max_mid_norm_deficit_ok = True
    for i in range(r):
        s = r - i
        vecs = V_of[s]
        V = np.array(vecs, dtype=np.int64)
        E = V @ powers_np
        for eps in range(1 << d):
            bits = np.array([(eps >> j) & 1 for j in range(d)], dtype=np.int64)
            mask = np.all((V & 1) == bits, axis=1)
            idx = np.nonzero(mask)[0]
            m = len(idx)
            if m == 0:
                continue
            nonempty_classes += 1
            pairs_B += m * (m - 1) // 2
            if m < 2:
                continue
            Vc = V[idx]
            Ec = E[idx]
            for a in range(0, m, 128):
                chunk = Vc[a:a + 128]
                cE = Ec[a:a + 128]
                S = chunk[:, None, :] + Vc[None, :, :]
                assert np.all(S % 2 == 0), "same-parity sum not even"
                Z = S // 2
                norms = np.sum(Z * Z, axis=2)
                rows = np.arange(a, min(a + 128, m))
                norms[np.arange(len(rows)), rows] = -1  # exclude diagonal
                assert int(norms.max()) <= s - 1, (d, i, eps)
                Ez = np.sum(Z * powers_np, axis=2)
                assert np.all((C + cE[:, None]) + (C + Ec[None, :]) == 2 * (C + Ez))

    cover_bound = r * (1 << d) + 1
    enum_cover = nonempty_classes + 1  # + top singleton block
    assert enum_cover <= cover_bound

    rec = {
        "d": d, "r": r, "b": b, "C": C,
        "ball_r_size": len(ball_r),
        "layer0_size": len(layers_vals[0]),
        "layer_sizes_first_few_i0_to_i4": [len(v) for v in layers_vals[:5]],
        "layer_sizes_last_few": [len(v) for v in layers_vals[-5:]],
        "n_exact": n,
        "nine_pow_d": 9 ** d,
        "sqrt_n_ge_three_pow_d": 3 ** d,
        "min_H": min(H), "max_H": max(H),
        "max_abs_e_exact": max_abs_e,
        "argmax_abs_e_x": list(argmax_e),
        "boundE_(b^d-1)/2": boundE,
        "e_injective_on_union_ball": True,
        "layers_pairwise_disjoint": True,
        "all_positive": True,
        "cube_9_pow_d_in_layer0": True,
        "top_layer_singleton_x0": True,
        "methodA_direct_pairs_checked": pairs_A,
        "methodB_unordered_pairs_checked": pairs_B,
        "nonempty_parity_classes_i_lt_r": nonempty_classes,
        "enumerated_clique_cover_blocks": enum_cover,
        "clique_cover_bound_formula_r2d_plus1": cover_bound,
        "M_le": cover_bound,
        "seconds": round(time.time() - t0, 2),
    }
    print(json.dumps({k: rec[k] for k in
                      ("d", "n_exact", "M_le", "max_abs_e_exact", "boundE_(b^d-1)/2",
                       "methodA_direct_pairs_checked", "methodB_unordered_pairs_checked",
                       "enumerated_clique_cover_blocks", "seconds")}))
    return rec


def main():
    ds = [int(a) for a in sys.argv[1:]] or [2, 3, 4]
    out = {"script": "scripts/enumerate_small.py", "results": {}}
    for d in ds:
        out["results"][f"d={d}"] = check_d(d)
    p = ROOT / "results" / "small_enumeration.json"
    p.write_text(json.dumps(out, indent=1) + "\n")
    print("WROTE", p)


if __name__ == "__main__":
    main()
