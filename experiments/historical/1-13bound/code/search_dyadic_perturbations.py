"""Exact small-instance search around dyadic lattice-ball constructions."""

import argparse
from functools import lru_cache
from itertools import combinations
import json
from math import isqrt, log, sqrt
from pathlib import Path
import random


@lru_cache(maxsize=None)
def ball(d: int, s: int, lattice: str) -> tuple[tuple[int, ...], ...]:
    if d == 0:
        return () if lattice == "odd" else ((),)
    result = []
    for x in range(-isqrt(s), isqrt(s) + 1):
        tail = lattice
        if lattice != "Z" and x % 2:
            tail = "odd" if lattice == "even" else "even"
        result.extend((x,) + v for v in ball(d - 1, s - x * x, tail))
    return tuple(result)


def encode(points: frozenset[tuple[int, ...]]) -> tuple[int, tuple[int, ...]]:
    # A nonzero coefficient of highest index dominates all lower coefficients
    # in x-y and x+y-z when the base exceeds 3 times the coordinate bound.
    base = 3 * max(abs(x) for p in points for x in p) + 2
    weights = [base**i for i in range(len(next(iter(points))))]
    return base, tuple(sorted(sum(x * w for x, w in zip(p, weights)) for p in points))


def exact_alpha(xs: tuple[int, ...], node_limit: int = 0) -> tuple[int, bool, int]:
    """Return a witnessed lower bound, whether it is exact, and nodes visited."""
    n = len(xs)
    host = set(xs)
    rows = [0] * n  # Adjacency in the complement of the conflict graph.
    for i, x in enumerate(xs):
        for j in range(i + 1, n):
            if x + xs[j] not in host:
                rows[i] |= 1 << j
                rows[j] |= 1 << i

    order = sorted(range(n), key=lambda i: (-rows[i].bit_count(), i))
    position = [0] * n
    for j, i in enumerate(order):
        position[i] = 1 << j
    adj = []
    for i in order:
        mask = rows[i]
        row = 0
        while mask:
            b = mask & -mask
            row |= position[b.bit_length() - 1]
            mask ^= b
        adj.append(row)

    all_vertices = (1 << n) - 1
    best = nodes = 0
    # Start with valid cliques to tighten the first coloring bounds.
    for start in range(n):
        mask, size = adj[start], 1
        while mask:
            b = mask & -mask
            mask &= adj[b.bit_length() - 1]
            size += 1
        best = max(best, size)

    def expand(mask: int, size: int) -> bool:
        nonlocal best, nodes
        if node_limit and nodes >= node_limit:
            return False
        nodes += 1
        vertices = []
        upper = []
        uncolored, color = mask, 0
        while uncolored:
            available = uncolored
            color += 1
            while available:
                b = available & -available
                row = adj[b.bit_length() - 1]
                vertices.append((b, row))
                upper.append(color)
                uncolored ^= b
                available &= ~b & ~row

        for (b, row), color in zip(reversed(vertices), reversed(upper)):
            if size + color <= best:
                return True
            common = mask & row
            if common:
                if not expand(common, size + 1):
                    return False
            else:
                best = max(best, size + 1)
            mask ^= b
        return True

    complete = expand(all_vertices, 0)
    return best, complete, nodes


def variants(layers: list[frozenset[tuple[int, ...]]], lattice: str):
    full = frozenset().union(*layers)
    orbits = {}
    for p in sorted(full):
        key = tuple(sorted(map(abs, p)))
        orbits.setdefault(key, []).append(p)
    # Signed coordinate permutations preserve the full host; one point and
    # one antipodal pair per orbit represent all such deletions.
    for key, orbit in sorted(orbits.items()):
        p = orbit[0]
        yield f"delete-point:{p}", full.difference([p])
        yield f"delete-pair:{p}", full.difference([p, tuple(-x for x in p)])
        yield f"delete-orbit:{key}", full.difference(orbit)

    d = len(next(iter(full)))
    shifts = [(2,) + (0,) * (d - 1), (1, 1) + (0,) * (d - 2)]
    if lattice == "Z":
        shifts.insert(0, (1,) + (0,) * (d - 1))
    for i, layer in enumerate(layers):
        rest = frozenset().union(*layers[:i], *layers[i + 1 :])
        for shift in shifts:
            offset = tuple(a * (1 << i) for a in shift)
            translated = {tuple(x + a for x, a in zip(p, offset)) for p in layer}
            yield f"shift-layer:{i}:{shift}", rest | translated


def structured_variants(layers: list[frozenset[tuple[int, ...]]], lattice: str):
    """Apply positive-density cuts to one layer or periodically across layers."""
    d = len(next(iter(layers[0])))
    widths = range(1, d + 1 if lattice == "Z" else (d // 2) + 1)
    tests = [
        (f"parity-{width}-{parity}",
         lambda v, w=width, p=parity: sum(v[:w]) % 2 == p)
        for width in widths for parity in (0, 1)
    ]
    tests += [
        ("half-space", lambda v: v[0] >= 0),
        ("central-slice", lambda v: v[0] == 0),
        ("noncentral-slices", lambda v: v[0] != 0),
    ]
    for name, keep in tests:
        cuts = [frozenset(p for p in layer if keep(tuple(x // (1 << i) for x in p)))
                for i, layer in enumerate(layers)]
        for fixed in range(len(layers)):
            yield f"cut-one:{name}:{fixed}", frozenset().union(
                *layers[:fixed], cuts[fixed], *layers[fixed + 1 :])
        for period in (1, 2, 3):
            for phase in range(period):
                yield f"cut-periodic:{name}:{period}:{phase}", frozenset().union(
                    *(cuts[i] if i % period == phase else layer for i, layer in enumerate(layers)))


def brute_alpha(xs: tuple[int, ...]) -> int:
    host = set(xs)
    for k in range(len(xs), -1, -1):
        if any(all(x + y not in host for x, y in combinations(b, 2)) for b in combinations(xs, k)):
            return k
    raise AssertionError("empty subset was not considered")


def self_test() -> None:
    rng = random.Random(787)
    for n in range(1, 11):
        for _ in range(30):
            xs = tuple(sorted(rng.sample(range(-12, 13), n)))
            k, complete, _ = exact_alpha(xs)
            assert complete and k == brute_alpha(xs), xs
    pts = frozenset(ball(3, 3, "Z"))
    base, _ = encode(pts)
    values = {p: sum(x * base**i for i, x in enumerate(p)) for p in pts}
    encoded = set(values.values())
    assert len(encoded) == len(pts)
    for p, q in combinations(pts, 2):
        assert (values[p] + values[q] in encoded) == (tuple(x + y for x, y in zip(p, q)) in pts)
    assert len(ball(4, 2, "even")) == 25
    assert exact_alpha(tuple(range(-3, 4)))[:2] == (2, True)
    xs = tuple(range(-7, 7))
    k, complete, _ = exact_alpha(xs, node_limit=1)
    assert k <= brute_alpha(xs) and (not complete or k == brute_alpha(xs))
    print("self-test passed")


def make_layers(d: int, lattice: str, depth: int) -> list[frozenset[tuple[int, ...]]]:
    step = 1 if lattice == "Z" else 2
    return [
        frozenset(tuple(x * (1 << i) for x in p)
                  for p in ball(d, step * (depth - i), "Z" if lattice == "Z" else "even"))
        for i in range(depth)
    ]


def sat_test() -> None:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    two = make_layers(4, "Z", 2)
    three = make_layers(4, "Z", 3)
    cases = [
        ("depth-2 control", frozenset().union(*two), 41, 11),
        ("orbit deletion", dict(variants(two, "Z"))["delete-orbit:(0, 0, 0, 2)"], 33, 7),
        ("depth-3 control", frozenset().union(*three), 105, 21),
        ("periodic cut", dict(structured_variants(three, "Z"))["cut-periodic:parity-2-0:2:0"], 65, 13),
    ]
    for name, host, n, k in cases:
        points = sorted(host)
        assert len(points) == n, name
        # Check vector sums directly, independently of the search's encoding.
        conflicts = [[-i - 1, -j - 1] for i, j in combinations(range(n), 2)
                     if tuple(x + y for x, y in zip(points[i], points[j])) in host]
        for size in (k, k + 1):
            counts = CardEnc.atleast(list(range(1, n + 1)), bound=size, encoding=EncType.totalizer)
            with Solver(name="cadical195", bootstrap_with=conflicts + counts.clauses) as solver:
                assert solver.solve() == (size == k), (name, size)
        print(f"SAT-checked {name}: n={n} k={k}")


def search(args: argparse.Namespace) -> list[dict]:
    records = []
    for d in sorted(set(args.dimension)):
        for lattice in ("Z", "D"):
            for depth in range(1, args.max_layers + 1):
                layers = make_layers(d, lattice, depth)
                full = frozenset().union(*layers)
                if len(full) > args.max_points:
                    break  # The baseline sets grow by inclusion with depth.
                if len(full) < 8:
                    continue

                seen = set()
                group = []
                perturbations = structured_variants if args.structured else variants
                for move, points in [("full", full), *perturbations(layers, lattice)]:
                    if points in seen or not max(8, (len(full) + 1) // 2) <= len(points) <= args.max_points:
                        continue
                    seen.add(points)
                    base, xs = encode(points)
                    k, exact, nodes = exact_alpha(xs, args.node_limit)
                    group.append({"dimension": d, "lattice": lattice, "depth": depth, "move": move,
                                  "n": len(xs), "k": k, "exact": exact, "nodes": nodes,
                                  "score": log(k) / sqrt(log(len(xs))) if exact else None,
                                  "radix": base, "host": xs})
                records.extend(group)
                baseline = group[0]
                exact = [r for r in group if r["exact"]]
                best = min(exact, key=lambda r: (r["score"], -r["n"])) if exact else None
                desc = (f'{best["n"]}/{best["k"]} {best["score"]:.6f} {best["move"]}'
                        if best else "none")
                base_k = str(baseline["k"]) if baseline["exact"] else f'>={baseline["k"]}'
                print(f"{lattice}{d} depth={depth:2}: full={baseline['n']}/{base_k}, "
                      f"exact={len(exact)}/{len(group)}, lowest score={desc}", flush=True)
    return records


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimension", nargs="+", type=int, default=[2, 3, 4, 5])
    parser.add_argument("--max-layers", type=int, default=10)
    parser.add_argument("--max-points", type=int, default=160)
    parser.add_argument("--node-limit", type=int, default=10_000, help="0 means no node limit")
    parser.add_argument("--json", type=Path)
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument("--self-test", action="store_true")
    checks.add_argument("--sat-test", action="store_true", help="verify the highlighted examples with python-sat")
    parser.add_argument("--structured", action="store_true", help="test layer cuts instead of local perturbations")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.sat_test:
        sat_test()
        return
    if min(args.dimension) < 2 or args.max_layers < 1 or args.max_points < 8 or args.node_limit < 0:
        parser.error("require dimension >= 2, max-layers >= 1, max-points >= 8, node-limit >= 0")
    records = search(args)
    if args.json:
        args.json.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
