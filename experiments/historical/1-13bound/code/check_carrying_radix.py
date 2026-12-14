"""Verify injective small radix projections that add sum conflicts."""

import argparse
from itertools import combinations

from search_dyadic_perturbations import encode, exact_alpha, make_layers


def sat_check(n: int, edges: set[tuple[int, int]], k: int) -> None:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    clauses = [[-i - 1, -j - 1] for i, j in sorted(edges)]
    for size in (k, k + 1):
        counts = CardEnc.atleast(list(range(1, n + 1)), bound=size,
                                 encoding=EncType.totalizer)
        with Solver(name="cadical195", bootstrap_with=clauses + counts.clauses) as solver:
            assert solver.solve() == (size == k), (n, k, size)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sat", action="store_true", help="also verify via python-sat")
    args = parser.parse_args()

    for d, depth, radix, n, k_vector, k_scalar in (
        (3, 4, 6, 77, 15, 13),
        (4, 3, 6, 105, 21, 19),
    ):
        host = frozenset().union(*make_layers(d, "Z", depth))
        points = sorted(host)
        assert len(points) == n
        vector_edges = {
            (i, j) for i, j in combinations(range(n), 2)
            if tuple(x + y for x, y in zip(points[i], points[j])) in host
        }
        values = [sum(x * radix**h for h, x in enumerate(point)) for point in points]
        projected = set(values)
        assert len(projected) == n
        scalar_edges = {
            (i, j) for i, j in combinations(range(n), 2)
            if values[i] + values[j] in projected
        }
        assert vector_edges < scalar_edges
        _, carry_free = encode(host)
        assert exact_alpha(carry_free)[:2] == (k_vector, True)
        assert exact_alpha(tuple(sorted(projected)))[:2] == (k_scalar, True)
        if args.sat:
            sat_check(n, vector_edges, k_vector)
            sat_check(n, scalar_edges, k_scalar)
        print(f"d={d}, depth={depth}, radix={radix}: n={n}, "
              f"+{len(scalar_edges) - len(vector_edges)} conflicts, "
              f"M={k_vector} -> {k_scalar}" + (" (SAT-checked)" if args.sat else ""))


if __name__ == "__main__":
    main()
