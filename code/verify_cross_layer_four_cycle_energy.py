from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import product


def additive_energy(values: set[int]) -> int:
    pair_counts = Counter(x + y for x in values for y in values)
    return sum(count * count for count in pair_counts.values())


def audit(max_value: int = 8) -> dict[str, int]:
    checked = 0
    balanced_dense_cases = 0

    # Each integer is absent, in the ambient host only, in X, or in Y.
    for labels in product(range(4), repeat=max_value):
        host = {i + 1 for i, label in enumerate(labels) if label != 0}
        x_set = {i + 1 for i, label in enumerate(labels) if label == 2}
        y_set = {i + 1 for i, label in enumerate(labels) if label == 3}
        a, b = len(x_set), len(y_set)
        if not a or not b:
            continue

        neighbors = {
            x: {y for y in y_set if x + y in host}
            for x in x_set
        }
        edge_count = sum(map(len, neighbors.values()))
        witnesses = {x + y for x in x_set for y in y_set if x + y in host}

        rectangles = 0
        for x1 in x_set:
            for x2 in x_set:
                if x1 == x2:
                    continue
                common = neighbors[x1] & neighbors[x2]
                rectangles += len(common) * (len(common) - 1)

        energy = additive_energy(witnesses)
        assert rectangles <= min(a, b) * energy

        if a >= 2 and b >= 2:
            s0 = max(Fraction(0), Fraction(edge_count * edge_count, b) - edge_count)
            lower_rectangles = max(
                Fraction(0),
                s0 * s0 / (a * (a - 1)) - s0,
            )
            assert Fraction(rectangles) >= lower_rectangles
            assert Fraction(energy) >= lower_rectangles / min(a, b)

        if a == b and a >= 2 and edge_count * edge_count >= 4 * a**3:
            # Equivalent to E_+(W) >= (e/m^2)^4 m^3 / 8.
            assert 8 * a**5 * energy >= edge_count**4
            balanced_dense_cases += 1

        checked += 1

    # Force dense realizable examples by adjoining every cross-sum to A.
    for m in range(2, 13):
        x_set = set(range(1, m + 1))
        y_set = set(range(100 * m, 101 * m))
        witnesses = {x + y for x in x_set for y in y_set}
        host = x_set | y_set | witnesses
        edge_count = m * m
        energy = additive_energy(witnesses)
        rectangles = m * (m - 1) * m * (m - 1)
        s0 = max(Fraction(0), Fraction(edge_count * edge_count, m) - edge_count)
        lower_rectangles = max(
            Fraction(0),
            s0 * s0 / (m * (m - 1)) - s0,
        )
        assert rectangles <= m * energy
        assert Fraction(rectangles) >= lower_rectangles
        assert Fraction(energy) >= lower_rectangles / m
        if edge_count * edge_count >= 4 * m**3:
            # Equivalent to the density hypothesis delta >= 2/sqrt(m).
            assert 8 * m**5 * energy >= edge_count**4
            balanced_dense_cases += 1

    return {
        "cross_layer_instances_checked": checked,
        "balanced_dense_corollary_cases_checked": balanced_dense_cases,
        "max_host_value": max_value,
    }


if __name__ == "__main__":
    print(audit())
