from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

from verify_freiman_relation_height_bound import (
    coordinate_map,
    core_depth,
    maximum_independent_sets,
    rank,
    relation_rows,
)


def nullspace(
    rows: list[tuple[int, ...]], width: int
) -> list[tuple[Fraction, ...]]:
    matrix = [[Fraction(value) for value in row] for row in rows]
    pivot_columns: list[int] = []
    pivot_row = 0
    for column in range(width):
        pivot = next(
            (row for row in range(pivot_row, len(matrix))
             if matrix[row][column]),
            None,
        )
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        scale = matrix[pivot_row][column]
        matrix[pivot_row] = [value / scale for value in matrix[pivot_row]]
        for row in range(len(matrix)):
            if row == pivot_row or not matrix[row][column]:
                continue
            factor = matrix[row][column]
            matrix[row] = [
                value - factor * pivot_value
                for value, pivot_value in zip(matrix[row], matrix[pivot_row])
            ]
        pivot_columns.append(column)
        pivot_row += 1
        if pivot_row == len(matrix):
            break

    free_columns = [column for column in range(width) if column not in pivot_columns]
    basis = []
    for free in free_columns:
        vector = [Fraction(0)] * width
        vector[free] = Fraction(1)
        for row, pivot_column in enumerate(pivot_columns):
            vector[pivot_column] = -matrix[row][free]
        basis.append(tuple(vector))
    return basis


def primitive_oriented(vector: tuple[Fraction, ...]) -> tuple[int, ...]:
    denominator = 1
    for value in vector:
        denominator = lcm(denominator, value.denominator)
    integers = [int(value * denominator) for value in vector]
    divisor = 0
    for value in integers:
        divisor = gcd(divisor, abs(value))
    assert divisor > 0
    return tuple(value // divisor for value in integers)


def basis_from_independent_set(
    host: tuple[int, ...], relations: list[list[int]], independent_set: tuple[int, ...]
) -> list[int]:
    current = list(relations)
    current_rank = rank(current, len(host))
    basis = []
    for value in independent_set:
        row = [int(i == host.index(value)) for i in range(len(host))]
        candidate_rank = rank(current + [row], len(host))
        if candidate_rank > current_rank:
            basis.append(value)
            current.append(row)
            current_rank = candidate_rank
    return basis


def extreme_rays(
    host: tuple[int, ...], model: list[tuple[int, ...]],
    independent_set: tuple[int, ...], rank_value: int,
) -> list[tuple[int, ...]]:
    rows = [model[host.index(value)] for value in independent_set]
    rays: set[tuple[int, ...]] = set()
    for active in combinations(rows, rank_value - 1):
        kernel = nullspace(list(active), rank_value)
        if len(kernel) != 1:
            continue
        vector = kernel[0]
        values = [
            sum(coefficient * coordinate
                for coefficient, coordinate in zip(vector, row))
            for row in rows
        ]
        if all(value >= 0 for value in values) and any(values):
            rays.add(primitive_oriented(vector))
        elif all(value <= 0 for value in values) and any(values):
            rays.add(primitive_oriented(tuple(-value for value in vector)))
    return sorted(rays)


def integer_coordinate(
    values: list[Fraction]
) -> list[int]:
    denominator = 1
    for value in values:
        denominator = lcm(denominator, value.denominator)
    integers = [int(value * denominator) for value in values]
    divisor = 0
    for value in integers:
        divisor = gcd(divisor, abs(value))
    assert divisor > 0
    return [value // divisor for value in integers]


def cone_coordinate_model(
    host: tuple[int, ...], relations: list[list[int]], independent_set: tuple[int, ...],
    relation_rank: int,
) -> tuple[list[list[int]], int, int]:
    k = len(independent_set)
    r = len(host) - relation_rank
    if r < 2:
        return [], 0, 0

    basis = basis_from_independent_set(host, relations, independent_set)
    assert len(basis) == r
    base_model = coordinate_map(host, relations, independent_set, r)
    rays = extreme_rays(host, base_model, independent_set, r)
    assert rank([list(ray) for ray in rays], r) == r

    selected: list[tuple[int, ...]] = []
    current_rank = 0
    for ray in rays:
        candidate_rank = rank([list(row) for row in selected + [ray]], r)
        if candidate_rank > current_rank:
            selected.append(ray)
            current_rank = candidate_rank
            if current_rank == r:
                break
    assert len(selected) == r

    projected_values: list[list[Fraction]] = []
    for ray in selected:
        projected_values.append([
            sum(Fraction(coefficient) * coordinate
                for coefficient, coordinate in zip(ray, point))
            for point in base_model
        ])

    cone_model = [[0] * r for _ in host]
    for coordinate, values in enumerate(projected_values):
        integers = integer_coordinate(values)
        for index, value in enumerate(integers):
            cone_model[index][coordinate] = value

    assert len({tuple(row) for row in cone_model}) == len(host)
    support_bound = k - r + 1
    for coordinate in range(r):
        values_on_independent_set = [
            cone_model[host.index(value)][coordinate] for value in independent_set
        ]
        assert all(value >= 0 for value in values_on_independent_set)
        assert sum(value != 0 for value in values_on_independent_set) <= support_bound
        assert 0 in values_on_independent_set
        assert any(value > 0 for value in values_on_independent_set)

    for x, y in combinations(host, 2):
        z = x + y
        if z not in host:
            continue
        ix, iy, iz = host.index(x), host.index(y), host.index(z)
        assert tuple(a + b for a, b in zip(cone_model[ix], cone_model[iy])) == tuple(
            cone_model[iz]
        )

    depths = []
    for coordinate in range(r):
        depth, core = core_depth([row[coordinate] for row in cone_model])
        assert set(core) == {0}
        depths.append(depth)
    k = len(independent_set)
    assert len(host) <= 1 + 8 * sum(k**depth for depth in depths)
    return cone_model, max(depths, default=0), max(
        (sum(value != 0 for value in [
            cone_model[host.index(b)][coordinate] for b in independent_set
        ]) for coordinate in range(r)),
        default=0,
    )


def main() -> None:
    hosts_checked = 0
    maximum_sets_checked = 0
    maximum_depth = 0
    maximum_support = 0
    maximum_rank = 0
    for mask in range(1, 1 << 8):
        host = tuple(value for value in range(1, 9) if (mask >> (value - 1)) & 1)
        relations = relation_rows(host)
        relation_rank = rank(relations, len(host))
        quotient_rank = len(host) - relation_rank
        k, max_sets = maximum_independent_sets(host)
        assert quotient_rank <= k
        for independent_set in max_sets:
            if quotient_rank < 2:
                continue
            _, depth, support = cone_coordinate_model(
                host, relations, independent_set, relation_rank
            )
            maximum_depth = max(maximum_depth, depth)
            maximum_support = max(maximum_support, support)
            maximum_rank = max(maximum_rank, quotient_rank)
            maximum_sets_checked += 1
        hosts_checked += 1
    print({
        "hosts": hosts_checked,
        "maximum_sets_with_rank_at_least_two": maximum_sets_checked,
        "maximum_relation_rank": maximum_rank,
        "maximum_coordinate_core_depth": maximum_depth,
        "maximum_extreme_ray_support": maximum_support,
    })


if __name__ == "__main__":
    main()
