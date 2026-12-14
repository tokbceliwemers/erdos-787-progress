from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


def rank(rows: list[list[Fraction | int]], width: int) -> int:
    matrix = [[Fraction(value) for value in row] for row in rows]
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
        pivot_row += 1
        if pivot_row == len(matrix):
            break
    return pivot_row


def independent_rows(
    rows: list[list[int]], width: int
) -> list[tuple[list[int], str | int]]:
    selected: list[tuple[list[int], str | int]] = []
    current: list[list[int]] = []
    current_rank = 0
    for row, label in rows:
        candidate_rank = rank(current + [row], width)
        if candidate_rank > current_rank:
            selected.append((row, label))
            current.append(row)
            current_rank = candidate_rank
            if current_rank == width:
                break
    return selected


def solve_square(matrix: list[list[int]], rhs: list[int]) -> list[Fraction]:
    n = len(matrix)
    augmented = [
        [Fraction(value) for value in row] + [Fraction(target)]
        for row, target in zip(matrix, rhs)
    ]
    for column in range(n):
        pivot = next(
            row for row in range(column, n) if augmented[row][column]
        )
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        scale = augmented[column][column]
        augmented[column] = [value / scale for value in augmented[column]]
        for row in range(n):
            if row == column:
                continue
            factor = augmented[row][column]
            if factor:
                augmented[row] = [
                    value - factor * pivot_value
                    for value, pivot_value in zip(augmented[row], augmented[column])
                ]
    return [augmented[row][-1] for row in range(n)]


def maximum_independent_sets(host: tuple[int, ...]) -> tuple[int, list[tuple[int, ...]]]:
    n = len(host)
    conflicts: list[tuple[int, int]] = []
    index = {value: i for i, value in enumerate(host)}
    for i, x in enumerate(host):
        for j in range(i + 1, n):
            y = host[j]
            if x + y in index:
                conflicts.append((i, j))

    best = 0
    winners: list[tuple[int, ...]] = []
    for mask in range(1 << n):
        size = mask.bit_count()
        if size < best:
            continue
        if any((mask >> i) & 1 and (mask >> j) & 1 for i, j in conflicts):
            continue
        chosen = tuple(host[i] for i in range(n) if (mask >> i) & 1)
        if size > best:
            best, winners = size, [chosen]
        else:
            winners.append(chosen)
    return best, winners


def relation_rows(host: tuple[int, ...]) -> list[list[int]]:
    index = {value: i for i, value in enumerate(host)}
    rows = []
    for i, x in enumerate(host):
        for j in range(i + 1, len(host)):
            y = host[j]
            z = x + y
            if z not in index:
                continue
            row = [0] * len(host)
            row[i] += 1
            row[j] += 1
            row[index[z]] -= 1
            rows.append(row)
    return rows


def coordinate_map(
    host: tuple[int, ...], relation_vectors: list[list[int]],
    independent_set: tuple[int, ...], quotient_rank: int,
) -> list[tuple[int, ...]]:
    n = len(host)
    index = {value: i for i, value in enumerate(host)}
    labelled_rows: list[tuple[list[int], str | int]] = [
        (row, "relation") for row in relation_vectors
    ]
    labelled_rows.extend(
        ([int(i == index[value]) for i in range(n)], value)
        for value in independent_set
    )
    selected = independent_rows(labelled_rows, n)
    assert len(selected) == n
    assert sum(label != "relation" for _, label in selected) == quotient_rank

    # The selected vectors are rows; solve their transposed system for each e_a.
    transposed = [
        [selected[column][0][row] for column in range(n)]
        for row in range(n)
    ]
    raw: list[list[Fraction]] = []
    for a in range(n):
        coefficients = solve_square(transposed, [int(a == j) for j in range(n)])
        coords = []
        for column, (_, label) in enumerate(selected):
            if label != "relation":
                coords.append(coefficients[column])
        assert len(coords) == quotient_rank
        raw.append(coords)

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


def core_depth(values: list[int]) -> tuple[int, list[int]]:
    low, high = min(values), max(values)
    radius = max(abs(low), abs(high))
    assert radius > 0
    depth = 0
    while True:
        core = [value for value in values if abs(value) * (1 << depth) <= radius]
        if len(set(core)) <= 1:
            return depth, core
        depth += 1


def audit_host(host: tuple[int, ...]) -> tuple[int, int, int]:
    k, max_sets = maximum_independent_sets(host)
    relations = relation_rows(host)
    rel_rank = rank(relations, len(host))
    quotient_rank = len(host) - rel_rank
    assert 0 <= quotient_rank <= k

    for independent_set in max_sets:
        unit_rows = [
            [int(i == host.index(value)) for i in range(len(host))]
            for value in independent_set
        ]
        assert rank(relations + unit_rows, len(host)) == len(host)

    model = coordinate_map(host, relations, max_sets[0], quotient_rank)
    assert len(set(model)) == len(host)
    for x, y in combinations(host, 2):
        z = x + y
        if z in host:
            ix, iy, iz = host.index(x), host.index(y), host.index(z)
            assert tuple(a + b for a, b in zip(model[ix], model[iy])) == model[iz]

    if quotient_rank >= 2:
        depths = []
        for coordinate in range(quotient_rank):
            values = [point[coordinate] for point in model]
            depth, core = core_depth(values)
            assert 0 in values and any(value != 0 for value in values)
            assert set(core) == {0}
            depths.append(depth)
        assert len(host) <= 1 + 8 * sum(k**depth for depth in depths)
    else:
        assert quotient_rank == 1
        values = [point[0] for point in model]
        assert all(value > 0 for value in values)
        depth, core = core_depth(values)
        assert len(set(core)) <= 1
        assert len(host) <= 13 * k ** (depth + 1)
    return len(host), quotient_rank, k


def main() -> None:
    hosts = 0
    max_sets_checked = 0
    max_rank = 0
    max_depth = 0
    for mask in range(1, 1 << 8):
        host = tuple(value for value in range(1, 9) if (mask >> (value - 1)) & 1)
        size, quotient_rank, k = audit_host(host)
        _, winners = maximum_independent_sets(host)
        hosts += 1
        max_sets_checked += len(winners)
        max_rank = max(max_rank, quotient_rank)
        if quotient_rank:
            model = coordinate_map(host, relation_rows(host), winners[0], quotient_rank)
            max_depth = max(
                max_depth,
                *(core_depth([point[i] for point in model])[0]
                  for i in range(quotient_rank)),
            )
    print({
        "hosts": hosts,
        "maximum_independent_sets_checked": max_sets_checked,
        "maximum_relation_rank": max_rank,
        "maximum_coordinate_core_depth": max_depth,
    })


if __name__ == "__main__":
    main()
