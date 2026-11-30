from __future__ import annotations

from fractions import Fraction
from itertools import combinations

from verify_cone_adapted_relation_coordinates import extreme_rays
from verify_freiman_relation_height_bound import (
    coordinate_map,
    maximum_independent_sets,
    rank,
    relation_rows,
    solve_square,
)
from verify_cone_adapted_relation_coordinates import (
    basis_from_independent_set,
    integer_coordinate,
)


def dot(first: tuple[int, ...], second: tuple[int, ...]) -> Fraction:
    return sum((Fraction(a) * b for a, b in zip(first, second)), Fraction(0))


def evaluation_coordinates(
    host: tuple[int, ...], basis: list[int], model: list[tuple[int, ...]]
) -> list[Fraction]:
    matrix = [list(model[host.index(value)]) for value in basis]
    return solve_square(matrix, basis)


def positive_conic_subset(
    rays: list[tuple[int, ...]], evaluation: list[Fraction]
) -> tuple[list[tuple[int, ...]], list[Fraction]]:
    dimension = len(evaluation)
    for size in range(1, dimension + 1):
        for subset in combinations(rays, size):
            if rank([list(ray) for ray in subset], dimension) != size:
                continue
            for coordinates in combinations(range(dimension), size):
                matrix = [
                    [Fraction(ray[coordinate]) for ray in subset]
                    for coordinate in coordinates
                ]
                if rank(matrix, size) != size:
                    continue
                coefficients = solve_square(
                    matrix, [evaluation[coordinate] for coordinate in coordinates]
                )
                if not all(value > 0 for value in coefficients):
                    continue
                if all(
                    sum(coefficients[i] * subset[i][coordinate]
                        for i in range(size)) == evaluation[coordinate]
                    for coordinate in range(dimension)
                ):
                    return list(subset), coefficients
    raise AssertionError("evaluation was not found in the positive extreme-ray cone")


def chosen_witness_paths(
    host: tuple[int, ...], independent_set: tuple[int, ...]
) -> dict[int, list[int]]:
    host_set = set(host)
    independent = set(independent_set)
    parent_step: dict[int, int] = {}
    for value in host:
        if value in independent:
            continue
        choices = [b for b in independent_set if value + b in host_set]
        assert choices
        parent_step[value] = min(choices)

    paths: dict[int, list[int]] = {}
    for value in host:
        current = value
        steps = []
        while current not in independent:
            step = parent_step[current]
            steps.append(step)
            current += step
        paths[value] = steps
    return paths


def ceil_log2(value: int) -> int:
    assert value >= 1
    return (value - 1).bit_length()


def shell_index(value: int, maximum: int) -> int:
    assert 0 < value <= maximum
    index = 0
    while (1 << (index + 1)) * value <= maximum:
        index += 1
    return index


def audit_radial_bound(
    host: tuple[int, ...], independent_set: tuple[int, ...]
) -> tuple[int, int, int, int]:
    relations = relation_rows(host)
    relation_rank = rank(relations, len(host))
    dimension = len(host) - relation_rank
    basis = basis_from_independent_set(host, relations, independent_set)
    assert len(basis) == dimension
    model = coordinate_map(host, relations, independent_set, dimension)
    rays = extreme_rays(host, model, independent_set, dimension)
    assert rank([list(ray) for ray in rays], dimension) == dimension

    evaluation = evaluation_coordinates(host, basis, model)
    selected_rays, coefficients = positive_conic_subset(rays, evaluation)
    assert len(selected_rays) <= dimension
    assert all(value > 0 for value in coefficients)

    # Positive rescaling to primitive integer coordinates preserves the cone.
    projections = []
    for ray in selected_rays:
        raw = [dot(ray, point) for point in model]
        projections.append(integer_coordinate(raw))
    paths = chosen_witness_paths(host, independent_set)
    gamma_bounds = []
    for projection in projections:
        support = [
            b for b in independent_set
            if projection[host.index(b)] > 0
        ]
        assert support
        step_bounds = [1] * len(support)
        for index, value in enumerate(host):
            if projection[index] <= 0:
                continue
            counts = {b: paths[value].count(b) for b in support}
            for support_index, b in enumerate(support):
                step_bounds[support_index] = max(
                    step_bounds[support_index], counts[b]
                )
        support_size = len(support)
        gamma_upper = 4 * (
            support_size * ceil_log2(3 * support_size)
            + sum(ceil_log2(bound) for bound in step_bounds)
        )
        gamma_bounds.append(gamma_upper)
    radial = [max(row) for row in zip(*projections)]
    assert all(value > 0 for value in radial)
    maximum = max(radial)
    independent_radial_maximum = max(radial[host.index(b)] for b in independent_set)
    assert maximum == independent_radial_maximum

    marks = []
    shells = []
    for point in range(len(host)):
        value = radial[point]
        mark = next(i for i, projection in enumerate(projections)
                    if projection[point] == value)
        marks.append(mark)
        shells.append(shell_index(value, maximum))

    counts: dict[tuple[int, int], int] = {}
    levels: list[set[int]] = [set() for _ in selected_rays]
    for index, value in enumerate(radial):
        key = (marks[index], shells[index])
        counts[key] = counts.get(key, 0) + 1
        levels[marks[index]].add(value)

    host_set = set(host)
    for x, y in combinations(host, 2):
        z = x + y
        if z not in host_set:
            continue
        ix, iy, iz = host.index(x), host.index(y), host.index(z)
        if marks[ix] == marks[iy] and shells[ix] == shells[iy]:
            if shells[ix] == 0:
                raise AssertionError("a conflict occurred in the top radial shell")
            assert marks[iz] == marks[ix]
            assert shells[iz] == shells[ix] - 1

    total_profile_bound = 0
    maximum_run = 0
    maximum_levels = 0
    maximum_occupied_shells = 0
    k = len(independent_set)
    for mark, mark_levels in enumerate(levels):
        occupied = sorted(shell for (m, shell), size in counts.items()
                          if m == mark and size)
        if not occupied:
            continue
        maximum_levels = max(maximum_levels, len(mark_levels))
        maximum_occupied_shells = max(maximum_occupied_shells, len(occupied))
        assert len(occupied) <= 2 * gamma_bounds[mark]
        runs: list[list[int]] = []
        for shell in occupied:
            if not runs or shell != runs[-1][-1] + 1:
                runs.append([shell])
            else:
                runs[-1].append(shell)
        longest = max(map(len, runs))
        maximum_run = max(maximum_run, longest)
        total_profile_bound += 4 * k**len(occupied)

        for shell in occupied:
            current = counts[(mark, shell)]
            previous = counts.get((mark, shell - 1), 0)
            if shell == 0:
                assert current <= k
            else:
                assert current <= k * (previous + 1)

    if k == 1:
        assert len(host) == 1
    else:
        assert len(host) <= total_profile_bound
    return len(selected_rays), maximum_run, maximum_levels, maximum_occupied_shells


def main() -> None:
    hosts_checked = 0
    maximum_sets_checked = 0
    maximum_ray_family = 0
    maximum_shell_run = 0
    maximum_positive_levels = 0
    maximum_occupied_shells = 0
    for mask in range(1, 1 << 8):
        host = tuple(value for value in range(1, 9) if (mask >> (value - 1)) & 1)
        k, max_sets = maximum_independent_sets(host)
        for independent_set in max_sets:
            ray_count, run, levels, occupied = audit_radial_bound(host, independent_set)
            maximum_ray_family = max(maximum_ray_family, ray_count)
            maximum_shell_run = max(maximum_shell_run, run)
            maximum_positive_levels = max(maximum_positive_levels, levels)
            maximum_occupied_shells = max(maximum_occupied_shells, occupied)
            maximum_sets_checked += 1
        hosts_checked += 1
    print({
        "hosts": hosts_checked,
        "maximum_independent_sets_checked": maximum_sets_checked,
        "maximum_rays_in_evaluation_decomposition": maximum_ray_family,
        "maximum_consecutive_radial_shell_run": maximum_shell_run,
        "maximum_occupied_radial_shells_per_mark": maximum_occupied_shells,
        "maximum_marked_radial_levels": maximum_positive_levels,
    })


if __name__ == "__main__":
    main()
