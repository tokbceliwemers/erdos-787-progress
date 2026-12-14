from __future__ import annotations

from itertools import combinations, product


def conflict_graph(host: set[int]) -> dict[int, set[int]]:
    adjacency = {x: set() for x in host}
    values = sorted(host)
    for x, y in combinations(values, 2):
        if x + y in host:
            adjacency[x].add(y)
            adjacency[y].add(x)
    return adjacency


def independent_subsets(
    values: list[int], adjacency: dict[int, set[int]]
) -> list[tuple[int, ...]]:
    result: list[tuple[int, ...]] = []
    for mask in range(1 << len(values)):
        chosen = tuple(values[i] for i in range(len(values)) if mask & (1 << i))
        if all(
            y not in adjacency[x]
            for x, y in combinations(chosen, 2)
        ):
            result.append(chosen)
    return result


def maximum_matching(
    left: tuple[int, ...], right: tuple[int, ...], adjacency: dict[int, set[int]]
) -> list[tuple[int, int]]:
    matched_right: dict[int, int] = {}

    def augment(x: int, seen: set[int]) -> bool:
        for y in right:
            if y not in adjacency[x] or y in seen:
                continue
            seen.add(y)
            if y not in matched_right or augment(matched_right[y], seen):
                matched_right[y] = x
                return True
        return False

    for x in left:
        augment(x, set())
    return [(x, y) for y, x in matched_right.items()]


def dyadic_shell_index(x: int, minimum: int) -> int:
    index = 0
    while x > (1 << (index + 1)) * minimum:
        index += 1
    return index


def independence_number(adjacency: dict[int, set[int]]) -> int:
    values = list(adjacency)
    return max(map(len, independent_subsets(values, adjacency)), default=0)


def audit(max_value: int = 8) -> dict[str, int]:
    host_count = 0
    core_families_checked = 0
    pair_matching_cases = 0
    core_prefix_cases = 0

    for mask in range(1, 1 << max_value):
        host = {x for x in range(1, max_value + 1) if mask & (1 << (x - 1))}
        adjacency = conflict_graph(host)
        k = independence_number(adjacency)
        minimum = min(host)
        shell_of = {x: dyadic_shell_index(x, minimum) for x in host}
        last_shell = max(shell_of.values())
        shells = [
            [x for x in host if shell_of[x] == i]
            for i in range(last_shell + 1)
        ]
        independent_choices = [
            independent_subsets(shell, adjacency) for shell in shells
        ]

        for cores in product(*independent_choices):
            core_families_checked += 1
            sizes = [len(core) for core in cores]

            for j in range(last_shell + 1):
                upper = cores[j]
                palette_region = {
                    z
                    for z in host
                    if shell_of[z] in (j, j + 1)
                }
                mapped_edges: set[tuple[int, int]] = set()
                matching_sum = 0

                for i in range(j):
                    lower = cores[i]
                    matching = maximum_matching(lower, upper, adjacency)
                    matching_sum += len(matching)
                    pair_matching_cases += 1
                    assert len(matching) >= max(
                        0, sizes[i] + sizes[j] - k
                    )

                    for x, y in matching:
                        z = x + y
                        assert z in palette_region
                        mapped = (y, z)
                        assert mapped not in mapped_edges
                        mapped_edges.add(mapped)

                assert matching_sum <= len(upper) * len(palette_region)

                prefix = tuple(x for core in cores[: j + 1] for x in core)
                prefix_size = len(prefix)
                prefix_edges = [
                    (x, y)
                    for x, y in combinations(prefix, 2)
                    if y in adjacency[x]
                ]
                capacity = sum(
                    len(cores[upper_index])
                    * sum(
                        1
                        for z in host
                        if shell_of[z] in (upper_index, upper_index + 1)
                    )
                    for upper_index in range(1, j + 1)
                )
                assert len(prefix_edges) <= capacity
                assert (
                    2 * k * len(prefix_edges)
                    >= prefix_size * (prefix_size - k)
                )

                prefix_pairs: set[tuple[int, int]] = set()
                for x, y in prefix_edges:
                    lower_index, upper_index = sorted(
                        (shell_of[x], shell_of[y])
                    )
                    assert lower_index < upper_index
                    if shell_of[x] == upper_index:
                        x, y = y, x
                    witness_pair = (y, x + y)
                    assert shell_of[x + y] in (upper_index, upper_index + 1)
                    assert witness_pair not in prefix_pairs
                    prefix_pairs.add(witness_pair)

                core_prefix_cases += 1

        host_count += 1

    return {
        "positive_hosts_checked": host_count,
        "independent_core_families_checked": core_families_checked,
        "layer_pair_matching_cases_checked": pair_matching_cases,
        "core_prefix_cases_checked": core_prefix_cases,
        "max_host_value": max_value,
    }


if __name__ == "__main__":
    print(audit())
