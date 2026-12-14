from __future__ import annotations

from itertools import combinations, product


def all_independent_sets(host: frozenset[int]) -> tuple[frozenset[int], ...]:
    values = tuple(host)
    result = []
    for mask in range(1 << len(values)):
        chosen = frozenset(values[i] for i in range(len(values)) if mask >> i & 1)
        if all(x + y not in host for x, y in combinations(chosen, 2)):
            result.append(chosen)
    return tuple(result)


def maximum_independent_sets(host: frozenset[int]) -> tuple[frozenset[int], ...]:
    independent = all_independent_sets(host)
    alpha = max(map(len, independent), default=0)
    return tuple(chosen for chosen in independent if len(chosen) == alpha)


def relation_components(
    host: frozenset[int], removed: frozenset[int]
) -> list[frozenset[int]]:
    remaining = host - removed
    parent = {x: x for x in remaining}

    def find(x: int) -> int:
        if parent[x] != x:
            parent[x] = find(parent[x])
        return parent[x]

    def union(x: int, y: int) -> None:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[ry] = rx

    for x, y in combinations(remaining, 2):
        z = x + y
        if z in remaining:
            union(x, y)
            union(x, z)
            union(y, z)

    groups: dict[int, set[int]] = {}
    for x in remaining:
        groups.setdefault(find(x), set()).add(x)
    return [frozenset(group) for group in groups.values()]


def rho(palette_size: int) -> int:
    return max(1, (palette_size + 3) // 2)


def audit(max_value: int = 8) -> dict[str, int]:
    hosts_checked = 0
    separators_checked = 0
    maximum_families_checked = 0
    edge_bound_cases_checked = 0
    caro_wei_cases_checked = 0
    triangle_cases_checked = 0
    one_witness_cases_checked = 0

    for host_mask in range(1 << max_value):
        host = frozenset(i + 1 for i in range(max_value) if host_mask >> i & 1)
        if not host:
            continue
        alpha_host = len(maximum_independent_sets(host)[0])
        values = tuple(host)

        for separator_mask in range(1 << len(host)):
            separator = frozenset(
                values[i] for i in range(len(values)) if separator_mask >> i & 1
            )
            components = relation_components(host, separator)
            maximum_sets = [maximum_independent_sets(c) for c in components]
            component_budget = sum(len(family[0]) for family in maximum_sets)
            best_palette_size = None

            choices = product(*maximum_sets) if maximum_sets else [()]
            for family in choices:
                maximum_families_checked += 1
                union = frozenset().union(*family) if family else frozenset()
                conflict_edges = [
                    (x, y, x + y)
                    for x, y in combinations(union, 2)
                    if x + y in host
                ]
                assert all(witness in separator for _, _, witness in conflict_edges)
                palette = {
                    witness for _, _, witness in conflict_edges
                }
                edge_count = len(conflict_edges)
                adjacency = {x: set() for x in union}
                for x, y, _ in conflict_edges:
                    adjacency[x].add(y)
                    adjacency[y].add(x)
                triangle_count = sum(
                    1
                    for x, y, z in combinations(union, 3)
                    if y in adjacency[x]
                    and z in adjacency[x]
                    and z in adjacency[y]
                )
                assert all(len(neighbors) <= len(palette) for neighbors in adjacency.values())
                assert 6 * triangle_count <= len(palette) ** 3
                triangle_cases_checked += 1
                if len(palette) == 1:
                    witness = next(iter(palette))
                    unmatched = len(union) - 2 * edge_count
                    assert unmatched <= 2 * alpha_host - len(union)
                    reflected = frozenset(witness - x for x in union)
                    assert len(union.symmetric_difference(reflected)) <= 2 * unmatched
                    one_witness_cases_checked += 1
                best_palette_size = min(
                    best_palette_size if best_palette_size is not None else len(palette),
                    len(palette),
                )

                # Every conflict between these component cores is colored by
                # its actual witness in the separator.
                assert component_budget <= rho(len(palette)) * alpha_host, (
                    host,
                    separator,
                    family,
                    palette,
                    component_budget,
                    alpha_host,
                )
                assert component_budget <= alpha_host + edge_count
                edge_bound_cases_checked += 1
                assert component_budget**2 <= alpha_host * (
                    component_budget + 2 * edge_count
                )
                caro_wei_cases_checked += 1

            # Check the sharper minimum-palette version and the total child
            # budget used by the recursive criterion.
            assert best_palette_size is not None
            assert component_budget <= rho(best_palette_size) * alpha_host
            child_budget = component_budget + len(separator)
            assert child_budget <= rho(best_palette_size) * alpha_host + len(separator)

            beta = rho(best_palette_size) + len(separator) / alpha_host
            assert beta * alpha_host >= child_budget
            separators_checked += 1
        hosts_checked += 1

    return {
        "positive_hosts_checked": hosts_checked,
        "host_separator_pairs_checked": separators_checked,
        "maximum_core_families_checked": maximum_families_checked,
        "edge_bound_cases_checked": edge_bound_cases_checked,
        "caro_wei_cases_checked": caro_wei_cases_checked,
        "triangle_cases_checked": triangle_cases_checked,
        "one_witness_cases_checked": one_witness_cases_checked,
        "max_host_value": max_value,
    }


if __name__ == "__main__":
    print(audit())
