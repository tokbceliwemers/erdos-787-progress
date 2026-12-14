from __future__ import annotations

from itertools import combinations, product
from math import isqrt

from verify_path_collision_family import build_host


def maximum_independent_sets(
    vertices: list[int], edges: set[tuple[int, int]]
) -> list[set[int]]:
    best_size = -1
    result: list[set[int]] = []
    for mask in range(1 << len(vertices)):
        chosen = {vertices[i] for i in range(len(vertices)) if mask >> i & 1}
        if any(x in chosen and y in chosen for x, y in edges):
            continue
        if len(chosen) > best_size:
            best_size = len(chosen)
            result = [chosen]
        elif len(chosen) == best_size:
            result.append(chosen)
    return result


def verify(n: int = 49) -> dict[str, int]:
    top, low, spans, differences = build_host(n)
    y_host = set(top) | low
    y0 = top[1] - top[0]

    x_host = {1, 2, 3}
    scale = 2 * max(y_host) + 1
    bridge = scale + y0
    host = {scale * x for x in x_host} | y_host | {bridge}

    expected_edges = {
        tuple(sorted((scale, 2 * scale))),
        *{
            tuple(sorted((top[i], value)))
            for value, (i, _span) in differences.items()
        },
        tuple(sorted((scale, y0))),
    }
    actual_edges = {
        tuple(sorted((x, y)))
        for x, y in combinations(sorted(host), 2)
        if x + y in host
    }
    assert actual_edges == expected_edges

    x_sets = maximum_independent_sets(
        sorted(scale * x for x in x_host),
        {tuple(sorted((scale, 2 * scale)))},
    )

    degrees = {
        i: sum(i + span < n for span in spans)
        for i in range(n)
    }
    degree_one = [i for i, degree in degrees.items() if degree == 1]
    y_sets: list[set[int]] = []
    for mask in range(1 << len(degree_one)):
        chosen = set(low)
        chosen.add(top[-1])
        for bit, i in enumerate(degree_one):
            if mask & (1 << bit):
                chosen.remove(top[i + 1] - top[i])
                chosen.add(top[i])
        y_sets.append(chosen)

    candidates = []
    for x_set, y_set in product(x_sets, y_sets):
        if scale in x_set and y0 in y_set:
            continue
        candidates.append(x_set | y_set | {bridge})
    max_size = max(map(len, candidates))
    maximum_sets = [chosen for chosen in candidates if len(chosen) == max_size]
    assert all(
        not any(x in chosen and y in chosen for x, y in actual_edges)
        for chosen in maximum_sets
    )

    radii = []
    for chosen in maximum_sets:
        distance = {x: 0 for x in chosen}
        for x in sorted(host - chosen, reverse=True):
            successors = [x + b for b in chosen if x + b in host]
            assert successors
            distance[x] = 1 + min(distance[y] for y in successors)
        radii.append(max(distance.values()))

    lower_bound = (n - 4 + isqrt(n) - 1) // isqrt(n)
    assert min(radii) >= lower_bound

    parent = {x: x for x in host}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x: int, y: int) -> None:
        parent[find(x)] = find(y)

    for x, y in combinations(sorted(host), 2):
        z = x + y
        if z in host:
            union(x, y)
            union(x, z)
            union(y, z)
    assert len({find(x) for x in host}) == 1

    return {
        "N": n,
        "host_size": len(host),
        "conflict_edges": len(actual_edges),
        "maximum_sets_checked": len(maximum_sets),
        "minimum_path_radius": min(radii),
        "proved_radius_lower_bound": lower_bound,
        "relation_hypergraph_components": 1,
    }


def verify_multiple_bridges(n: int = 100) -> dict[str, int]:
    top, low, spans, differences = build_host(n)
    y_host = set(top) | low
    x_host = {1, 2, 3, 100}
    anchors = [1, 100]
    leaves = sorted(
        value
        for value, (center, _span) in differences.items()
        if center == 0
    )[: len(anchors)]
    scale = 2 * max(y_host) + 1
    bridges = [scale * anchor + leaf for anchor, leaf in zip(anchors, leaves)]
    host = {scale * x for x in x_host} | y_host | set(bridges)

    x_edges = {tuple(sorted((scale, 2 * scale)))}
    y_edges = {
        tuple(sorted((top[i], value)))
        for value, (i, _span) in differences.items()
    }
    bridge_edges = {
        tuple(sorted((scale * anchor, leaf)))
        for anchor, leaf in zip(anchors, leaves)
    }
    expected_edges = x_edges | y_edges | bridge_edges
    actual_edges = {
        tuple(sorted((x, y)))
        for x, y in combinations(sorted(host), 2)
        if x + y in host
    }
    assert actual_edges == expected_edges

    x_independent_sets = []
    scaled_x = sorted(scale * x for x in x_host)
    for mask in range(1 << len(scaled_x)):
        chosen = {
            scaled_x[i] for i in range(len(scaled_x)) if mask >> i & 1
        }
        if not any(x in chosen and y in chosen for x, y in x_edges):
            x_independent_sets.append(chosen)

    leaves_by_center = {
        i: {
            value
            for value, (center, _span) in differences.items()
            if center == i
        }
        for i in range(n)
    }

    def optimal_y_sets(forbidden: set[int]) -> list[set[int]]:
        star_choices: list[list[set[int]]] = []
        for i in range(n):
            center = top[i]
            star_leaves = leaves_by_center[i]
            if i == 0:
                available = star_leaves - forbidden
                if len(available) > 1:
                    choices = [available]
                elif len(available) == 1:
                    choices = [available, {center}]
                else:
                    choices = [{center}]
            elif len(star_leaves) > 1:
                choices = [star_leaves]
            elif len(star_leaves) == 1:
                choices = [star_leaves, {center}]
            else:
                choices = [{center}]
            star_choices.append(choices)

        return [
            set().union(*parts)
            for parts in product(*star_choices)
        ]

    candidates = []
    for x_set in x_independent_sets:
        forbidden = {
            leaf
            for anchor, leaf in zip(anchors, leaves)
            if scale * anchor in x_set
        }
        for y_set in optimal_y_sets(forbidden):
            candidates.append(x_set | y_set | set(bridges))

    max_size = max(map(len, candidates))
    maximum_sets = [chosen for chosen in candidates if len(chosen) == max_size]
    assert all(
        not any(x in chosen and y in chosen for x, y in actual_edges)
        for chosen in maximum_sets
    )

    radii = []
    for chosen in maximum_sets:
        distance = {x: 0 for x in chosen}
        for x in sorted(host - chosen, reverse=True):
            successors = [x + b for b in chosen if x + b in host]
            assert successors
            distance[x] = 1 + min(distance[y] for y in successors)
        radii.append(max(distance.values()))

    lower_bound = (n - 4 + isqrt(n) - 1) // isqrt(n)
    assert min(radii) >= lower_bound

    parent = {x: x for x in host}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x: int, y: int) -> None:
        parent[find(x)] = find(y)

    for x, y in combinations(sorted(host), 2):
        z = x + y
        if z in host:
            union(x, y)
            union(x, z)
            union(y, z)
    assert len({find(x) for x in host}) == 1

    return {
        "N": n,
        "bridges": len(bridges),
        "host_size": len(host),
        "conflict_edges": len(actual_edges),
        "maximum_sets_checked": len(maximum_sets),
        "minimum_path_radius": min(radii),
        "proved_radius_lower_bound": lower_bound,
        "relation_hypergraph_components": 1,
    }


if __name__ == "__main__":
    print(verify())
    print(verify_multiple_bridges())
