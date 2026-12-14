from __future__ import annotations

from itertools import combinations
from math import isqrt


def build_host(n: int) -> tuple[list[int], set[int], list[int], dict[int, tuple[int, int]]]:
    q = 3
    r = isqrt(n)
    spans = [s for s in range(1, r + 1) if s % q == 1]
    base = q * 2 ** (n + 1) + 1
    offset = 10 * n * base
    top = [offset + i * base + q * 2**i for i in range(n)]

    differences: dict[int, tuple[int, int]] = {}
    for span in spans:
        for i in range(n - span):
            value = top[i + span] - top[i]
            assert value not in differences
            differences[value] = (i, span)

    return top, set(differences), spans, differences


def verify(n: int) -> dict[str, int]:
    top, low, spans, differences = build_host(n)
    host = set(top) | low
    size = len(top)

    expected_edges = {
        tuple(sorted((top[i], low_value)))
        for low_value, (i, _span) in differences.items()
    }
    actual_edges = {
        (x, y)
        for x, y in combinations(sorted(host), 2)
        if x + y in host
    }
    assert actual_edges == expected_edges

    degrees = {
        i: sum(i + span < size for span in spans)
        for i in range(size)
    }
    independence = sum(max(1, degree) for degree in degrees.values())
    assert independence == len(low) + 1

    degree_one = [i for i, degree in degrees.items() if degree == 1]
    maximum_independent_sets: list[set[int]] = []
    for mask in range(1 << len(degree_one)):
        chosen = set(low)
        chosen.add(top[-1])
        for bit, i in enumerate(degree_one):
            if mask & (1 << bit):
                leaf = top[i + 1] - top[i]
                chosen.remove(leaf)
                chosen.add(top[i])
        assert len(chosen) == independence
        assert all(
            not (x in chosen and y in chosen)
            for x, y in actual_edges
        )
        maximum_independent_sets.append(chosen)

    radii = []
    for chosen in maximum_independent_sets:
        distance = {x: 0 for x in chosen}
        for x in sorted(host - chosen, reverse=True):
            successors = [x + b for b in chosen if x + b in host]
            assert successors
            distance[x] = 1 + min(distance[y] for y in successors)
        radii.append(max(distance.values()))

    lower_bound = (n - 4 + isqrt(n) - 1) // isqrt(n)
    assert min(radii) >= lower_bound

    paths = [0] * n
    paths[0] = 1
    for i in range(n):
        for span in spans:
            if i + span < n:
                paths[i + span] += paths[i]
    assert paths[-1] >= 2 ** ((n - 1) // 4)

    return {
        "N": n,
        "r": isqrt(n),
        "host_size": len(host),
        "independence": independence,
        "max_sets_checked": len(maximum_independent_sets),
        "min_path_radius": min(radii),
        "proved_radius_lower_bound": lower_bound,
        "paths_from_bottom_to_top": paths[-1],
    }


if __name__ == "__main__":
    for parameter in (16, 20, 36, 64):
        print(verify(parameter))
