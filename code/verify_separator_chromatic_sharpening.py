from __future__ import annotations

from itertools import combinations


def independence_number(host: frozenset[int]) -> int:
    values = tuple(host)
    edges = [
        (i, j)
        for i, x in enumerate(values)
        for j in range(i + 1, len(values))
        if x + values[j] in host
    ]
    best = 0
    for mask in range(1 << len(values)):
        size = mask.bit_count()
        if size <= best:
            continue
        if all(not (mask >> i & 1 and mask >> j & 1) for i, j in edges):
            best = size
    return best


def relation_components(
    host: frozenset[int], removed: frozenset[int]
) -> list[frozenset[int]]:
    remaining = host - removed
    parent = {x: x for x in remaining}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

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


def palette_chromatic_bound(size: int) -> int:
    return max(1, (size + 3) // 2)


checked = 0
for ambient_mask in range(1 << 8):
    host = frozenset(i + 1 for i in range(8) if ambient_mask >> i & 1)
    ordered = tuple(host)
    for separator_mask in range(1 << len(host)):
        removed = frozenset(
            ordered[i] for i in range(len(ordered)) if separator_mask >> i & 1
        )
        components = relation_components(host, removed)
        left = sum(independence_number(component) for component in components)
        alpha_host = independence_number(host)
        right = palette_chromatic_bound(len(removed)) * alpha_host
        assert left <= right, (host, removed, components, left, right)
        checked += 1

print({"hosts_and_separators_checked": checked, "max_host_size": 8})
