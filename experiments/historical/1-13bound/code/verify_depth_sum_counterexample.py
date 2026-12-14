from __future__ import annotations

from itertools import combinations

A = (1, 2, 3, 4, 5, 7, 10, 11, 12)
A_set = set(A)

edges = {
    (x, y)
    for x, y in combinations(A, 2)
    if x + y in A_set
}

independent_sets: list[frozenset[int]] = []
for mask in range(1 << len(A)):
    chosen = frozenset(A[i] for i in range(len(A)) if mask & (1 << i))
    if all(not (x in chosen and y in chosen) for x, y in edges):
        independent_sets.append(chosen)

alpha = max(map(len, independent_sets))
maximum_sets = {s for s in independent_sets if len(s) == alpha}
expected = {
    frozenset({3, 5, 10, 11, 12}),
    frozenset({4, 5, 10, 11, 12}),
}
assert alpha == 5
assert maximum_sets == expected

depths: dict[frozenset[int], dict[int, int]] = {}
for independent_set in maximum_sets:
    depth: dict[int, int] = {}
    for x in sorted(A, reverse=True):
        if x in independent_set:
            depth[x] = 0
        else:
            parents = [x + b for b in independent_set if x + b in A_set]
            assert parents
            depth[x] = 1 + min(depth[parent] for parent in parents)

    violating_triples = [
        (x, y, x + y)
        for x, y in combinations(A, 2)
        if x + y in A_set
        and depth[x + y] > max(depth[x], depth[y])
    ]
    assert violating_triples
    depths[independent_set] = depth

print({
    'host_size': len(A),
    'conflict_edges': len(edges),
    'independence_number': alpha,
    'maximum_independent_sets': sorted(sorted(s) for s in maximum_sets),
    'depth_violations': {
        tuple(sorted(s)): [
            (x, y, x + y, depths[s][x], depths[s][y], depths[s][x + y])
            for x, y in combinations(A, 2)
            if x + y in A_set
            and depths[s][x + y] > max(depths[s][x], depths[s][y])
        ]
        for s in maximum_sets
    },
})
