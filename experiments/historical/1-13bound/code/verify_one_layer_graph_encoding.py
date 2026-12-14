from __future__ import annotations

from itertools import combinations


Vector = tuple[int, ...]
Edge = tuple[int, int]


def add_vectors(left: Vector, right: Vector) -> Vector:
    return tuple(a + b for a, b in zip(left, right))


def graph_edges(vertices: int) -> tuple[Edge, ...]:
    return tuple(combinations(range(vertices), 2))


def independence_number(vertices: int, edges: set[Edge]) -> int:
    best = 0
    for mask in range(1 << vertices):
        size = mask.bit_count()
        if size <= best:
            continue
        if all(not (mask >> left & 1 and mask >> right & 1)
               for left, right in edges):
            best = size
    return best


def audit(max_vertices: int = 6) -> dict[str, int]:
    graphs_checked = 0
    witness_pair_checks = 0

    for vertices in range(1, max_vertices + 1):
        basis = tuple(
            tuple(int(i == j) for i in range(vertices))
            for j in range(vertices)
        )
        all_edges = graph_edges(vertices)

        for edge_mask in range(1 << len(all_edges)):
            edges = {
                edge for index, edge in enumerate(all_edges)
                if edge_mask >> index & 1
            }
            witnesses = {
                add_vectors(basis[left], basis[right])
                for left, right in edges
            }
            host = set(basis) | witnesses

            assert len(witnesses) == len(edges)
            for index, (left, right) in enumerate(all_edges):
                pair_sum = add_vectors(basis[left], basis[right])
                assert (pair_sum in host) == (edge_mask >> index & 1 == 1)

            for first, second in combinations(witnesses, 2):
                assert add_vectors(first, second) not in host
                witness_pair_checks += 1

            alpha = independence_number(vertices, edges)
            k = max(alpha, len(edges))
            assert vertices <= 2 * k
            assert len(host) == vertices + len(edges) <= 3 * k
            graphs_checked += 1

    return {
        "graphs_checked": graphs_checked,
        "witness_pair_checks": witness_pair_checks,
        "max_vertices": max_vertices,
    }


if __name__ == "__main__":
    print(audit())
