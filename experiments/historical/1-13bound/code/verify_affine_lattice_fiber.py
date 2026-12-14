"""Finite exact checks for the affine-line and grade-projection lemmas."""

from collections.abc import Iterable
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def independence(neighbors: list[int]) -> int:
    @lru_cache(maxsize=None)
    def solve(mask: int) -> int:
        if not mask:
            return 0
        low = mask & -mask
        i = low.bit_length() - 1
        rest = mask ^ low
        return max(solve(rest), 1 + solve(rest & ~neighbors[i]))

    return solve((1 << len(neighbors)) - 1)


def index_conflicts(size: int, edges: Iterable[tuple[int, int]]) -> list[int]:
    neighbors = [0] * size
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    return neighbors


def ap_fragments() -> Iterable[tuple[tuple[int, ...], int]]:
    for step, length in product(range(1, 6), range(1, 8)):
        envelope = tuple(i * step for i in range(length))
        yield envelope, 0
        for hole in range(1, length - 1):
            yield envelope[:hole] + envelope[hole + 1 :], 1


def check_lines() -> dict[str, int]:
    cases = {"empty": 0, "singleton": 0, "none": 0, "sparse": 0, "aligned": 0}
    fragments = tuple(ap_fragments())
    for (source, source_holes), (base, target_holes) in product(
        fragments, (*fragments, ((), 0))
    ):
        if len(source) <= 1:
            continue
        eta = max(source_holes, target_holes)
        source_step = (source[-1] - source[0]) // (len(source) + source_holes - 1)
        for offset in range(-4, 9):
            target = tuple(x + offset for x in base)
            twice_target = {2 * x for x in target}
            edges = (
                (i, j)
                for i, j in combinations(range(len(source)), 2)
                if source[i] + source[j] in twice_target
            )
            k = independence(index_conflicts(len(source), edges))
            if not target:
                assert len(source) <= k
                cases["empty"] += 1
                continue
            if len(target) == 1:
                assert len(source) <= 2 * k
                cases["singleton"] += 1
                continue
            target_step = (target[-1] - target[0]) // (
                len(target) + target_holes - 1
            )
            period = 2 * target_step // gcd(source_step, 2 * target_step)
            residues = [
                s
                for s in range(period)
                if (s * source_step - 2 * offset) % (2 * target_step) == 0
            ]
            assert len(residues) <= 1
            if not residues:
                assert k == len(source)
                cases["none"] += 1
            elif period == 1 or (period == 2 and residues[0] == 0):
                assert len(source) <= len(target) + 2 * k + eta
                cases["aligned"] += 1
            else:
                assert len(source) <= 4 * k + 4 * eta
                cases["sparse"] += 1
    return cases


def check_grades() -> tuple[int, int]:
    grades = (1, 2, 3, 4)
    choices = ((-1, 0, 1), (0, 2), (1, 2), (0, 1, 3))
    height_set = set(grades)
    grade_graph = index_conflicts(
        len(grades),
        (
            (i, j)
            for i, j in combinations(range(len(grades)), 2)
            if grades[i] + grades[j] in height_set
        ),
    )
    grade_k = independence(grade_graph)
    fixtures = mixed = 0
    for slices in product(choices, repeat=len(grades)):
        fibers = dict(zip(grades, slices))
        host = tuple((t, t * x) for t, xs in fibers.items() for x in xs)
        lookup = set(host)
        edges = []
        for i, j in combinations(range(len(host)), 2):
            a, x = host[i]
            b, y = host[j]
            edge = (a + b, x + y) in lookup
            if a == b:
                assert edge == any(x + y == 2 * a * z for z in fibers.get(2 * a, ()))
            if edge:
                edges.append((i, j))
        assert independence(index_conflicts(len(host), edges)) >= grade_k
        fixtures += 1
        mixed += any(host[i][0] != host[j][0] for i, j in edges)
    return fixtures, mixed


if __name__ == "__main__":
    cases = check_lines()
    print(f"Affine-line tests: {sum(cases.values()):,} ({cases})")
    fixtures, mixed = check_grades()
    print(f"Grade tests: {fixtures:,} ({mixed:,} with cross-grade conflicts)")
