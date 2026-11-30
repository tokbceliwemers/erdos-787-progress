from __future__ import annotations

from itertools import combinations


def reflection_error(points: frozenset[int], center: int) -> int:
    reflected = frozenset(center - x for x in points)
    return len(points.symmetric_difference(reflected))


def audit(max_value: int = 8) -> dict[str, int]:
    sets_checked = 0
    threshold_cases_checked = 0
    center_candidates_checked = 0

    for size in range(1, max_value + 1):
        for values in combinations(range(1, max_value + 1), size):
            points = frozenset(values)
            k = len(points)
            # Any center with error at most K/4 has positive overlap, hence
            # is a sum of two points of B and lies in this interval.
            centers = range(2 * min(points), 2 * max(points) + 1)
            errors = {c: reflection_error(points, c) for c in centers}
            center_candidates_checked += len(errors)

            # E/K is the common symmetric-difference tolerance. Taking all
            # admissible centers is the strongest finite check for any C.
            for error_budget in range(k // 4 + 1):
                admissible = sum(error <= error_budget for error in errors.values())
                assert (admissible - 1) * k <= 4 * error_budget * (k - 1), (
                    points,
                    error_budget,
                    admissible,
                )
                threshold_cases_checked += 1
            sets_checked += 1

    return {
        "finite_sets_checked": sets_checked,
        "threshold_cases_checked": threshold_cases_checked,
        "center_candidates_checked": center_candidates_checked,
        "max_point": max_value,
    }


if __name__ == "__main__":
    print(audit())
