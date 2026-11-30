from __future__ import annotations

from math import isqrt, log


def check_dimension(dimension: int) -> tuple[int, int, float]:
    q = 1 << dimension
    radius_sq = q * q
    independence_cap = radius_sq * q
    cube_radius = isqrt(radius_sq // (2 * dimension))
    cube_size = (2 * cube_radius + 1) ** dimension

    assert dimension >= 4
    assert dimension * cube_radius**2 <= radius_sq // 2
    assert cube_size > 2 * independence_cap

    dense_run = radius_sq // 2 + 1
    ratio_lower_bound = dense_run / log(2 * independence_cap)
    return cube_size, dense_run, ratio_lower_bound


for d in range(4, 81):
    check_dimension(d)

cube_size, run, ratio = check_dimension(20)
print(
    {
        "dimensions_checked": "4..80",
        "d20_cube_size_digits": len(str(cube_size)),
        "d20_dense_run_lower_bound": run,
        "d20_run_over_log_2K_lower_bound": ratio,
    }
)
