from __future__ import annotations

from fractions import Fraction
from math import log


def rho(size: int) -> int:
    return max(1, (size + 3) // 2)


def verify_profile(
    k: int, q: int, length: int, top_mass: int
) -> dict[str, int | float]:
    h = (2 * k - 1).bit_length()  # ceil(log_2(2k))
    masses = [top_mass * q ** (length - i) for i in range(length + 1)]
    maximum = masses[0]
    total = sum(masses)

    assert masses[-1] == top_mass
    for i in range(length):
        current, following = masses[i], masses[i + 1]
        assert current <= k * rho(following)
        if current >= 4 * k * k:
            assert following * k >= current * h

    interval_checks = 0
    prefix = [0]
    for mass in masses:
        prefix.append(prefix[-1] + mass)
    for start in range(length + 1):
        for end in range(start, length + 1):
            block_mass = prefix[end + 1] - prefix[start]
            next_start = start + 1
            next_end = min(end + 2, len(masses))
            next_block_mass = prefix[next_end] - prefix[next_start]
            assert block_mass <= k * rho(next_block_mass)
            interval_checks += 1

    assert total <= k * (2 * maximum + 1)
    cross_layer_ratio = q * length / (8 * k)
    sharpened_cross_cost = (
        Fraction(3 * top_mass, 4)
        + Fraction(q, 4)
        + Fraction(q * (length - 1), 8)
    )
    sharpened_cross_ratio = float(sharpened_cross_cost / k)
    middle_ratio_sum = q * max(0, length - 1)
    linear_gain = q - top_mass + middle_ratio_sum
    if middle_ratio_sum:
        optimal_rate = Fraction(linear_gain, 4 * middle_ratio_sum)
        optimal_rate = max(Fraction(), min(Fraction(1, 2), optimal_rate))
        optimal_cost = (
            top_mass
            + optimal_rate * linear_gain
            - 2 * optimal_rate * optimal_rate * middle_ratio_sum
        )
    else:
        optimal_rate = Fraction(1, 2) if linear_gain >= 0 else Fraction()
        optimal_cost = top_mass + optimal_rate * linear_gain
    palette_linear = length * q - top_mass
    palette_quadratic = max(0, (length - 1) * (q + 1))
    if palette_quadratic:
        palette_rate = Fraction(palette_linear, 2 * palette_quadratic)
        palette_rate = max(Fraction(), min(Fraction(1, 2), palette_rate))
        palette_cost = (
            top_mass
            + palette_rate * palette_linear
            - palette_rate * palette_rate * palette_quadratic
        )
    else:
        palette_rate = (
            Fraction(1, 2) if palette_linear >= 0 else Fraction()
        )
        palette_cost = top_mass + palette_rate * palette_linear
    return {
        "k": k,
        "shell_count": length + 1,
        "q": q,
        "interval_checks": interval_checks,
        "cross_layer_necessary_bound_ratio": cross_layer_ratio,
        "sharpened_cross_layer_bound_ratio": sharpened_cross_ratio,
        "optimized_family_bound_ratio": float(optimal_cost / k),
        "optimized_palette_mass_bound_ratio": float(palette_cost / k),
        "log_total_over_log_k_squared": log(total) / log(k) ** 2,
    }


def verify_local_budget_profile(
    k: int, budget_cap: int, local_lower: float, local_upper: float
) -> dict[str, int | float]:
    length = k // 2
    masses = [8 ** (length - i) for i in range(length + 1)]
    budgets = [min(budget_cap, mass) for mass in masses]
    assert k > 2 * budget_cap
    assert local_upper * budget_cap / log(2 * budget_cap) >= 8
    assert local_lower * log(2 * budget_cap) / budget_cap <= 1 / 8

    dense_shells = 0
    palettes = [masses[i + 1] for i in range(length)]
    for i in range(length):
        if masses[i] >= 4 * k * k:
            assert budgets[i] == budget_cap
            assert masses[i] == 8 * masses[i + 1]
            assert Fraction(palettes[i], masses[i]) == Fraction(1, 8)
            assert Fraction(masses[i], masses[i + 1]) == 8
            dense_shells += 1

    pairwise_capacity = sum(
        max(0, budgets[i] + budgets[j] - k)
        for i in range(length + 1)
        for j in range(i + 1, length + 1)
    )
    assert pairwise_capacity == 0

    prefix_budget = 0
    prefix_capacity = 0
    prefix_checks = 0
    for j, budget in enumerate(budgets):
        prefix_budget += budget
        if j >= 1:
            next_mass = masses[j + 1] if j < length else 0
            prefix_capacity += budget * (masses[j] + next_mass)
        required_edges = (
            Fraction(prefix_budget * (prefix_budget - k), 2 * k)
            if prefix_budget > k
            else Fraction()
        )
        assert required_edges <= prefix_capacity
        prefix_checks += 1

    total = sum(masses)
    assert total <= k * (2 * masses[0] + 1)
    return {
        "k": k,
        "shell_count": length + 1,
        "local_budget_cap": budget_cap,
        "dense_shells_checked": dense_shells,
        "prefix_capacity_checks": prefix_checks,
        "pairwise_capacity": pairwise_capacity,
        "log_total_over_log_k_squared": log(total) / log(k) ** 2,
    }


for parameter in (100, 1_000):
    h = (2 * parameter - 1).bit_length()
    fast_q = parameter // (2 * h)
    fast = verify_profile(parameter, fast_q, parameter, top_mass=parameter)
    if parameter == 1_000:
        assert fast["cross_layer_necessary_bound_ratio"] > 1
        assert fast["sharpened_cross_layer_bound_ratio"] > 1
        assert fast["optimized_family_bound_ratio"] > 1
        assert fast["optimized_palette_mass_bound_ratio"] > 1
    print({"profile": "fast-drop; checked against (C)", **fast})

    moderate = verify_profile(parameter, 8, parameter // 2, top_mass=1)
    assert moderate["cross_layer_necessary_bound_ratio"] < 1
    assert moderate["sharpened_cross_layer_bound_ratio"] < 1
    assert moderate["optimized_family_bound_ratio"] < 1
    assert moderate["optimized_palette_mass_bound_ratio"] < 1
    print({"profile": "moderate-drop; passes (C)", **moderate})

local_budget = verify_local_budget_profile(
    k=1_000, budget_cap=100, local_lower=1, local_upper=1
)
assert local_budget["pairwise_capacity"] == 0
assert local_budget["log_total_over_log_k_squared"] > 1
print({"profile": "moderate-drop with local budgets", **local_budget})
