from __future__ import annotations

from itertools import product
import random


def core_size(interval: tuple[int, int], depth: int) -> int:
    lo, hi = interval
    radius = max(abs(lo), abs(hi))
    t = radius // (1 << depth)
    return max(0, min(hi, t) - max(lo, -t) + 1)


def core_steps(interval: tuple[int, int]) -> int:
    depth = 0
    while core_size(interval, depth) > 1:
        depth += 1
    assert depth > 0
    return depth


def crude_radius_steps(interval: tuple[int, int]) -> int:
    return max(abs(interval[0]), abs(interval[1])).bit_length()


def verify_box(intervals: tuple[tuple[int, int], ...], source_size: int) -> int:
    lengths = [hi - lo + 1 for lo, hi in intervals]
    volume = 1
    for length in lengths:
        volume *= length
    assert 2 <= source_size <= volume

    steps = [core_steps(interval) for interval in intervals]
    max_depth = max(steps)

    # Exact one-coordinate 3/4 contraction through the first core of size <= 1.
    for interval, length, r in zip(intervals, lengths, steps):
        for depth in range(1, r + 1):
            retained = core_size(interval, depth)
            assert (4**depth) * retained <= (3**depth) * length

    # h is the least integer with (3/4)^h <= source_size/(2*volume).
    h = 0
    while 2 * volume * (3**h) > source_size * (4**h):
        h += 1

    depth = None
    for candidate in range(1, max_depth + 1):
        if sum(min(candidate, r) for r in steps) >= h:
            depth = candidate
            break
    if depth is None:
        depth = max_depth

    retained = 1
    for interval in intervals:
        retained *= core_size(interval, depth)
    assert 2 * retained <= source_size, {
        "intervals": intervals,
        "source_size": source_size,
        "volume": volume,
        "h": h,
        "depth": depth,
        "retained": retained,
        "core_steps": steps,
    }

    # The balanced-core corollary uses ceil(h/d) as its depth.
    balanced_depth = (h + len(intervals) - 1) // len(intervals)
    if all(r >= balanced_depth for r in steps):
        assert sum(min(balanced_depth, r) for r in steps) >= h
        assert depth <= balanced_depth
    return depth


def exhaustive_small_boxes() -> tuple[int, int]:
    intervals = [
        (lo, hi)
        for lo in range(-3, 4)
        for hi in range(lo + 1, 4)
        if max(abs(lo), abs(hi)) > 0
    ]
    boxes_checked = 0
    sizes_checked = 0
    for dimension in (1, 2, 3):
        for box in product(intervals, repeat=dimension):
            volume = 1
            for lo, hi in box:
                volume *= hi - lo + 1
            boxes_checked += 1
            for source_size in range(2, volume + 1):
                verify_box(box, source_size)
                sizes_checked += 1
    return boxes_checked, sizes_checked


def sampled_wide_boxes() -> tuple[int, int]:
    rng = random.Random(787)
    boxes_checked = 0
    sizes_checked = 0
    for _ in range(20_000):
        dimension = rng.randint(1, 5)
        box = []
        volume = 1
        for _ in range(dimension):
            lo = rng.randint(-128, 127)
            hi = rng.randint(lo + 1, 128)
            if lo == 0 and hi == 1:
                hi = 2
            interval = (lo, hi)
            box.append(interval)
            volume *= hi - lo + 1
        source_size = rng.randint(2, volume)
        verify_box(tuple(box), source_size)
        boxes_checked += 1
        sizes_checked += 1
    return boxes_checked, sizes_checked


def verify_singleton_core_peeling() -> int:
    checks = 0
    for lo in range(-32, 33):
        for hi in range(lo + 1, 33):
            radius = max(abs(lo), abs(hi))
            interval = (lo, hi)
            tau = core_steps(interval)
            central = [
                x for x in range(lo, hi + 1)
                if (1 << tau) * abs(x) <= radius
            ]
            if len(central) > 1:
                raise AssertionError((interval, tau, central))
            if not central:
                for x in range(lo, hi + 1):
                    assert any(
                        (1 << (j + 1)) * abs(x) > radius
                        and (1 << j) * abs(x) <= radius
                        for j in range(tau)
                    )
            elif central[0] == 0:
                assert radius < (1 << tau)
                assert hi - lo + 1 < (1 << (tau + 1))
            else:
                center = central[0]
                assert 2 * center != center
                assert not (
                    lo <= 2 * center <= hi
                    and (1 << tau) * abs(2 * center) <= radius
                )

            for j in range(tau):
                for sign in (-1, 1):
                    shell = [
                        x for x in range(lo, hi + 1)
                        if sign * x > 0
                        and (1 << (j + 1)) * abs(x) > radius
                        and (1 << j) * abs(x) <= radius
                    ]
                    for x in shell:
                        for y in shell:
                            witness = x + y
                            if j == 0:
                                assert not lo <= witness <= hi
                            elif lo <= witness <= hi:
                                assert sign * witness > 0
                                assert (1 << j) * abs(witness) > radius
                                assert (1 << (j - 1)) * abs(witness) <= radius
            checks += 1
    return checks


if __name__ == "__main__":
    off_center = (1_000, 1_100)
    assert core_steps(off_center) == 1
    assert core_steps(off_center) < crude_radius_steps(off_center)
    small = exhaustive_small_boxes()
    wide = sampled_wide_boxes()
    singleton_cores = verify_singleton_core_peeling()
    print(
        {
            "exhaustive_boxes": small[0],
            "exhaustive_source_sizes": small[1],
            "sampled_wide_boxes": wide[0],
            "sampled_wide_source_sizes": wide[1],
            "off_center_core_steps": core_steps(off_center),
            "off_center_crude_radius_steps": crude_radius_steps(off_center),
            "singleton_core_peeling_intervals": singleton_cores,
        }
    )
