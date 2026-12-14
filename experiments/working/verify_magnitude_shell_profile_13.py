from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product


def independence_number(host: tuple[int, ...]) -> int:
    edges = [
        (i, j)
        for i, x in enumerate(host)
        for j in range(i + 1, len(host))
        if x + host[j] in host
    ]
    best = 0
    for mask in range(1 << len(host)):
        size = mask.bit_count()
        if size <= best:
            continue
        if all(not (mask >> i & 1 and mask >> j & 1) for i, j in edges):
            best = size
    return best


def rho(size: int) -> int:
    return max(1, (size + 3) // 2)


def restricted_caro_bound_holds(
    heavy_pair_weight: Fraction,
    subset_mass: Fraction,
    k: int,
    threshold_fraction: Fraction,
) -> bool:
    rational_gap = (
        heavy_pair_weight - subset_mass**2 / (4 * k) + subset_mass / 2
    )
    radical_coefficient = subset_mass**2 / (4 * k)
    radical_square = 1 - 2 * threshold_fraction
    return (
        rational_gap >= 0
        and rational_gap**2 >= radical_square * radical_coefficient**2
    )


checked = 0
monotone_chains_checked = 0
suffix_profiles_checked = 0
adaptive_palette_profiles_checked = 0
actual_edge_profiles_checked = 0
actual_edge_parameter_cases_checked = 0
largest_edge_refinement = Fraction()
pair_refined_profiles_checked = 0
largest_pair_refinement = Fraction()
vector_parameter_cases_checked = 0
largest_vector_refinement = Fraction()
internal_palette_parameter_cases_checked = 0
largest_internal_palette_refinement = Fraction()
cross_energy_pairs_checked = 0
pair_local_cases_checked = 0
all_shell_subset_cases_checked = 0
largest_all_shell_subset_refinement = Fraction()
normalized_turan_subsets_checked = 0
normalized_dense_pair_subsets_checked = 0
heavy_pair_family_subsets_checked = 0
improved_heavy_bound_subsets_checked = 0
normalized_palette_profiles_checked = 0
caro_wei_profiles_checked = 0
caro_wei_parameter_cases_checked = 0
caro_wei_improvements_over_subset_checked = 0
largest_caro_wei_refinement = Fraction()
caro_wei_mass_subsets_checked = 0
caro_wei_dense_refinements_checked = 0
largest_caro_wei_dense_refinement = Fraction()
for bound in range(1, 14):
    for mask in range(1, 1 << bound):
        host = tuple(i + 1 for i in range(bound) if mask >> i & 1)
        minimum, maximum = min(host), max(host)
        top = (maximum // minimum).bit_length() - 1

        shells: list[tuple[int, ...]] = []
        for i in range(top + 2):
            if i == 0:
                shell = tuple(x for x in host if minimum <= x <= 2 * minimum)
            else:
                shell = tuple(
                    x
                    for x in host
                    if (1 << i) * minimum < x <= (1 << (i + 1)) * minimum
                )
            shells.append(shell)

        k = independence_number(host)
        shell_sizes = [len(shell) for shell in shells]
        within_shell_palette_sizes = [0] * len(shells)
        last_occupied = max(i for i, size in enumerate(shell_sizes) if size)
        if top >= 1 and maximum == minimum * (1 << top):
            assert last_occupied == top - 1
        suffix_maxima = [0] * len(shell_sizes)
        running_maximum = 0
        for i in range(len(shell_sizes) - 1, -1, -1):
            running_maximum = max(running_maximum, shell_sizes[i])
            suffix_maxima[i] = running_maximum

        for i in range(top + 1):
            witness_values = {
                x + y
                for x, y in combinations(shells[i], 2)
                if x + y in host
            }
            within_shell_palette_sizes[i] = len(witness_values)
            assert all(value in shells[i + 1] for value in witness_values)
            assert len(shells[i]) <= k * rho(len(witness_values))
            assert 2 * len(shells[i]) <= k * (len(shells[i + 1]) + 3)

        suffix_profile_cost = sum(
            (
                Fraction(shell_sizes[i], suffix_maxima[i + 1])
                for i in range(last_occupied)
            ),
            start=Fraction(),
        )
        assert suffix_profile_cost <= 8 * k
        if last_occupied == 0:
            assert k == shell_sizes[0]
        else:
            sharpened_cost = Fraction(3 * shell_sizes[last_occupied], 4)
            sharpened_cost += Fraction(shell_sizes[0], 4 * suffix_maxima[1])
            sharpened_cost += sum(
                (
                    Fraction(shell_sizes[i], 8 * suffix_maxima[i + 1])
                    for i in range(1, last_occupied)
                ),
                start=Fraction(),
            )
            if sharpened_cost > k:
                raise AssertionError(
                    (host, k, shell_sizes, suffix_maxima, sharpened_cost)
                )
            top_cross_witnesses = {
                x + y
                for lower_shell in shells[:last_occupied]
                for x in lower_shell
                for y in shells[last_occupied]
                if x + y in host
            }
            cross_palette_sizes = [0] * (last_occupied + 1)
            cross_palette_sizes[last_occupied] = len(top_cross_witnesses)
            adaptive_palette_cost = Fraction(shell_sizes[last_occupied])
            adaptive_palette_cost -= Fraction(
                len(top_cross_witnesses), 4
            )
            adaptive_palette_cost += Fraction(
                shell_sizes[0], 4 * suffix_maxima[1]
            )
            for j in range(1, last_occupied):
                lower_values = {
                    x
                    for lower_shell in shells[:j]
                    for x in lower_shell
                }
                cross_witnesses = {
                    x + y
                    for x in lower_values
                    for y in shells[j]
                    if x + y in host
                }
                cross_palette_sizes[j] = len(cross_witnesses)
                assert set(shells[j]) | set(shells[j + 1]) >= cross_witnesses
                palette_factor = (
                    Fraction(1, 4)
                    - Fraction(len(cross_witnesses), 16 * suffix_maxima[j])
                )
                adaptive_palette_cost += (
                    palette_factor
                    * Fraction(shell_sizes[j], suffix_maxima[j + 1])
                )
            assert adaptive_palette_cost <= k

            cross_edge_counts = [0] * (last_occupied + 1)
            pair_edge_counts = [
                [0] * (last_occupied + 1)
                for _ in range(last_occupied + 1)
            ]
            cross_degrees = {
                x: [0] * (last_occupied + 1)
                for shell in shells[: last_occupied + 1]
                for x in shell
            }
            shell_color_caps = [
                rho(within_shell_palette_sizes[i])
                if i < last_occupied
                else 1
                for i in range(last_occupied + 1)
            ]
            normalized_masses = [
                Fraction(shell_sizes[i], shell_color_caps[i])
                for i in range(last_occupied + 1)
            ]
            profile_mass = sum(normalized_masses, Fraction())
            for i in range(last_occupied):
                assert shell_color_caps[i] <= shell_sizes[i + 1] + 1
                assert shell_sizes[i] <= normalized_masses[i] * (
                    shell_sizes[i + 1] + 1
                )
                assert 1 + shell_sizes[i] <= (
                    1 + normalized_masses[i]
                ) * (1 + shell_sizes[i + 1])
                if shell_sizes[i] and normalized_masses[i] < Fraction(1, 2):
                    assert shell_sizes[i + 1] >= 2 * shell_sizes[i]
            for i in range(last_occupied + 1):
                tail_product = Fraction(1)
                for j in range(i, last_occupied):
                    tail_product *= 1 + normalized_masses[j]
                assert 1 + shell_sizes[i] <= (
                    1 + shell_sizes[last_occupied]
                ) * tail_product

            occupied_indices = [
                i for i in range(last_occupied + 1) if shell_sizes[i]
            ]
            high_indices = [
                i
                for i in occupied_indices
                if normalized_masses[i] >= Fraction(1, 2)
            ]
            assert len(high_indices) <= 2 * profile_mass
            for start_index in occupied_indices:
                if normalized_masses[start_index] >= Fraction(1, 2):
                    continue
                previous_is_low = (
                    start_index > 0
                    and shell_sizes[start_index - 1] > 0
                    and normalized_masses[start_index - 1] < Fraction(1, 2)
                )
                if previous_is_low:
                    continue
                end_index = start_index
                while (
                    end_index + 1 <= last_occupied
                    and shell_sizes[end_index + 1] > 0
                    and normalized_masses[end_index + 1] < Fraction(1, 2)
                ):
                    end_index += 1
                assert end_index + 1 <= last_occupied
                assert normalized_masses[end_index + 1] >= Fraction(1, 2)
                run_length = end_index - start_index + 1
                assert shell_sizes[end_index + 1] >= 2**run_length
            normalized_palette_profiles_checked += 1
            for i in range(last_occupied + 1):
                for j in range(i + 1, last_occupied + 1):
                    representation_counts: dict[int, int] = {}
                    for x in shells[i]:
                        for y in shells[j]:
                            representation_counts[x + y] = (
                                representation_counts.get(x + y, 0) + 1
                            )
                            if x + y in host:
                                cross_degrees[x][j] += 1
                                cross_degrees[y][i] += 1
                    witness_representations = {
                        value: count
                        for value, count in representation_counts.items()
                        if value in host
                    }
                    pair_edge_counts[i][j] = sum(
                        witness_representations.values()
                    )
                    cross_edge_counts[j] += pair_edge_counts[i][j]
                    pair_independent_bound = (
                        Fraction(shell_sizes[i], shell_color_caps[i])
                        + Fraction(shell_sizes[j], shell_color_caps[j])
                        - Fraction(
                            pair_edge_counts[i][j],
                            shell_color_caps[i] * shell_color_caps[j],
                        )
                    )
                    assert pair_independent_bound <= k, (
                        host,
                        i,
                        j,
                        shell_color_caps,
                        pair_edge_counts[i][j],
                        pair_independent_bound,
                        k,
                    )
                    required_edge_count = (
                        shell_sizes[i] * shell_color_caps[j]
                        + shell_sizes[j] * shell_color_caps[i]
                        - k * shell_color_caps[i] * shell_color_caps[j]
                    )
                    assert pair_edge_counts[i][j] >= required_edge_count
                    assert len(witness_representations) <= (
                        shell_sizes[j] + shell_sizes[j + 1]
                    )
                    if shell_sizes[j] > 0:
                        palette_mass_cap = (
                            shell_sizes[j] + shell_sizes[j + 1]
                        )
                        largest_reflection_matching = max(
                            witness_representations.values(), default=0
                        )
                        assert largest_reflection_matching >= Fraction(
                            pair_edge_counts[i][j], palette_mass_cap
                        )
                        assert largest_reflection_matching >= Fraction(
                            max(0, required_edge_count), palette_mass_cap
                        )
                        mixed_energy = sum(
                            count * count
                            for count in representation_counts.values()
                        )
                        witness_energy = sum(
                            count * count
                            for count in witness_representations.values()
                        )
                        assert mixed_energy >= witness_energy
                        assert witness_energy >= Fraction(
                            pair_edge_counts[i][j] ** 2,
                            shell_sizes[j] + shell_sizes[j + 1],
                        )
                        cross_energy_pairs_checked += 1
                    pair_local_cases_checked += 1

            # Randomly thin one proper color class per shell. Caro--Wei on
            # the resulting cross-shell graph gives a reciprocal-degree
            # bound, which can beat deleting one endpoint per edge.
            caro_wei_bound = Fraction()
            for i, shell in enumerate(shells[: last_occupied + 1]):
                cap_i = shell_color_caps[i]
                for x in shell:
                    expected_degree = sum(
                        (
                            Fraction(cross_degrees[x][j], shell_color_caps[j])
                            for j in range(last_occupied + 1)
                            if j != i
                        ),
                        start=Fraction(),
                    )
                    caro_wei_bound += Fraction(1, cap_i) / (
                        1 + expected_degree
                    )
            assert caro_wei_bound <= k, (
                host,
                shell_sizes,
                shell_color_caps,
                caro_wei_bound,
                k,
            )
            normalized_subset_bound = sum(
                (
                    Fraction(shell_sizes[i], shell_color_caps[i])
                    for i in range(last_occupied + 1)
                ),
                start=Fraction(),
            ) - sum(
                (
                    Fraction(
                        pair_edge_counts[i][j],
                        shell_color_caps[i] * shell_color_caps[j],
                    )
                    for i in range(last_occupied + 1)
                    for j in range(i + 1, last_occupied + 1)
                ),
                start=Fraction(),
            )
            if caro_wei_bound > normalized_subset_bound:
                caro_wei_improvements_over_subset_checked += 1
            largest_caro_wei_refinement = max(
                largest_caro_wei_refinement,
                caro_wei_bound - normalized_subset_bound,
            )
            caro_wei_profiles_checked += 1
            for thinning_factors in product(
                (Fraction(0), Fraction(1, 2), Fraction(1)),
                repeat=last_occupied + 1,
            ):
                marginal_probabilities = [
                    thinning_factors[i] / shell_color_caps[i]
                    for i in range(last_occupied + 1)
                ]
                parameter_bound = Fraction()
                for i, shell in enumerate(shells[: last_occupied + 1]):
                    p_i = marginal_probabilities[i]
                    for x in shell:
                        expected_degree = sum(
                            (
                                marginal_probabilities[j]
                                * cross_degrees[x][j]
                                for j in range(last_occupied + 1)
                                if j != i
                            ),
                            start=Fraction(),
                        )
                        parameter_bound += p_i / (1 + expected_degree)
                assert parameter_bound <= k, (
                    host,
                    thinning_factors,
                    parameter_bound,
                    k,
                )
                caro_wei_parameter_cases_checked += 1

            actual_edge_cost = Fraction(shell_sizes[last_occupied])
            actual_edge_cost -= Fraction(
                cross_edge_counts[last_occupied], 4 * shell_sizes[last_occupied]
            )
            actual_edge_cost += Fraction(
                shell_sizes[0], 4 * suffix_maxima[1]
            )
            for j in range(1, last_occupied):
                actual_edge_cost += (
                    Fraction(shell_sizes[j], 4 * suffix_maxima[j + 1])
                    - Fraction(
                        cross_edge_counts[j],
                        16 * suffix_maxima[j] * suffix_maxima[j + 1],
                    )
                )
            assert actual_edge_cost <= k, (
                host,
                k,
                shell_sizes,
                suffix_maxima,
                cross_edge_counts,
                actual_edge_cost,
            )
            assert actual_edge_cost >= adaptive_palette_cost, (
                host,
                cross_edge_counts,
                actual_edge_cost,
                adaptive_palette_cost,
            )
            for parameter in (
                Fraction(0),
                Fraction(1, 8),
                Fraction(1, 4),
                Fraction(3, 8),
                Fraction(1, 2),
            ):
                edge_parameter_cost = Fraction(shell_sizes[last_occupied])
                edge_parameter_cost -= (
                    parameter
                    * Fraction(
                        cross_edge_counts[last_occupied],
                        shell_sizes[last_occupied],
                    )
                )
                edge_parameter_cost += (
                    parameter
                    * Fraction(shell_sizes[0], suffix_maxima[1])
                )
                palette_parameter_cost = Fraction(
                    shell_sizes[last_occupied]
                ) - parameter * cross_palette_sizes[last_occupied]
                palette_parameter_cost += (
                    parameter
                    * Fraction(shell_sizes[0], suffix_maxima[1])
                )
                for j in range(1, last_occupied):
                    edge_parameter_cost += (
                        parameter
                        * Fraction(shell_sizes[j], suffix_maxima[j + 1])
                        - parameter**2
                        * Fraction(
                            cross_edge_counts[j],
                            suffix_maxima[j] * suffix_maxima[j + 1],
                        )
                    )
                    palette_parameter_cost += (
                        parameter
                        * Fraction(shell_sizes[j], suffix_maxima[j + 1])
                        - parameter**2
                        * Fraction(
                            cross_palette_sizes[j] * shell_sizes[j],
                            suffix_maxima[j] * suffix_maxima[j + 1],
                        )
                    )
                assert edge_parameter_cost <= k, (
                    host,
                    parameter,
                    edge_parameter_cost,
                    k,
                )
                assert edge_parameter_cost >= palette_parameter_cost, (
                    host,
                    parameter,
                    edge_parameter_cost,
                    palette_parameter_cost,
                )
                pair_refined_cost = Fraction(shell_sizes[last_occupied])
                pair_refined_cost += (
                    parameter
                    * Fraction(shell_sizes[0], suffix_maxima[1])
                )
                pair_refined_cost -= parameter * sum(
                    (
                        Fraction(
                            pair_edge_counts[i][last_occupied],
                            suffix_maxima[i + 1],
                        )
                        for i in range(last_occupied)
                    ),
                    start=Fraction(),
                )
                for j in range(1, last_occupied):
                    pair_refined_cost += (
                        parameter
                        * Fraction(shell_sizes[j], suffix_maxima[j + 1])
                        - parameter**2
                        * sum(
                            (
                                Fraction(
                                    pair_edge_counts[i][j],
                                    suffix_maxima[i + 1]
                                    * suffix_maxima[j + 1],
                                )
                                for i in range(j)
                            ),
                            start=Fraction(),
                        )
                    )
                assert pair_refined_cost <= k, (
                    host,
                    parameter,
                    pair_edge_counts,
                    pair_refined_cost,
                    k,
                )
                assert pair_refined_cost >= edge_parameter_cost, (
                    host,
                    parameter,
                    pair_refined_cost,
                    edge_parameter_cost,
                )
                largest_pair_refinement = max(
                    largest_pair_refinement,
                    pair_refined_cost - edge_parameter_cost,
                )
                pair_refined_profiles_checked += 1
                actual_edge_parameter_cases_checked += 1

            uniform_candidates = (
                Fraction(0),
                Fraction(1, 8),
                Fraction(1, 4),
                Fraction(3, 8),
                Fraction(1, 2),
            )
            linear_coefficient = (
                Fraction(shell_sizes[0], suffix_maxima[1])
                + sum(
                    (
                        Fraction(shell_sizes[j], suffix_maxima[j + 1])
                        for j in range(1, last_occupied)
                    ),
                    start=Fraction(),
                )
                - sum(
                    (
                        Fraction(
                            pair_edge_counts[i][last_occupied],
                            suffix_maxima[i + 1],
                        )
                        for i in range(last_occupied)
                    ),
                    start=Fraction(),
                )
            )
            quadratic_coefficient = sum(
                (
                    Fraction(
                        pair_edge_counts[i][j],
                        suffix_maxima[i + 1] * suffix_maxima[j + 1],
                    )
                    for j in range(1, last_occupied)
                    for i in range(j)
                ),
                start=Fraction(),
            )
            if quadratic_coefficient == 0:
                optimal_common_parameter = (
                    Fraction(1, 2) if linear_coefficient > 0 else Fraction()
                )
            else:
                optimal_common_parameter = min(
                    Fraction(1, 2),
                    max(
                        Fraction(),
                        linear_coefficient / (2 * quadratic_coefficient),
                    ),
                )
            best_uniform_pair_bound = (
                Fraction(shell_sizes[last_occupied])
                + optimal_common_parameter * linear_coefficient
                - optimal_common_parameter**2 * quadratic_coefficient
            )
            best_vector_bound = Fraction(shell_sizes[last_occupied])
            for parameters in product(
                uniform_candidates, repeat=last_occupied
            ):
                vector_cost = Fraction(shell_sizes[last_occupied])
                for i, parameter_i in enumerate(parameters):
                    vector_cost += parameter_i * Fraction(
                        shell_sizes[i] - pair_edge_counts[i][last_occupied],
                        suffix_maxima[i + 1],
                    )
                for i in range(last_occupied):
                    for j in range(i + 1, last_occupied):
                        vector_cost -= (
                            parameters[i]
                            * parameters[j]
                            * Fraction(
                                pair_edge_counts[i][j],
                                suffix_maxima[i + 1]
                                * suffix_maxima[j + 1],
                            )
                        )
                assert vector_cost <= k, (
                    host,
                    parameters,
                    pair_edge_counts,
                    vector_cost,
                    k,
                )
                best_vector_bound = max(best_vector_bound, vector_cost)
                vector_parameter_cases_checked += 1
            assert best_vector_bound >= best_uniform_pair_bound, (
                host,
                best_vector_bound,
                best_uniform_pair_bound,
            )
            largest_vector_refinement = max(
                largest_vector_refinement,
                best_vector_bound - best_uniform_pair_bound,
            )
            internal_palette_caps = [
                rho(within_shell_palette_sizes[i])
                for i in range(last_occupied)
            ]
            assert all(
                cap <= 2 * suffix_maxima[i + 1]
                for i, cap in enumerate(internal_palette_caps)
            )
            best_internal_palette_bound = Fraction(shell_sizes[last_occupied])
            for parameters in product(
                (Fraction(0), Fraction(1, 2), Fraction(1)),
                repeat=last_occupied,
            ):
                palette_cost = Fraction(shell_sizes[last_occupied])
                for i, parameter_i in enumerate(parameters):
                    palette_cost += parameter_i * Fraction(
                        shell_sizes[i] - pair_edge_counts[i][last_occupied],
                        internal_palette_caps[i],
                    )
                for i in range(last_occupied):
                    for j in range(i + 1, last_occupied):
                        palette_cost -= (
                            parameters[i]
                            * parameters[j]
                            * Fraction(
                                pair_edge_counts[i][j],
                                internal_palette_caps[i]
                                * internal_palette_caps[j],
                            )
                        )
                assert palette_cost <= k, (
                    host,
                    parameters,
                    internal_palette_caps,
                    pair_edge_counts,
                    palette_cost,
                    k,
                )
                best_internal_palette_bound = max(
                    best_internal_palette_bound, palette_cost
                )
                internal_palette_parameter_cases_checked += 1
            assert best_internal_palette_bound >= best_vector_bound, (
                host,
                internal_palette_caps,
                best_internal_palette_bound,
                best_vector_bound,
            )
            largest_internal_palette_refinement = max(
                largest_internal_palette_refinement,
                best_internal_palette_bound - best_vector_bound,
            )
            best_all_shell_subset_bound = Fraction()
            for parameters in product(
                (Fraction(0), Fraction(1)),
                repeat=last_occupied + 1,
            ):
                subset_cost = Fraction()
                subset_mass = Fraction()
                subset_edge_weight = Fraction()
                for i, parameter_i in enumerate(parameters):
                    vertex_weight = Fraction(
                        shell_sizes[i], shell_color_caps[i]
                    )
                    subset_mass += parameter_i * vertex_weight
                    subset_cost += parameter_i * vertex_weight
                for i in range(last_occupied + 1):
                    for j in range(i + 1, last_occupied + 1):
                        edge_weight = Fraction(
                            pair_edge_counts[i][j],
                            shell_color_caps[i] * shell_color_caps[j],
                        )
                        selected_edge_weight = (
                            parameters[i]
                            * parameters[j]
                            * edge_weight
                        )
                        subset_edge_weight += selected_edge_weight
                        subset_cost -= selected_edge_weight
                assert subset_cost <= k, (
                    host,
                    parameters,
                    shell_color_caps,
                    pair_edge_counts,
                    subset_cost,
                    k,
                )
                assert subset_mass**2 <= k * (
                    subset_mass + 2 * subset_edge_weight
                ), (
                    host,
                    parameters,
                    subset_mass,
                    subset_edge_weight,
                    k,
                )
                caro_edge_lower_bound = max(
                    Fraction(),
                    (subset_mass**2 / k - subset_mass) / 2,
                )
                assert subset_edge_weight >= caro_edge_lower_bound, (
                    host,
                    parameters,
                    subset_mass,
                    subset_edge_weight,
                    caro_edge_lower_bound,
                    k,
                )
                caro_wei_mass_subsets_checked += 1
                if subset_mass >= 2 * k:
                    quadratic_turan_bound = subset_mass**2 / (4 * k)
                    assert caro_edge_lower_bound >= quadratic_turan_bound
                    largest_caro_wei_dense_refinement = max(
                        largest_caro_wei_dense_refinement,
                        caro_edge_lower_bound - quadratic_turan_bound,
                    )
                    if caro_edge_lower_bound > quadratic_turan_bound:
                        caro_wei_dense_refinements_checked += 1
                selected_nonempty_for_bound = [
                    i
                    for i, parameter_i in enumerate(parameters)
                    if parameter_i and shell_sizes[i]
                ]
                normalized_masses_for_bound = {
                    i: Fraction(shell_sizes[i], shell_color_caps[i])
                    for i in selected_nonempty_for_bound
                }
                for threshold_fraction in (Fraction(1, 8), Fraction(1, 4)):
                    heavy_pair_weight_for_bound = Fraction()
                    heavy_pair_weight_large_vertices = Fraction()
                    large_vertex_mass = sum(
                        (
                            normalized_masses_for_bound[i]
                            for i in selected_nonempty_for_bound
                            if normalized_masses_for_bound[i] >= 1
                        ),
                        Fraction(),
                    )
                    for i, j in combinations(selected_nonempty_for_bound, 2):
                        density = Fraction(
                            pair_edge_counts[i][j],
                            shell_sizes[i] * shell_sizes[j],
                        )
                        if density >= threshold_fraction / k:
                            pair_weight = (
                                normalized_masses_for_bound[i]
                                * normalized_masses_for_bound[j]
                            )
                            heavy_pair_weight_for_bound += pair_weight
                            if (
                                normalized_masses_for_bound[i] >= 1
                                and normalized_masses_for_bound[j] >= 1
                            ):
                                heavy_pair_weight_large_vertices += pair_weight
                    assert heavy_pair_weight_for_bound >= (
                        max(
                            Fraction(),
                            subset_mass
                            - k
                            - threshold_fraction * subset_mass**2 / (2 * k),
                        )
                    ), (
                        host,
                        parameters,
                        threshold_fraction,
                        heavy_pair_weight_for_bound,
                        subset_mass,
                        k,
                    )
                    if subset_mass >= 2 * k:
                        assert heavy_pair_weight_for_bound >= (
                            (1 - 2 * threshold_fraction)
                            * subset_mass**2
                            / (4 * k)
                        ), (
                            host,
                            parameters,
                            threshold_fraction,
                            heavy_pair_weight_for_bound,
                            subset_mass,
                            k,
                        )
                        assert heavy_pair_weight_for_bound >= (
                            (1 - threshold_fraction)
                            * subset_mass**2
                            / (2 * k)
                            - subset_mass / 2
                        ), (
                            host,
                            parameters,
                            threshold_fraction,
                            heavy_pair_weight_for_bound,
                            subset_mass,
                            k,
                        )
                    assert restricted_caro_bound_holds(
                        heavy_pair_weight_large_vertices,
                        large_vertex_mass,
                        k,
                        threshold_fraction,
                    ), (
                        host,
                        parameters,
                        threshold_fraction,
                        heavy_pair_weight_large_vertices,
                        large_vertex_mass,
                        k,
                    )
                    improved_heavy_bound_subsets_checked += 1
                if subset_mass >= 2 * k:
                    assert subset_edge_weight >= subset_mass**2 / (4 * k), (
                        host,
                        parameters,
                        subset_mass,
                        subset_edge_weight,
                        k,
                    )
                    normalized_turan_subsets_checked += 1
                    selected_nonempty = [
                        i
                        for i, parameter_i in enumerate(parameters)
                        if parameter_i and shell_sizes[i]
                    ]
                    assert len(selected_nonempty) >= 2, (
                        host,
                        parameters,
                        subset_mass,
                        k,
                    )
                    largest_cross_density = max(
                        Fraction(
                            pair_edge_counts[i][j],
                            shell_sizes[i] * shell_sizes[j],
                        )
                        for i, j in combinations(selected_nonempty, 2)
                    )
                    assert largest_cross_density >= Fraction(1, 2 * k), (
                        host,
                        parameters,
                        largest_cross_density,
                        k,
                    )
                    assert largest_cross_density >= (
                        Fraction(1, k) - Fraction(1, subset_mass)
                    ), (
                        host,
                        parameters,
                        largest_cross_density,
                        subset_mass,
                        k,
                    )
                    normalized_dense_pair_subsets_checked += 1
                    normalized_masses = {
                        i: Fraction(shell_sizes[i], shell_color_caps[i])
                        for i in selected_nonempty
                    }
                    heavy_pairs = []
                    heavy_pair_weight = Fraction()
                    heavy_degrees = {i: Fraction() for i in selected_nonempty}
                    for i, j in combinations(selected_nonempty, 2):
                        density = Fraction(
                            pair_edge_counts[i][j],
                            shell_sizes[i] * shell_sizes[j],
                        )
                        if density >= Fraction(1, 4 * k):
                            heavy_pairs.append((i, j))
                            pair_weight = (
                                normalized_masses[i] * normalized_masses[j]
                            )
                            heavy_pair_weight += pair_weight
                            heavy_degrees[i] += normalized_masses[j]
                            heavy_degrees[j] += normalized_masses[i]
                            assert Fraction(
                                pair_edge_counts[i][j] ** 2,
                                shell_sizes[j] + shell_sizes[j + 1],
                            ) >= Fraction(
                                shell_sizes[i] ** 2 * shell_sizes[j] ** 2,
                                16 * k**2 * (shell_sizes[j] + shell_sizes[j + 1]),
                            )
                    assert heavy_pair_weight >= subset_mass**2 / (8 * k), (
                        host,
                        parameters,
                        heavy_pair_weight,
                        subset_mass,
                        k,
                    )
                    assert (
                        heavy_pair_weight
                        >= subset_mass**2 / (4 * k) - subset_mass / 2
                    ), (
                        host,
                        parameters,
                        heavy_pair_weight,
                        subset_mass,
                        k,
                    )
                    assert max(heavy_degrees.values()) >= subset_mass / (4 * k), (
                        host,
                        parameters,
                        heavy_degrees,
                        subset_mass,
                        k,
                    )
                    assert len(heavy_pairs) >= subset_mass**2 / (8 * k**3), (
                        host,
                        parameters,
                        heavy_pairs,
                        subset_mass,
                        k,
                    )
                    heavy_pair_family_subsets_checked += 1
                best_all_shell_subset_bound = max(
                    best_all_shell_subset_bound, subset_cost
                )
                all_shell_subset_cases_checked += 1
            assert best_all_shell_subset_bound >= best_internal_palette_bound, (
                host,
                best_all_shell_subset_bound,
                best_internal_palette_bound,
            )
            largest_all_shell_subset_refinement = max(
                largest_all_shell_subset_refinement,
                best_all_shell_subset_bound - best_internal_palette_bound,
            )
            largest_edge_refinement = max(
                largest_edge_refinement,
                actual_edge_cost - adaptive_palette_cost,
            )
            actual_edge_profiles_checked += 1
            adaptive_palette_profiles_checked += 1
        suffix_profiles_checked += 1

        for start in range(top + 1):
            for end in range(start, top + 1):
                block = tuple(
                    x for shell in shells[start : end + 1] for x in shell
                )
                next_block = tuple(
                    x for shell in shells[start + 1 : end + 2] for x in shell
                )
                witness_values = {
                    x + y
                    for x, y in combinations(block, 2)
                    if x + y in host
                }
                assert witness_values <= set(next_block)
                assert len(block) <= k * rho(len(witness_values))
                assert len(block) <= k * rho(len(next_block))

        for start in range(top):
            for end in range(start, top):
                ratios = [
                    Fraction(len(shells[i]), len(shells[i + 1]))
                    for i in range(start, end + 1)
                    if shells[i] and shells[i + 1]
                ]
                if len(ratios) != end - start + 1 or any(q < 1 for q in ratios):
                    continue
                ratio_sum = sum(ratios, start=Fraction())
                assert Fraction(k) >= ratio_sum / 8
                monotone_chains_checked += 1

        shell_index = {
            value: i
            for i, shell in enumerate(shells)
            for value in shell
        }
        ordered = tuple(
            value
            for i in range(top, -1, -1)
            for value in sorted(shells[i])
        )
        position = {value: i for i, value in enumerate(ordered)}
        outdegrees = []
        for i, value in enumerate(ordered):
            shell = shell_index[value]
            allowed_witnesses = set(shells[shell]) | set(shells[shell + 1])
            outdegree = 0
            for neighbor in ordered[i + 1 :]:
                witness = value + neighbor
                if witness in host:
                    assert witness in allowed_witnesses
                    outdegree += 1
            assert outdegree <= len(shells[shell]) + len(shells[shell + 1])
            outdegrees.append(outdegree)

        max_outdegree = max(outdegrees, default=0)
        largest_shell = max(map(len, shells), default=0)
        assert len(host) <= k * (max_outdegree + 1)
        assert len(host) <= k * (2 * largest_shell + 1)

        if largest_shell >= 2 * k:
            start = next(
                i for i, shell in enumerate(shells[: top + 1])
                if len(shell) == largest_shell
            )
            dense_run = 0
            while len(shells[start + dense_run]) >= 2 * k:
                current = len(shells[start + dense_run])
                next_size = len(shells[start + dense_run + 1])
                assert next_size * (2 * k) >= current
                dense_run += 1
            assert largest_shell <= 4 * k ** (dense_run + 1)

            sharp_bound = len(shells[start + dense_run])
            for i in range(start + dense_run - 1, start - 1, -1):
                sharp_bound = k * (sharp_bound + 3) // 2
                assert 2 * len(shells[i]) <= k * (
                    len(shells[i + 1]) + 3
                )
            assert largest_shell <= sharp_bound

        assert len(host) <= 4 * k ** (top + 1)
        checked += 1

print({
    "positive_hosts_checked": checked,
    "monotone_shell_chains_checked": monotone_chains_checked,
    "suffix_profiles_checked": suffix_profiles_checked,
    "adaptive_palette_profiles_checked": adaptive_palette_profiles_checked,
    "actual_edge_profiles_checked": actual_edge_profiles_checked,
    "actual_edge_parameter_cases_checked": actual_edge_parameter_cases_checked,
    "largest_actual_edge_refinement": str(largest_edge_refinement),
    "pair_refined_profiles_checked": pair_refined_profiles_checked,
    "largest_pair_refinement": str(largest_pair_refinement),
    "vector_parameter_cases_checked": vector_parameter_cases_checked,
    "largest_vector_refinement": str(largest_vector_refinement),
    "internal_palette_parameter_cases_checked": internal_palette_parameter_cases_checked,
    "largest_internal_palette_refinement": str(largest_internal_palette_refinement),
    "cross_energy_pairs_checked": cross_energy_pairs_checked,
    "pair_local_cases_checked": pair_local_cases_checked,
    "all_shell_subset_cases_checked": all_shell_subset_cases_checked,
    "largest_all_shell_subset_refinement": str(
        largest_all_shell_subset_refinement
    ),
    "normalized_turan_subsets_checked": normalized_turan_subsets_checked,
    "normalized_dense_pair_subsets_checked": normalized_dense_pair_subsets_checked,
    "heavy_pair_family_subsets_checked": heavy_pair_family_subsets_checked,
    "improved_heavy_bound_subsets_checked": improved_heavy_bound_subsets_checked,
    "normalized_palette_profiles_checked": normalized_palette_profiles_checked,
    "caro_wei_profiles_checked": caro_wei_profiles_checked,
    "caro_wei_parameter_cases_checked": caro_wei_parameter_cases_checked,
    "caro_wei_improvements_over_subset_checked": caro_wei_improvements_over_subset_checked,
    "largest_caro_wei_refinement": str(largest_caro_wei_refinement),
    "caro_wei_mass_subsets_checked": caro_wei_mass_subsets_checked,
    "caro_wei_dense_refinements_checked": caro_wei_dense_refinements_checked,
    "largest_caro_wei_dense_refinement": str(
        largest_caro_wei_dense_refinement
    ),
    "max_universe": 12,
})
