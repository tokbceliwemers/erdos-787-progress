import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.abspath(__file__))

PURE_LEAN_MODULES = [
    "Erdos787Standalone.lean",
    "ThresholdsStandalone.lean",
    "Threshold45Standalone.lean",
    "WitnessesStandalone.lean",
    "NewWitnessesStandalone.lean",
    "InfiniteFamilyStandalone.lean",
    "GeometryAndCarriesStandalone.lean",
    "AsymptoticClosureStandalone.lean",
    "MixedRadixParityCounterexampleStandalone.lean",
    "RelationCalibrationStandalone.lean",
    "ConditionedLowerBoundArithmetic.lean",
]

MATHLIB_LEAN_MODULES = {
    "analytic/Erdos787Analytic/GraphCount.lean": "Erdos787Analytic.GraphCount",
}
LEAN_MODULES = PURE_LEAN_MODULES + list(MATHLIB_LEAN_MODULES)

ANALYTIC_LEAN_ROOT = os.path.join(ROOT, "proofs", "analytic")

LEAN_AXIOM_PROBES = {
    "AsymptoticClosureStandalone.lean": [
        "Erdos787AsymptoticClosure.dd_same_coset_drop",
        "Erdos787AsymptoticClosure.ddVecs_sum_avoiding_bound",
        "Erdos787AsymptoticClosure.ddIntSet_props",
        "Erdos787AsymptoticClosure.dd5_count_l37_eq",
        "Erdos787AsymptoticClosure.box8_sum_eq_ddCountAux",
        "Erdos787AsymptoticClosure.ddCountAux_le_ddVecs",
        "Erdos787AsymptoticClosure.dd_beats_quadratic_explicit",
        "Erdos787AsymptoticClosure.ruzsa_beats_quadratic_explicit",
        "Erdos787AsymptoticClosure.ruzsa_quasipolynomial_nat",
    ],
    "ConditionedLowerBoundArithmetic.lean": [
        "Erdos787LowerBound.rank_width_budget",
        "Erdos787LowerBound.branch_rank_ledger",
        "Erdos787LowerBound.branch_rank_from_logs",
        "Erdos787LowerBound.full_volume_budget",
        "Erdos787LowerBound.full_volume_from_logs",
        "Erdos787LowerBound.width_steps_from_logs",
        "Erdos787LowerBound.full_volume_from_local_logs",
        "Erdos787LowerBound.iteration_rank_width_ledger",
        "Erdos787LowerBound.full_volume_from_log2_local_logs",
        "Erdos787LowerBound.full_volume_from_log2_iteration",
        "Erdos787LowerBound.log2_scale_cube_le",
        "Erdos787LowerBound.log2_scaled_cube_le",
        "Erdos787LowerBound.rootScale_bounds",
        "Erdos787LowerBound.exponent_conversion",
        "Erdos787LowerBound.exponent_conversion_with_constant",
        "Erdos787LowerBound.rounded_scale_conversion",
        "Erdos787LowerBound.rounded_scale_conversion_with_constant",
    ],
    "analytic/Erdos787Analytic/GraphCount.lean": [
        "Erdos787Analytic.one_sub_mul_le_pow",
        "Erdos787Analytic.row_degree_product_lower",
        "Erdos787Analytic.finite_weighted_good_lower",
        "Erdos787Analytic.good_rows_weighted_average_lower",
        "Erdos787Analytic.weighted_biUnion_mass_le",
        "Erdos787Analytic.weighted_good_mass_lower",
        "Erdos787Analytic.sink_split_good_rows_lower",
        "Erdos787Analytic.centered_sum_error_budget",
        "Erdos787Analytic.weighted_moment_lower_tail",
        "Erdos787Analytic.list_prod_le_pow_length",
        "Erdos787Analytic.list_prod_le_pow_of_length",
        "Erdos787Analytic.normalized_factor_product_bound",
        "Erdos787Analytic.normalized_indicator_factor_bounds",
        "Erdos787Analytic.normalized_indicator_list_product_bound",
        "Erdos787Analytic.sourcePairGridMoment_eq_centeredBlockMoment",
        "Erdos787Analytic.sourcePairGridMoment_nonneg",
        "Erdos787Analytic.uniformSourcePairGridMoment_nonneg",
        "Erdos787Analytic.uniformSourcePairGridMoment_eq_block_average",
        "Erdos787Analytic.uniformRowGramMoment_eq_sourcePairGridMoment",
        "Erdos787Analytic.uniformRowGramMoment_nonneg",
        "Erdos787Analytic.uniformGridRawMoment_one_tensor_eq_two",
        "Erdos787Analytic.uniformWeight_prod_eq",
        "Erdos787Analytic.uniformU2Norm_sq_eq_moment_root",
        "Erdos787Analytic.uniformU2Norm_sq_le_implies_moment_le",
        "Erdos787Analytic.uniform_centered_block_moment_bound_of_u2_test",
        "Erdos787Analytic.centeredKernelBlock_pair_eq_square",
        "Erdos787Analytic.uniformSourceFourGridMoment_nonneg",
        "Erdos787Analytic.uniformSourceFourGridMoment_eq_block_fourth_average",
        "Erdos787Analytic.uniformU4Norm_nonneg",
        "Erdos787Analytic.uniformU4Norm_rpow_eq_moment",
        "Erdos787Analytic.uniformU4Norm_le_implies_moment_le",
        "Erdos787Analytic.uniformWeight_fin_fun_eq_prod",
        "Erdos787Analytic.uniformGridRawMoment_eq_source_block",
        "Erdos787Analytic.uniformGridRawMoment_transpose",
        "Erdos787Analytic.finite_weighted_lq_root_mono",
        "Erdos787Analytic.uniform_centered_block_moment_root_mono",
        "Erdos787Analytic.uniform_centered_block_norm_source_mono",
        "Erdos787Analytic.uniformCenteredBlockMomentNN_eq_gridRawMoment",
        "Erdos787Analytic.uniformCenteredBlockMomentNN_transpose",
        "Erdos787Analytic.uniform_centered_block_norm_sink_mono",
        "Erdos787Analytic.uniform_centered_block_grid_norm_source_mono",
        "Erdos787Analytic.uniform_centered_block_grid_norm_sink_mono",
        "Erdos787Analytic.uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal",
        "Erdos787Analytic.uniformCenteredBlockMomentNN_eq_gridRawMoment_of_nonneg",
        "Erdos787Analytic.uniformCenteredBlockGridNormReal_eq_uniformGridRawNormReal_of_nonneg",
        "Erdos787Analytic.uniformGridRawNormReal_source_mono_of_nonneg",
        "Erdos787Analytic.uniformGridRawNormReal_transpose",
        "Erdos787Analytic.uniformGridRawNormReal_sink_mono_of_nonneg",
        "Erdos787Analytic.uniformGridRawNormReal_mono_of_nonneg",
        "Erdos787Analytic.uniformGridRawMoment_one_eq_rowMeanMoment",
        "Erdos787Analytic.uniformRowMean_lq_norm_le_larger_grid",
        "Erdos787Analytic.uniformU2Norm_eq_uniformCenteredBlockGridNormReal",
        "Erdos787Analytic.uniformU4Norm_eq_uniformCenteredBlockGridNormReal",
        "Erdos787Analytic.uniformU4Norm_le_of_larger_even_grid",
        "Erdos787Analytic.finite_nnreal_two_moment_interpolation",
        "Erdos787Analytic.finite_weighted_nnreal_two_moment_interpolation",
        "Erdos787Analytic.finite_weighted_nnreal_two_moment_root_interpolation",
        "Erdos787Analytic.uniform_centered_block_two_moment_interpolation",
        "Erdos787Analytic.uniform_centered_block_moment_root_le_of_u2_u4",
        "Erdos787Analytic.uniform_centered_block_lq_root_le_of_u2_u4",
        "Erdos787Analytic.uniform_centered_block_lq_root_le_of_u2_u4_weight",
        "Erdos787Analytic.finite_weighted_concave_power_bound",
        "Erdos787Analytic.finite_weighted_holder_tilt_bound",
        "Erdos787Analytic.finite_weighted_bounded_lq_norm",
        "Erdos787Analytic.finite_weighted_bounded_norm_of_mean_bound",
        "Erdos787Analytic.finite_weighted_holder",
        "Erdos787Analytic.finite_weighted_four_holder",
        "Erdos787Analytic.finite_weighted_lq_root_add_le",
        "Erdos787Analytic.finite_weighted_lq_root_finset_sum_le",
        "Erdos787Analytic.uniformU4Norm_add_le",
        "Erdos787Analytic.uniformU4Norm_neg_eq",
        "Erdos787Analytic.uniformU4Norm_sub_le",
        "Erdos787Analytic.uniformU4Norm_const_sink_eq_lq",
        "Erdos787Analytic.uniform_centered_kernel_u4_le_twice_grid",
        "Erdos787Analytic.finite_weighted_first_by_lq",
        "Erdos787Analytic.finite_conditional_weighted_lq_bound",
        "Erdos787Analytic.finite_weighted_tilt_mean_bound",
        "Erdos787Analytic.finite_nested_conditional_holder_bound",
        "Erdos787Analytic.finite_nested_conditional_holder_bound_of_tilt",
        "Erdos787Analytic.finite_weighted_average_cap",
        "Erdos787Analytic.finite_source_likelihood_tilt_cap",
        "Erdos787Analytic.finite_nested_conditional_holder_bound_of_factor_caps",
        "Erdos787Analytic.finite_nnreal_weighted_pair_abs_bound",
        "Erdos787Analytic.finite_conditioned_signed_pair_term_bound",
        "Erdos787Analytic.finite_conditioned_signed_pair_term_bound_p0",
        "Erdos787Analytic.weighted_bad_row_mass_from_moment",
        "Erdos787Analytic.uniformWeight_sum_eq_one",
        "Erdos787Analytic.weightedExpect_product",
        "Erdos787Analytic.weightedExpect_independent_copies",
        "Erdos787Analytic.uniform_bad_row_mass_from_moment",
        "Erdos787Analytic.induced_count_ratio_bound",
        "Erdos787Analytic.product_tilt_event_mass_bound",
        "Erdos787Analytic.product_tilt_bad_row_mass_from_moment",
        "Erdos787Analytic.product_tilt_bad_row_probability_from_moment",
        "Erdos787Analytic.d_branch_tilted_bad_row_probability_bound",
        "Erdos787Analytic.sinkProductDelta_eq",
        "Erdos787Analytic.sinkPairError_eq",
        "Erdos787Analytic.sinkPairError_eq_terms",
        "Erdos787Analytic.sourcePairTerms_length_le_sq",
        "Erdos787Analytic.weightedSinkPairError_eq_source_terms",
        "Erdos787Analytic.weightedSinkPairError_bound_of_pair_terms",
        "Erdos787Analytic.weightedSink_decomposition",
        "Erdos787Analytic.weightedSink_count_step",
        "Erdos787Analytic.weightedSink_count_step_of_pair_terms",
        "Erdos787Analytic.finite_kernel_sink_count_step",
        "Erdos787Analytic.finite_kernel_sink_count_step_of_pair_terms",
        "Erdos787Analytic.sink_split_count_step",
        "Erdos787Analytic.count_from_quarter_steps",
        "Erdos787Analytic.normalized_count_lower_from_steps",
    ],
    "MixedRadixParityCounterexampleStandalone.lean": [
        "Erdos787MixedRadixCounterexample.pair_values_are_distinct_and_in_host",
        "Erdos787MixedRadixCounterexample.pair_sum_is_not_in_any_layer",
    ],
}

STAGE_ORDER = ["lean", "witnesses", "sat-farkas", "lattices", "algebra", "calibration"]


def run(cmd, cwd=ROOT):
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        raise RuntimeError(f"Command failed ({res.returncode}): {' '.join(cmd)}")
    return res.stdout.strip()


def audit_standard_axioms(output, require_lines=False):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen_lines = 0
    for line in output.splitlines():
        if "depends on axioms:" in line:
            seen_lines += 1
            raw = line.split("depends on axioms:", 1)[1].strip().strip("[]")
            dependencies = {axiom.strip() for axiom in raw.split(",") if axiom.strip()}
            unexpected = dependencies - allowed
            if unexpected:
                raise RuntimeError(f"Non-standard axiom dependency: {line}")
        elif "does not depend on any axioms" in line:
            seen_lines += 1
    if require_lines and seen_lines == 0:
        raise RuntimeError("Axiom audit produced no #print axioms output.")


def check_lean(lean_modules=None):
    if not shutil.which("lean"):
        raise RuntimeError("`lean` not found in PATH")
    modules = LEAN_MODULES if lean_modules is None else lean_modules
    if lean_modules is None:
        print(f"[1/6] Compiling all {len(modules)} Lean modules and auditing axioms...")
    else:
        print(f"[LEAN] Compiling {len(modules)} selected Lean module(s) and auditing registered axioms...")

    for mod in modules:
        if mod in MATHLIB_LEAN_MODULES:
            check_mathlib_lean(mod)
            continue

        p = os.path.join(ROOT, "proofs", mod)
        with open(p, "r", encoding="utf-8") as f:
            txt = f.read()
        for ln_no, ln in enumerate(txt.splitlines(), 1):
            if re.match(r"^\s*axiom\s+", ln):
                raise RuntimeError(f"Unexpected axiom in {mod}:{ln_no}")
            if re.match(r"^\s*(by\s+)?sorry\b", ln):
                raise RuntimeError(f"Unexpected sorry in {mod}:{ln_no}")
            if "native_decide" in ln and "zero `native_decide`" not in ln:
                raise RuntimeError(f"Unexpected native_decide in {mod}:{ln_no}")
        probes = LEAN_AXIOM_PROBES.get(mod, [])
        if probes:
            with tempfile.TemporaryDirectory() as tmp:
                probe_path = os.path.join(tmp, f"audit_{mod}")
                with open(probe_path, "w", encoding="utf-8") as f:
                    f.write(txt + "\n" + "\n".join(f"#print axioms {thm}" for thm in probes) + "\n")
                out = run(["lean", probe_path])
            audit_standard_axioms(out, require_lines=True)
        else:
            out = run(["lean", p])
            audit_standard_axioms(out)
        print(f"  PASS proofs/{mod}")

    if any(LEAN_AXIOM_PROBES.get(mod) for mod in modules):
        print("  PASS registered theorem axiom probes (only standard Lean axioms)")


def check_mathlib_lean(mod):
    if not shutil.which("lake"):
        raise RuntimeError("`lake` not found in PATH for Mathlib-backed Lean checks")

    source_path = os.path.join(ROOT, "proofs", mod.replace("/", os.sep))
    with open(source_path, "r", encoding="utf-8") as f:
        source = f.read()
    for ln_no, ln in enumerate(source.splitlines(), 1):
        if re.match(r"^\s*axiom\s+", ln):
            raise RuntimeError(f"Unexpected axiom in {mod}:{ln_no}")
        if re.match(r"^\s*(by\s+)?sorry\b", ln):
            raise RuntimeError(f"Unexpected sorry in {mod}:{ln_no}")

    module = MATHLIB_LEAN_MODULES[mod]
    run(["lake", "build", module], cwd=ANALYTIC_LEAN_ROOT)
    probes = LEAN_AXIOM_PROBES.get(mod, [])
    if probes:
        with tempfile.TemporaryDirectory(dir=ANALYTIC_LEAN_ROOT) as tmp:
            probe_path = os.path.join(tmp, "audit.lean")
            with open(probe_path, "w", encoding="utf-8") as f:
                f.write(f"import {module}\n")
                f.write("\n".join(f"#print axioms {thm}" for thm in probes) + "\n")
            out = run(["lake", "env", "lean", probe_path], cwd=ANALYTIC_LEAN_ROOT)
        audit_standard_axioms(out, require_lines=True)
    print(f"  PASS proofs/{mod} (Mathlib target {module})")


def check_witnesses():
    if not shutil.which("g++"):
        raise RuntimeError("`g++` not found in PATH")
    print("[2/6] Compiling C++ dual-exact witness verifier and auditing n = 1..143...")
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "verify_witnesses_143.exe" if os.name == "nt" else "verify_witnesses_143")
        src = os.path.join(ROOT, "code", "verify_witnesses_143.cpp")
        run(["g++", "-O3", "-std=c++17", src, "-o", exe])
        print(" ", run([exe, os.path.join(ROOT, "data", "verified_1_100.txt"), "0"]))
        print(" ", run([exe, os.path.join(ROOT, "data", "verified_100_143.txt"), "1"]))
        # Negative / tamper test: mutate alpha on a witness row and confirm verifier fails
        tampered = os.path.join(tmp, "tampered_witness.txt")
        with open(os.path.join(ROOT, "data", "verified_100_143.txt"), "r", encoding="utf-8") as f:
            first_row = f.readline().split()
        first_row[1] = str(int(first_row[1]) - 1)
        with open(tampered, "w", encoding="utf-8") as f:
            f.write(" ".join(first_row) + "\n")
        res = subprocess.run([exe, tampered, "1"], cwd=ROOT, text=True, capture_output=True)
        if res.returncode == 0:
            raise RuntimeError("Witness verifier failed negative control (accepted tampered witness)!")
        print("  PASS tampered-witness negative control")


def check_sat_farkas():
    if not shutil.which("g++"):
        raise RuntimeError("`g++` not found in PATH")
    print("[3/6] Verifying k=4,5 exact SAT + integer Farkas + DRAT proof pipeline...")
    lib_ext = ".dll" if platform.system().lower().startswith("win") else (".dylib" if platform.system().lower() == "darwin" else ".so")
    gordan_out = os.path.join(tempfile.gettempdir(), f"erdos787_gordan{lib_ext}")
    cmd = ["g++", "-O3", "-shared"]
    if not platform.system().lower().startswith("win"):
        cmd.append("-fPIC")
    cmd.extend([os.path.join(ROOT, "code", "gordan_dll.cpp"), "-o", gordan_out])
    run(cmd)
    py_out = run([sys.executable, os.path.join(ROOT, "code", "solve_k6_pos.py"), "selftest"])
    if "fp_fallbacks=0" not in py_out or "dll_exact=0" in py_out:
        raise RuntimeError(f"Unexpected solve_k6_pos.py selftest output:\n{py_out}")
    print("  PASS solve_k6_pos.py selftest (100% C++ DLL + Python int Farkas + DRAT + tamper test)")

    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "k6_pos_solver.exe" if os.name == "nt" else "k6_pos_solver")
        certs = os.path.join(tmp, "cpp_k45_certs.jsonl")
        run(["g++", "-O3", "-std=c++17", "-fopenmp", os.path.join(ROOT, "code", "k6_pos_solver.cpp"), "-o", exe])
        cpp_out = run([exe, "selftest", "--export-certs", certs])
        if "100% __int128 verified" not in cpp_out:
            raise RuntimeError("k6_pos_solver.cpp selftest did not report __int128 verification")
        audit_out = run([sys.executable, os.path.join(ROOT, "code", "solve_k6_pos.py"), "--verify-certs", certs])
        print(f"  PASS code/k6_pos_solver.cpp selftest -> {audit_out}")

    k6_archive = os.path.join(ROOT, "data", "k6_farkas_certs.jsonl.gz")
    if os.path.exists(k6_archive):
        k6_out = run([sys.executable, os.path.join(ROOT, "code", "solve_k6_pos.py"), "--verify-certs", k6_archive])
        if "count=1645192" not in k6_out or "gt8_terms=57001" not in k6_out or "PASS" not in k6_out:
            raise RuntimeError(f"Unexpected k6 certificate audit output:\n{k6_out}")
        print(f"  PASS data/k6_farkas_certs.jsonl.gz -> {k6_out}")


def check_lattices():
    if not shutil.which("g++"):
        raise RuntimeError("`g++` not found in PATH")
    print("[4/6] Compiling and running C++ lattice & finite template executables...")
    cpp_tests = [
        ("ruzsa_lattice_test.cpp", False),
        ("ruzsa_variants_test.cpp", False),
        ("test_templates_and_e7.cpp", False),
        ("test_zero_centered_dd.cpp", False),
        ("attack_k7_and_lattices.cpp", True),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        for fname, use_omp in cpp_tests:
            exe = os.path.join(tmp, fname.replace(".cpp", ".exe" if os.name == "nt" else ""))
            cmd = ["g++", "-O3", "-std=c++17"]
            if use_omp:
                cmd.append("-fopenmp")
            cmd.extend([os.path.join(ROOT, "code", fname), "-o", exe])
            run(cmd)
            out = run([exe])
            if "ERROR" in out:
                raise RuntimeError(f"Error string detected in {fname}:\n{out}")
            print(f"  PASS code/{fname}")


def check_algebra():
    print("[5/6] Verifying infinite doubling sequence and closed-form identities...")
    F = [
        -42, -26, -24, -22, -20, -18, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 26, 42,
    ]
    for d in range(6):
        k = d + 6
        assert len(F) == len(set(F)) == k * k + 3 * k - 11
        if k >= 7:
            assert len(F) > k * k + k + 1
        odds = [-(2 * j + 1) for j in range(k + 2)] + [2 * j + 1 for j in range(k + 2)]
        F = odds + [2 * x for x in F]
    for k in range(1, 7):
        n_jump = k * k + k + 2
        assert 4 * n_jump - 7 == (2 * k + 1) ** 2
    print("  PASS algebraic jump identities and F_0..F_5 doubling sizes")


def check_calibration():
    print("[6/6] Running Ruzsa calibration barrier checks (quotient scaling, cone/Freiman, separators)...")
    out = run([sys.executable, os.path.join(ROOT, "code", "verify_ruzsa_calibration.py")])
    if "'zd_hosts': 7" not in out or "'dd_hosts': 3" not in out or "'layer_cut_cases': 5" not in out:
        raise RuntimeError(f"Unexpected verify_ruzsa_calibration.py output:\n{out}")
    print(f"  PASS code/verify_ruzsa_calibration.py -> {out}")


STAGE_CHECKS = {
    "lean": check_lean,
    "witnesses": check_witnesses,
    "sat-farkas": check_sat_farkas,
    "lattices": check_lattices,
    "algebra": check_algebra,
    "calibration": check_calibration,
}


def parse_args(argv=None):
    parser = argparse.ArgumentParser(
        description="Run the full verification suite, selected stages, or selected Lean modules."
    )
    parser.add_argument(
        "--stage",
        action="append",
        choices=STAGE_ORDER,
        help="verification stage to run; repeat to select multiple stages",
    )
    parser.add_argument(
        "--lean-file",
        action="append",
        choices=LEAN_MODULES,
        metavar="MODULE",
        help="Lean module path relative to proofs/; repeat to select multiple modules",
    )
    return parser.parse_args(argv)


def run_selected_checks(stages=None, lean_files=None):
    """Run selected stages; no selectors preserve the original full suite."""
    stages = stages or []
    lean_files = lean_files or []
    full_suite = not stages and not lean_files

    if full_suite:
        selected_stages = set(STAGE_ORDER)
        selected_lean_files = None
    else:
        selected_stages = set(stages)
        selected_lean_files = list(dict.fromkeys(lean_files)) if lean_files else None
        if selected_lean_files is not None:
            selected_stages.add("lean")

    for stage in STAGE_ORDER:
        if stage not in selected_stages:
            continue
        if stage == "lean":
            check_lean(selected_lean_files)
        else:
            STAGE_CHECKS[stage]()

    if full_suite:
        print("ALL PUBLISH PACKAGE VERIFICATIONS PASSED (EXIT 0).")
    else:
        print("SELECTED VERIFICATIONS PASSED (EXIT 0).")


def main(argv=None):
    args = parse_args(argv)
    run_selected_checks(args.stage, args.lean_file)


if __name__ == "__main__":
    main()
