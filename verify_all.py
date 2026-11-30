import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.abspath(__file__))

LEAN_MODULES = [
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
]

AXIOM_PROBES = [
    "Erdos787AsymptoticClosure.dd_same_coset_drop",
    "Erdos787AsymptoticClosure.ddVecs_sum_avoiding_bound",
    "Erdos787AsymptoticClosure.ddIntSet_props",
    "Erdos787AsymptoticClosure.dd5_count_l37_eq",
    "Erdos787AsymptoticClosure.box8_sum_eq_ddCountAux",
    "Erdos787AsymptoticClosure.ddCountAux_le_ddVecs",
    "Erdos787AsymptoticClosure.dd_beats_quadratic_explicit",
    "Erdos787AsymptoticClosure.ruzsa_beats_quadratic_explicit",
    "Erdos787AsymptoticClosure.ruzsa_quasipolynomial_nat",
]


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


def check_lean():
    if not shutil.which("lean"):
        raise RuntimeError("`lean` not found in PATH")
    print(f"[1/6] Compiling all {len(LEAN_MODULES)} Pure Lean 4 standalone modules and auditing axioms...")
    for mod in LEAN_MODULES:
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
        out = run(["lean", p])
        audit_standard_axioms(out)
        print(f"  PASS proofs/{mod}")

    with tempfile.TemporaryDirectory() as tmp:
        with open(os.path.join(ROOT, "proofs", "AsymptoticClosureStandalone.lean"), "r", encoding="utf-8") as f:
            src = f.read()
        probe = src + "\n" + "\n".join(f"#print axioms {thm}" for thm in AXIOM_PROBES) + "\n"
        probe_path = os.path.join(tmp, "audit_axioms.lean")
        with open(probe_path, "w", encoding="utf-8") as f:
            f.write(probe)
        out = run(["lean", probe_path])
        audit_standard_axioms(out, require_lines=True)
        print("  PASS axiom audit (only [propext, Classical.choice, Quot.sound])")

    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(ROOT, "proofs", "MixedRadixParityCounterexampleStandalone.lean")
        with open(src, "r", encoding="utf-8") as f:
            src_txt = f.read()
        probe = src_txt + "\n" + "\n".join(
            [
                "#print axioms Erdos787MixedRadixCounterexample.pair_values_are_distinct_and_in_host",
                "#print axioms Erdos787MixedRadixCounterexample.pair_sum_is_not_in_any_layer",
            ]
        ) + "\n"
        probe_path = os.path.join(tmp, "audit_mixed_radix_axioms.lean")
        with open(probe_path, "w", encoding="utf-8") as f:
            f.write(probe)
        out = run(["lean", probe_path])
        audit_standard_axioms(out, require_lines=True)
        print("  PASS mixed-radix counterexample axiom audit")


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


if __name__ == "__main__":
    check_lean()
    check_witnesses()
    check_sat_farkas()
    check_lattices()
    check_algebra()
    check_calibration()
    print("ALL PUBLISH PACKAGE VERIFICATIONS PASSED (EXIT 0).")
