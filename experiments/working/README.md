# Session work log: Erdős #787 workspace

This folder contains this session's independent work on the open problem in
`../problems/asymptotic_problem.md`. Status of the open problem: **not
resolved** (it is open in the literature). Everything below is verified
evidence or explicitly labelled search evidence.

## 1. Baseline verification (fixed a real Windows bug)

`verify_all.py` crashed on Windows after the C++ SAT/Farkas stage:
`tempfile.TemporaryDirectory()` cleanup raised `PermissionError: [WinError 5]`
because the just-executed `k6_pos_solver.exe` was still locked.

Fix (three call sites in `../verify_all.py`):
`tempfile.TemporaryDirectory(ignore_cleanup_errors=True)`.

After the fix the whole suite runs green:

- Stage 1 (Lean): all 12 modules compile, including the Mathlib-backed
  `Erdos787Analytic.GraphCount`; registered theorem axiom probes use only the
  standard Lean axioms.
- Stage 2 (witnesses): `DUAL_VERIFIED rows=100` and `rows=44` for n = 1..143,
  plus the tampered-witness negative control.
- Stage 3 (SAT/Farkas): `solve_k6_pos.py selftest` (fp_fallbacks=0), C++
  `k6_pos_solver` selftest (100% __int128), all `1,645,192` archived k=6
  Farkas certificates re-verified (max_terms=21, gt8_terms=57001).
- Stage 4 (lattices): all five C++ executables pass.
- Stage 5 (algebra): doubling identities pass.
- Stage 6 (calibration): Ruzsa calibration barriers pass.

## 2. Independent audit of every Python verifier

`verify_all.py` only runs `verify_ruzsa_calibration.py`. I ran **all 19**
`code/verify_*.py` scripts (`working/audit_verifiers.py`):

```
AUDIT SUMMARY: 19/19 passed
```

Includes `verify_magnitude_shell_profile.py` (52.97 s), which re-checks the
whole shell-profile bookkeeping through hosts [1,12].

Extended range: `working/verify_magnitude_shell_profile_13.py` is the same
verifier with the host universe extended from [1,12] to [1,13]
(`range(1,13)` -> `range(1,14)`). It passes on all **16,369** positive hosts
through [1,13] (the summary's literal `max_universe: 12` label is a
hardcoded print, not the loop bound), with all parameter-case counts doubled
(vector cases 1,052,490; Caro-Wei cases 754,434; etc.).

## 3. Independent audits of frontier lemmas

Two claims from the newest frontier notes were re-checked by brute force on
random instances (exact independence numbers, not heuristics):

- Phase-concentration lemma `|S \ phases| <= (s+1) alpha` and its weighted
  form (`paper/luna_adaptive_grid_phase_barrier_2026-12-06.md`):
  `working/audit_phase_concentration.py` → 3000 instances, 0 violations.
- Filled-phase corollary `|S| <= |T| + E + h(s+1) alpha`
  (same note, eq. (8), rank 1, h = 2):
  `working/audit_filled_phase.py` → 3000 instances, 0 violations.

Sharpness probe (`working/quotient_chromatic.py`): the quotient graph is a
union of at most `s` reflection matchings. Exhaustive chromatic numbers for
all phase sets with `b' <= 14` show `chi = s+1` only when `s = 1` (a single
matching can be an edge, chi = 2); for `s >= 2` the computed maximum is
`chi <= s`. The `(s+1)` factor is thus attained: explicit example at
`s = 1`, `b' = 3`, `A = {0}`, `S = {1,2,4,5}`, `T = {3}` has
`|S \ outside-phases| = 4 = (s+1) alpha` with `alpha = 2` (verified in
`working/audit_phase_concentration.py`). Whether `s` colours always suffice
for `s >= 2` is a conjecture supported by the finite data, not proved here.

## 4. k = 7 positive feasibility (the finite open question)

Question: does a 30-element positive host with M(A) <= 7 exist? A yes would
give `n_max(7) >= 61 > 59`; a no proves `n_max(7) = 59` (with the
`n_max <= 2 n_+ + 1` reduction). This is open in the repository.

- Exact MIS solver (`working/exact_indep.py`), cross-checked against
  Lean-certified values: `M(A43) = 6`, `M(A59) = 7` (both exact in the Lean
  archive), and against brute force on random graphs.
- Local search over 30-element positive hosts (seeded by the 29-positive
  part of A59 and random hosts): best found `M = 8`; no `M <= 7` host.
  This is search evidence, not a proof. A targeted variant (moves aimed at
  maximum independent sets, `working/search_30pos_targeted.py`, 12 parallel
  seeds, ~156k iterations each = ~1.9M host evaluations) also never went
  below `M = 8`.
- Extending the certified 59-element host: `A59 + {x}` has `M = 8` for every
  `x` in [-200, 200] tested (`working/extend_a59.py`).
- The CNF encoder used by the k=7 SAT programme has many SAT models that
  are spurious (no integer host realizes the eq relation set). At leaves
  `(30,7,None,0,22)`, `(30,7,None,0,20)`, `(30,7,None,1,24)`, tens of
  thousands of CNF models were each tested with the exact real-feasibility
  check and blocked; none realized a host (budgeted runs).
- Pure-CDCL timing on the j=None wave: 30/406 leaves returned a SAT CNF
  model within 20 s; the rest did not close. CaDiCaL in this PySAT build
  cannot be interrupted, so the pilot's child-process killing is the only
  bounded option.

## 5. Lean coverage

`verify_all.py` previously checked only `GraphCount.lean` in the
Mathlib-backed project. `ConditionedGraphPair.lean` and
`ConditionedGraphBudget.lean` both build (with linter warnings only), so
they were added to `MATHLIB_LEAN_MODULES` and are now part of the suite.
`python verify_all.py --stage lean` passes all **14** modules (11 Pure Lean
standalone + 3 Mathlib-backed) and the registered theorem axiom probes
(only standard Lean axioms).

## 6. Honest status

- No new asymptotic bound was proved; the square-root-order question
  remains open.
- The k = 7 finite question was not settled; the evidence collected here
  is consistent with `n_max(7) = 59` but does not prove it.
- Verified new facts from this session: the Windows verification-suite fix,
  the 19/19 verifier audit, the two frontier-lemma brute-force audits, the
  quotient-colouring data, and the Lean coverage extension.

