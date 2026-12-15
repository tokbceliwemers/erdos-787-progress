# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round3-chang-integrate-01
  / 2026-12-15 / R3-A subagent / Round 3, Track R3-A (integrate the
  formalized general-p Chang theorem; formalize W1). Folder:
  `experiments/next-2026-12-15/round3-chang-integrate/`. All writes by
  this track are in this folder only; no canonical `proofs/` file,
  `verify_all.py`, or frozen release was modified (integration is
  proposal-only, for main-agent review).
- **Exact claims, quantifiers and hypotheses:**
  1. *Chang candidate:* the Round 2 statement verbatim — for every
     finite abelian `G`, every probability `p : G → ℝ`, every
     dissociated `σ`, `∑_{γ∈σ} ‖fourierCoeff (M • p) γ‖² ≤
     2 log (M ∑ p²)` plus its three corollaries (cardinality,
     `log(2+MP2)`, `ZMod M` forms). No statement changed.
  2. *W1 (full proof):* for `{G} [AddCommGroup G] [DecidableEq G]`,
     `X Y T : Finset G`, `A : ℕ`, `0 < A`, `alphaTarget X T ≤ A`
     (resp. `alphaMid X Y ≤ A` with `T = 2Y`), every
     `p : ↥X → ℝ` with `∀ x, 0 ≤ p x` and `∑ x, p x = 1`:
     `1/A ≤ ∑ x, p x² + ∑ s∈T, convAt p s`
     (resp. `1/A ≤ ∑ p² + ∑ y∈Y, convAt p (y+y)`), where `convAt` is
     the ordered convolution on `↥X` and `alphaTarget`/`alphaMid` are
     the independence numbers of the sum/midpoint graphs defined in
     the file. This is CAPACITY.md §1 W1 (midpoint form) and its
     Correction-C1 sum-target variant, in the generality that the
     proof actually needs (no torsion-freeness/injectivity).
- **Method and reason for testing:** (1) Promote the Round 2
  zero-`sorry` file to a canonical-module candidate
  (`Sub570ChangGeneral`) with a kernel-style namespace audit against
  `Sub569*` (root names), `Sub441*` (nested names) and the frozen
  core modules (plain `Erdos787Analytic`), then re-verify by
  single-file compile + axiom probe. (2) Formalize W1 by cloning
  CAPACITY.md §1.1–1.2: ordered Motzkin–Straus via the mass-transfer
  endpoint identity, with CAPACITY's compactness maximizer replaced
  by strong induction on support size (finite termination, no
  topology), clique case by Cauchy–Schwarz, assembly with diagonal
  separated/dropped; graph setting aligned to the frozen `Edge442`
  subtype/sum predicate. Reason: the Phase-4 low-D retention theorem
  quotes both general-p Chang and the W1–W3 package as paper inputs;
  Round 2 discharged Chang in scratch form, so canonical integration
  is the successor step, and W1 is the first W-lemma to formalize.
- **Reproduce:** Working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\proofs\analytic`
  (pinned toolchain `leanprover/lean4:v4.36.0`, `LEAN_PATH` to
  canonical oleans). Single-file compiles only, no `lake build`;
  fresh `lean` processes reusing staged oleans:
  ```
  lake env lean …\round3-chang-integrate\integration-candidate\Sub570ChangGeneral.lean   (exit 0, no warnings)
  lake env lean …\round3-chang-integrate\W1Formalize.lean                                  (exit 0, no warnings)
  ```
  Axiom checks: byte copies of each file with `#print axioms` lines
  appended (throwaway copies under `C:\Temp\opencode\` during the
  runs: `Sub570AxiomCheck.lean`, `W1AxiomCheck.lean`), same command,
  both exit 0.
- **Verdict:** **Both Lean-checked (proved).** Candidate: exit 0,
  zero `sorry`/`admit`, axioms `[propext, Classical.choice,
  Quot.sound]` only (main theorem + 3 corollaries). W1: **full**
  proof (generic ordered Motzkin–Straus, sum-target and midpoint
  W1, real-`Ar` variant), exit 0 zero warnings, zero
  `sorry`/`admit`/`native_decide`, same standard axioms only.
  Lemma-by-lemma status and line numbers: `FORMALIZE.md` §3.
  Registration diffs for the candidate (aggregator import,
  `MATHLIB_LEAN_MODULES`, axiom probes) are proposed in
  `INTEGRATE.md` §3 and were **not applied**.
- **Evidence:**
  - `integration-candidate/Sub570ChangGeneral.lean` — candidate,
    header-only diff vs Round 2 source (`60641902…`, recomputed),
    candidate SHA-256 in `SHA256SUMS.txt`.
  - `W1Formalize.lean` (726 lines) — full W1 proof, SHA-256 in
    `SHA256SUMS.txt`.
  - `INTEGRATE.md` — namespace decision, exact registration diffs,
    import-graph impact, integrator checklist.
  - `FORMALIZE.md` — integration plan summary, W1 setting/proof
    mapping to CAPACITY.md, per-lemma compile status, honest scope.
  - Frozen-tree search record: `grep Motzkin|Straus` over `proofs/`
    — no matches (no reusable frozen MS lemma); `TuranConflict`'s
    Turan edge bound and `Sub441GraphInd` are not applicable to the
    weighted bound (`FORMALIZE.md` §3.2).
- **What failed, and why:** No proof step blocked; the full W1 proof
  completed, so no partial/conditional deliverable was needed.
  Transient, resolved Lean issues only: `convAt` binder type
  inference (`x : G` vs `x : ↥X`) fixed by annotation; `subst`
  eliminating `v` in indicator lemmas fixed by rewriting; a `simp`
  max-recursion in an indicator flip fixed with
  `ite_eq_left/right`; `Finset.sum_subset` argument names and an
  `X.attach` vs `univ` sum-atom mismatch fixed; unused-section-
  variable warnings removed with `omit … in`. Detail:
  `FORMALIZE.md` §5. Round 2's transient issues are recorded in the
  Round 2 folder and were not repeated (byte-copy + ASCII-append
  axiom-probe method reused).
- **Retention:** The five deliverables in this folder are the unique
  evidence (`Sub570ChangGeneral.lean` candidate, `W1Formalize.lean`,
  `INTEGRATE.md`, `FORMALIZE.md`, this record), pinned by
  `SHA256SUMS.txt`. Regenerate/verify by the single-file compiles
  above against canonical oleans. The `C:\Temp\opencode\` axiom-check
  copies are reproducible by appending the `#print axioms` lines
  quoted in `INTEGRATE.md` §4 / `FORMALIZE.md` §3 and are not retained
  evidence. The canonical tree was not touched: `git status` at
  delivery shows no modified tracked files.
- **Next experiment or stopping reason:** Stopping reason: task
  complete. Successors for the main agent/integrator: (a) apply
  `INTEGRATE.md` §3/§6 (copy candidate, 3 registration snippets,
  single-module `lake build` + probe, `experiments/INDEX.md`
  registration); (b) decide whether to adopt `W1Formalize.lean` as a
  canonical `SubNNN` module (same registration pattern); (c) formalize
  W2/W3 and the `{-1,0,1}` spanning glue for Chang
  (Round 2 `FORMALIZE.md` §5) if Phase-4 assembly is pursued in Lean.
