# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-round6-retention2-01`
  / 2026-12-15 / Round 6 Track R6-E (subagent) /
  `experiments/next-2026-12-15/round6-retention2/`.
  Sources read first: canonical `AGENTS.md`;
  `round5-lowd-formalize/FORMALIZE-RETENTION.md` (G2a–G2d, G1, G3–G5);
  canonical `Sub573Retention.lean`; `phase4-fourier/FOURIER.md` §§1,4;
  frozen Bohr API `Sub569UyarLocal.lean` (`AddCharacter`, `doublingEquiv`,
  `phase`, `carrier/dilate`) and `Sub569UyarWindows.lean`
  (`pairedBohr_windows`, `mixing_windows`). Statement map:
  `FORMALIZE-STAGE2.md` in this folder.
- **Exact claim, quantifiers and hypotheses:**
  *G2a–G2d (proved, Lean-checked):* odd `M`, characters
  `ξ : Fin d → (ZMod M →+ AddCircle 1)`, arcs `a_j, ℓ_j` described by
  Boolean boxes `hQ`, layers `F : ℕ → Finset (ZMod M)`, and
  `alphaMid (F i) (F (i+1)) ≤ A` imply the Stage-1 recurrence
  `n_i(Q) ≤ (2^d·A)(1+n_{i+1}(Q))`
  (`boxCard_recurrence_of_sqrt_branches`: odd `M` alone supplies the
  midpoint coefficient `c` and character roots `η`). No restriction to
  intervals/APs — arbitrary finsets `F i` in `ZMod M`.
  *G1 (tail proved; assembly conditional):* finite `H`, probability
  `p`, spectrum `a γ = fourierCoeff (M•p) γ`, `D = (∑p²)/E`, `E > 0`,
  `τ ≥ 0`: `∑_{‖a‖<τ}‖ψ̂‖ ≤ τD` and `‖ψ_{S^c} x‖ ≤ τD` (proved);
  `|ψx−ψy| ≤ 3/8` under the two named hypotheses `hrep` (ψ = Fourier
  expansion with `psiCoeff`, i.e. the `psiAt`-identification/G3) and
  `hbase`/`hsmall` (`Λ₀`-box phase bound), via the Sub573 dissociated
  `Λ₀` representation. Hosts arbitrary finite abelian groups.
- **Method and reason for testing:** Discharge goals G2a–G2d of
  FORMALIZE-RETENTION §3 in the odd-`ZMod M` model at the exact Sub573
  seams (`one_step_boxCard_recurrence_of_branch_data`, `hrec` shape):
  character square roots by precomposition with the frozen
  `BohrSet.doublingEquiv.symm`; arcs as `Set.Ico` interval images in
  `AddCircle 1` with doubling preimages (2-torsion cover via
  `AddCircle.nsmul_eq_zero_iff`); same-branch midpoint identity
  `ξ(zmodMid c x y) = ηx + ηy` by interval lifts; maximal independent
  sets in `adjG`/`doubleFinset` form bounded by `alphaMid`. For G1,
  follow Sub573 spectrum conventions and FOURIER §4 normalization
  (`ψ̂ = ‖a‖²a/(ME)`), prove the tail by Parseval, and reduce the main
  oscillation to base-character phase bounds via the `Λ₀`
  `{-1,0,1}`-representation.
- **Reproduce:** working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\proofs\analytic`;
  Lean toolchain `leanprover/lean4:v4.36.0`. Command (single file,
  reused canonical/Mathlib oleans, no `lake build`):
  `lake env lean C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round6-retention2\RetentionStage2.lean`
  → exit 0, no errors, no warnings; final timed run **11.8 s** wall.
  Axiom probes: the 16 `#print axioms` lines at the end of the file
  (output saved in `compile-axioms.log`).
- **Verdict:** **Lean checked** for G2a, G2b, G2c, G2d and the assembled
  recurrence (zero `sorry`); **Lean checked** for the G1 tail bound
  (coefficient + pointwise), the `Λ₀` phase reduction, and the
  `err = 3/8` assembly **conditional** on the two named hypotheses
  `hrep`/`hbase` stated in `FORMALIZE-STAGE2.md` §5. G3 (transfer),
  G4, G5 untouched. No refutation; no numerical evidence produced.
- **Evidence:** `RetentionStage2.lean` (978 lines), SHA-256
  `E0F01E1A37536EA40BB321F09372607AF455F74C2B8DA8000536FED13F6774D7`;
  `compile-axioms.log` (all 16 probed theorems, including
  `boxCard_recurrence_of_eta_branches`, depend only on
  `[propext, Classical.choice, Quot.sound]`); statement map in
  `FORMALIZE-STAGE2.md`; hashes in `SHA256SUMS.txt`. Independent check:
  the compile above (fresh `lake env lean` process, canonical oleans
  reused, labelled as such — not a virgin build).
- **What failed, and why:** Nothing failed permanently. Development
  iteration fixes (for the record): (i) `sqrtCharacter` must be
  `noncomputable` (frozen `doublingEquiv` is); `← map_add` simp looped
  through the inverse equivalence, fixed by a single targeted rewrite;
  (ii) branch-interval arithmetic needed `branchOffset` rewritten in
  **both** lift hypotheses; (iii) `2 • θ = θ + θ` torsion classification
  via `AddCircle.nsmul_eq_zero_iff` (probe-verified API names:
  `card_nsmul_eq_zero`, `pow_lt_pow_left₀` argument order);
  (iv) G1 tail requires `τ ≥ 0` (false otherwise: empty tail filter vs
  `τD < 0`). Genuinely remaining (named hypotheses, not `sorry`s):
  `hrep` (identification of `psiCoeff` with `fourierCoeff` of Sub572
  `psiAt` — convolution-Fourier for `convAt`/`tripleAt` + G3 transfer)
  and `hbase` (existence of `Λ₀`-arc boxes with
  `δ₀ ≤ 1/(8·D·|Λ₀|)` in complex norm).
- **Retention:** Unique evidence: `RetentionStage2.lean`,
  `FORMALIZE-STAGE2.md`, this note, `compile-axioms.log` (all in this
  track folder; deterministic, regenerable by the command above).
  Probe scratch files used during development were deleted.
  Registration in `experiments/INDEX.md` deferred: this track's scope
  was explicitly the round6 folder only, and no canonical file
  (registry included) was edited.
- **Next experiment or stopping reason:** Stop this track. Successors:
  (i) prove `hrep` in the finite model (Fourier coefficients of
  `convAt`/`tripleAt` for `p : ↥(F t) → ℝ`, `F t ⊆ ZMod M`, identifying
  `E` with Sub572 `energy`) together with transfer G3, yielding
  unconditional `hoscerr` at `err = 3/8` once (ii) is supplied;
  (ii) construct `Λ₀`-arc boxes from `AddChar H ℂ` characters (bridge
  to `AddCircle` characters via `aP` in `Sub569UyarLocal`) giving
  `hbase` with `δ₀ = 1/(8·D·|Λ₀|)`; (iii) G5 hull/(★) verification.
  Integration as `Sub574RetentionStage2` is text-only in
  `FORMALIZE-STAGE2.md` §8.
