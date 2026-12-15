# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-round7-retention3-01`
  / 2026-12-15 / Round 7 Track R7-E (subagent) /
  `experiments/next-2026-12-15/round7-retention3/`.
  Sources read first: canonical `AGENTS.md`;
  `round6-retention2/FORMALIZE-STAGE2.md` (G1 tail proved; `err = 3/8`
  assembly conditional on `hrep`, `hbase`/`hsmall`);
  `track4-lowD-close/LOWD-CLOSE.md` §§5.2–5.4 (transfer `M > R₀ + 2R_t`,
  `(★)`, `(H_hull)`); canonical `Sub573Retention.lean` (Stage-1
  interfaces, `exists_dissociated_span_and_chang_bound`),
  `Sub574RetentionStage2.lean` (branch recurrence discharged;
  `norm_mainFun_sub_le_one_eighth_of_rep`), `Sub572W2W3.lean`
  (`psiAt`, `tripleFinset`, `w3_certificate`), `FiniteFourier.lean`,
  `Sub571W1.lean` (`alphaMid`). Statement map: `FORMALIZE-STAGE3.md`
  in this folder.
- **Exact claim, quantifiers and hypotheses:**
  *G1a (proved):* finite `H`, `X ⊆ H` finset, `p : ↥X → ℝ`,
  `0 < energy X p`: `fourierCoeff (psiAt p ·) γ = psiCoeff (extProb p)
  (energy X p) γ` exactly — normalizations of `FiniteFourier`, Sub572
  and Sub574 align with **no conversion factor**; hence Sub574's
  `hrep` holds for `ψ = psiAt p`, `ψ`-coefficients `psiCoeff`, `E =
  energy X p`.
  *G1b (proved modulo named Stage-1 interfaces):* with `Λ₀` from
  Sub573/Sub574 at `τ = 1/(8D)`, `D = (∑ (extProb p)²)/E`, and any
  `L ≥ 16π·D·|Λ₀|`, points in one `L`-arc box over `Λ₀` satisfy
  `‖γx − γy‖ ≤ 2π/L` (`γ ∈ Λ₀`) and `|psiAt p x − psiAt p y| ≤ 3/8`;
  with `hcover`, `hrec`, `hloss` (all explicit) the Stage-1 conclusion
  `5|F₀|/16 ≤ capacityW (F_t)` follows. Hosts: arbitrary finite abelian
  `H` for G1a/G1b.
  *G3 (proved):* for `X, Y` in an interval of length `≤ (M−1)/2`-sum-range
  (`2(hi−lo) < M`), cast `ℤ → ZMod M` preserves midpoints, `energy`,
  `tripleAt`, `psiAt` (pushforward `p`), and `alphaMid`.
  *G5 (proved):* the LOWD-CLOSE `(★)` inequality eventually under
  `d ≤ 128D₀²Δ_A`, `L ≤ 2048πD₀³Δ_A + 2`, `t, log A = O(log λ)`, and
  `Δ_A = o(λ/log λ)` (explicit `∀ε>0` form), `λ = log(2N)`.
- **Method and reason for testing:** Discharge the three Stage-2
  remaining interfaces named in `FORMALIZE-STAGE2.md` §5 (G1 `hrep` +
  `hbase`), G3 (transfer, needed to even state `hrep` for integer
  layers), and G5 (hull `(★)`, the third Stage-1 interface). G1a by
  finite-sum rearrangement of the triple convolution against
  `conj γ` (the `t`-sum collapses to `t = x+y−z`). G1b by lifted
  complex arcs `e^{2πir}` with the chord bound
  `‖e^{iθ}−1‖² = 4sin²(θ/2) ≤ θ²`, and a **pairwise** (box-local)
  replacement of Sub574's global-`hbase` assembly — Sub574's
  `hbase : ∀ x y` is stronger than boxes give and stronger than
  Sub573's `hoscerr` needs. G3 by cast-injectivity on intervals/sums
  (`ZMod.intCast_eq_intCast_iff_dvd_sub` + bounds) and reindexing
  along the subtype-image equivalence. G5 by explicit real-analysis
  with the quarter-root log bound, avoiding `Filter` asymptotics.
- **Reproduce:** working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\proofs\analytic`;
  Lean toolchain `leanprover/lean4:v4.36.0`. Command (single file,
  reused canonical/Mathlib oleans, no `lake build`):
  `lake env lean C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round7-retention3\RetentionStage3.lean`
  → exit 0, no errors, no warnings; final timed run **29.9 s** wall.
  Axiom probes: the 30 `#print axioms` lines at the end of the file
  (output saved in `compile-axioms.log`).
- **Verdict:** **Lean checked** for G1a (`hrep` discharged exactly),
  the G1b arc-box phase bound + pairwise `3/8` assembly + capstone
  (modulo the explicit Stage-1 interfaces `hcover`/`hrec`/`hloss`),
  G3 (transfer, with the sharp sum-range hypothesis), and the G5
  analytic `(★)` chain (modulo its explicit paper inputs
  `MP2 ≤ X_t`, `t, log A = O(log λ)`, `Δ = o(λ/log λ)`). No
  refutation; no numerical evidence produced. Remaining explicit
  hypotheses are listed in `FORMALIZE-STAGE3.md` §§2–5 — none hidden,
  no `sorry`.
- **Evidence:** `RetentionStage3.lean` (1501 lines), SHA-256 in
  `SHA256SUMS.txt`; `compile-axioms.log` (all 30 probed theorems
  depend only on `[propext, Classical.choice, Quot.sound]`, two on
  `[propext, Quot.sound]`); statement map in `FORMALIZE-STAGE3.md`;
  hashes in `SHA256SUMS.txt`. Independent check: the compile above
  (fresh `lake env lean` process, canonical oleans reused, labelled
  as such — not a virgin build). `git status --porcelain` shows only
  untracked `round7-*` folders: no canonical file modified.
- **What failed, and why:** Development iteration fixes (for the
  record): (i) `λ` cannot be a binder name in Lean 4 (reserved fun
  token) — renamed to `lam` throughout §G5; (ii) rewriting inside
  `ite` conditions breaks the `Decidable` instance — term-equality
  proofs in §G3 use the `e`-coe form of the condition instead of
  simp-normalizing it; (iii) `congr 1`'s discharger emits a stray
  `ring_nf` info diagnostic (exit 0, but noisy) — replaced by an
  explicit argument-equality rewrite; (iv) `nlinarith` timeouts in
  §G5 from the large local context — replaced by `linarith only`
  with explicit hypothesis lists. Genuinely remaining (named
  hypotheses, not `sorry`s): `hcover` for `arcBoxQ` (real-lift/floor
  index existence — elementary, not formalized here), the
  `inArc`↔`inArcC` bridge for `hrec`, and the paper inputs to `(★)`
  (`MP2 ≤ X_t`, `t, log A = O(log λ)`, `(H_hull)`).
- **Retention:** Unique evidence: `RetentionStage3.lean`,
  `FORMALIZE-STAGE3.md`, this note, `compile-axioms.log` (all in this
  track folder; deterministic, regenerable by the command above).
  Bisect scratch files used during development were written to
  `C:\Temp\opencode\` (outside the repo) and are not evidence.
  Registration in `experiments/INDEX.md` deferred: this track's scope
  was explicitly the round7 folder only, and no canonical file
  (registry included) was edited.
- **Next experiment or stopping reason:** Stop this track.
  Successors: (i) formalize `hcover` for `arcBoxQ` (real lifts of
  unit values + `Nat.floor`) and the `inArc`↔`inArcC` bridge so
  Sub574's `hrec` applies to `arcBoxQ` boxes verbatim; (ii) instantiate
  §G3+§G5+G1b in the `ZMod M` model with odd `M > 2R₀ + 2R_t` (see the
  sharpness note in `FORMALIZE-STAGE3.md` §3) to obtain Theorem R
  under `(H_hull)` with all interfaces discharged except the paper
  inputs `MP2 ≤ X_t` and `Δ = o(λ/log λ)`; (iii) integrate as
  `Sub575RetentionStage3` (text-only proposal in
  `FORMALIZE-STAGE3.md` §7).
