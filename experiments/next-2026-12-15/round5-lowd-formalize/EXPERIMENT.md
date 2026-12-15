# Erdős #787 experiment record

- **ID / date / investigator / track:** `2026-12-15-round5-lowd-formalize-01`
  / 2026-12-15 / Round 5 Track R5-E (subagent) /
  `experiments/next-2026-12-15/round5-lowd-formalize/`.
  Sources read first: canonical `AGENTS.md`;
  `track4-lowD-close/LOWD-CLOSE.md` (Theorem R);
  `round4-w2w3/FORMALIZE-W2W3.md` + canonical `Sub572W2W3.lean`;
  `round2-chang-formalize/ChangGeneral.lean` + canonical
  `Sub570ChangGeneral.lean`; canonical `Sub571W1.lean`;
  `overnight-2026-12-15/phase4-fourier/FOURIER.md` §§1–5;
  canonical `ChangDissociated.lean`, `RelativeMeasure.lean`,
  `Sub569UyarLocal.lean` (Bohr API survey). Statement map:
  `FORMALIZE-RETENTION.md` in this folder.
- **Exact claim, quantifiers and hypotheses:**
  *Stage 1 (proved, Lean-checked):* for `[AddCommGroup G] [DecidableEq G]`,
  layers `F : ℕ → Finset G`, Boolean boxes `Q : ι → G → Bool`, finite
  `𝒬`, `t d A : ℕ`, `c0 ≥ 0`, and a minimizer `p` of Sub572 `energy` on
  `F t`, **assuming** (i) cover `∀ x ∈ F 0, ∃ q ∈ 𝒬, Q q x`,
  (ii) per-box recurrence `∀ i < t ∀ q ∈ 𝒬, n_i(q) ≤ (2^d·A)(1+n_{i+1}(q))`,
  (iii) oscillation `c0 ≤ psiAt p x` on `F₀`-points of good boxes:
  `c0·(N − |𝒬_bad|·S_t)_+ ≤ capacityW (F t)`, `S_t = lossSum (2^d·A) t`
  (`= Σ_{k=1}^t (2^d A)^k`, proved). Corollaries: total-box form;
  `c0 = 5/8` + numeric/★-log loss `≤ N/2` ⇒ `5N/16 ≤ W(F_t)`;
  oscillation-`err` form (`c0 = 1−err`, `ψ ≥ 1` imported).
  *Stage 2 (proved abstract core):* domination fibre-counting and
  branch-summed one-step recurrence from explicit branch data; `ZMod M`
  midpoint `c·(x+y)` doubling/injectivity and existence of `c` for odd `M`.
  The `η`-branch **construction** is not in Lean (goals G2a–G2d in
  `FORMALIZE-RETENTION.md` §3).
  *Stage 3 (proved, Lean-checked):* for finite `[Fintype H]`, probability
  `p`, `τ ≥ 0`: ∃ maximal dissociated-modulo-`{0}` `Λ₀` in the
  `τ`-large spectrum of `p`, `DissociatedSet Λ₀`, every spectrum
  character a `{-1,0,1}`-combination of `Λ₀`, and both Sub570 Chang
  bounds; corollary `d ≤ 128·D₀²·log(2+MP2)` at `τ = 1/(8D*)`.
  Hosts are arbitrary (general `G`/`H`); no interval/AP restriction.
  Chain hypotheses (`α_i ≤ A`, halving ratios, `D_low ≤ D0`, dense hull)
  are upstream of the interface hypotheses (ii)/(iii)/`(★)`, classified
  in `FORMALIZE-RETENTION.md` §6; goals G1–G5 there are paper-only.
- **Method and reason for testing:** Stage the paper proof of Theorem R
  at its exact seams: analysis (recurrence proof, Fourier oscillation)
  stays as named interface hypotheses; everything downstream
  (unrolling, bad-box counting, `ψ`-mass combination, `(★)` arithmetic,
  domination counting, Chang dimension) is proved in Lean against the
  integrated Sub570/Sub571/Sub572 oleans. Stage 3 additionally closes
  the `{-1,0,1}`-spanning glue (`IsDissociatedModulo {0} ⇒
  DissociatedSet`) flagged in LOWD-CLOSE §7.
- **Reproduce:** working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\proofs\analytic`;
  Lean toolchain `leanprover/lean4:v4.36.0` (`lake env lean --version`
  confirms). Command (single file, reused canonical/Mathlib oleans, no
  `lake build`, no parallel/fresh build — canonical oleans for
  `Sub570ChangGeneral`, `Sub571W1`, `Sub572W2W3`, `RelativeMeasure`
  pre-existed `2026-12-15`):
  `lake env lean C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round5-lowd-formalize\RetentionFormalize.lean`
  → exit 0, no errors, no warnings; final timed run **19.2 s** wall
  (Stopwatch around the process; peak disk not measured, no build
  artifacts written outside canonical `.lake` reads). Axiom probes are
  the 11 `#print axioms` lines at the end of the same file.
- **Verdict:** **Lean checked** for Stage 1 (complete conditional
  implication, zero `sorry`), Stage 2 abstract domination/branch core
  and `ZMod` midpoint fragment, and Stage 3 in full. **Conditional**
  (named interface hypotheses, paper-proved upstream) for: `η`-branch
  construction (G2a–G2d), Fourier oscillation (G1), `ℤ→ZMod M`
  transfer (G3), `D_low` attainment phrasing (G4), hull/`(★)`
  asymptotics (G5). No refutation; no numerical evidence produced.
- **Evidence:** `RetentionFormalize.lean` (745 lines), SHA-256
  `0CB931106BCEDB92A66919CD2B5A349ADFF67B5E15A6E10F50B5F0BF79B9D8B0`;
  full statement map + hypothesis classification +
  integration proposal in `FORMALIZE-RETENTION.md`;
  `SHA256SUMS.txt` in this folder. Axiom probe output (final run):
  all 11 probed theorems depend only on
  `[propext, Classical.choice, Quot.sound]`, except `boxCard_unroll`
  with `[propext, Quot.sound]`. Independent check: the compile above
  itself (fresh `lake env lean` process, canonical oleans reused,
  labelled as such — not a virgin build). Assumptions: interface
  hypotheses listed above; canonical imports used as stated in source.
- **What failed, and why:** No Lean proof step failed permanently.
  Iteration fixes during development (for the record): (i) `max`
  parenthesisation in the positive-part statements; (ii) `ZMod` inverse
  of `2`: `(2 : ZMod M) ≠ 0` does **not** imply `2·2⁻¹ = 1` for composite
  `M` (e.g. `M = 6`), so the midpoint was reformulated with an explicit
  coefficient `c`, `2·c = 1` (exists iff `2` is a unit, via
  `ZMod.isUnit_iff_coprime`); (iii) `Finset.card_le_card_of_injOn`
  goals arrive with `Set` coercions (fixed via `Finset.mem_coe`).
  The genuinely unformalized steps are the paper's `η`-branch
  construction (G2a–G2d: character square roots, arc/doubling-preimage
  bookkeeping, interval-lift midpoint lemma, maximal independent sets
  in branches) and the Fourier oscillation/transfer/hull estimates
  (G1, G3, G5) — precise goals quoted in `FORMALIZE-RETENTION.md`
  §§3, 5. These are interface hypotheses in the proved theorems, not
  hidden `sorry`s.
- **Retention:** Unique evidence: `RetentionFormalize.lean`,
  `FORMALIZE-RETENTION.md`, this note (all in this track folder; a
  pre-log-corollary backup of the `.lean` was kept outside the repo at
  `C:\Temp\opencode\RetentionFormalize.v1.lean` during development and
  is superseded by the final file). Deterministic generated outputs:
  compile stdout (axiom probes) and `SHA256SUMS.txt`, regenerable by
  the command above. No canonical file was modified
  (`git status --porcelain` on `proofs/analytic/Erdos787Analytic`
  clean; only the new track folder untracked).
- **Next experiment or stopping reason:** Stop this track. Successors:
  (i) discharge (G2a)–(G2d) in the odd-`ZMod M` model feeding
  `one_step_boxCard_recurrence_of_branch_data` (needs arc/lift API —
  assess frozen `BohrSet.phase` lemmas); (ii) Fourier tail + main
  oscillation (G1) from Stage-3 `Λ₀` to get `hoscerr` with `err = 3/8`;
  (iii) transfer (G3) + hull `(★)` verification (G5). Integration as
  proposed `Sub573Retention` is text-only in `FORMALIZE-RETENTION.md` §8.
