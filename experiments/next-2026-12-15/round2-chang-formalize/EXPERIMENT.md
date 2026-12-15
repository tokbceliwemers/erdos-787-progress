# Erdős #787 experiment record

- **ID / date / investigator / track:** 2026-12-15-round2-chang-formalize-01
  / 2026-12-15 / R2-A subagent / Round 2, Track R2-A (general-measure Chang
  formalization). Folder:
  `experiments/next-2026-12-15/round2-chang-formalize/`.
- **Exact claim, quantifiers and hypotheses:** For every finite abelian
  group `G` (`[AddCommGroup G] [Fintype G] [DecidableEq G]`), every
  `p : G → ℝ` with `∀ x, 0 ≤ p x` and `∑ x, p x = 1`, and every
  `σ : Finset (AddChar G ℂ)` with `DissociatedSet σ` (frozen definition,
  `ChangDissociated.lean:20`):
  `∑ γ ∈ σ, ‖fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ‖^2
   ≤ 2 * Real.log ((Fintype.card G : ℝ) * ∑ x, p x^2)`.
  This is Track 1 Theorem A (`track1-chang/CHANG.md` §1–2) in the frozen
  Lean normalization (`fourierCoeff`, `FiniteFourier.lean:24`). Corollaries:
  cardinality form, `log(2+MP2)` form, and `G = ZMod M` specialization.
- **Method and reason for testing:** Bernstein exponential argument per
  `CHANG.md` §2: weighted Jensen under `p` + `p`-average of `bernFun`
  equals `S₁` + squared Cauchy–Schwarz transfer, reusing frozen
  `sum_exp_bern_le` (`BernsteinChang.lean:349`) verbatim by import.
  Reason: the Phase-4 low-D theorem quoted general-measure Chang as
  unverified; `LOWD-CLOSE.md` §7 row 2 named this exact formalization as
  the successor target.
- **Reproduce:** Working directory
  `C:\Users\skaya\Desktop\math\erdos-787-progress\proofs\analytic`
  (canonical; gives `lake env` the pinned toolchain
  `leanprover/lean4:v4.36.0` and `LEAN_PATH` to canonical
  `.lake/build/lib/lean`). Single-file compile, no `lake build`:
  `lake env lean C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round2-chang-formalize\ChangGeneral.lean`
  Final run: exit 0, no errors, no warnings (fresh `lean` process reusing
  canonical staged oleans; dependencies not rebuilt; runtime not
  separately timed). Axiom check: byte copy of the file with
  `#print axioms` appended, same command, exit 0.
- **Verdict:** **Lean checked (proved).** Complete proof, zero
  `sorry`/`admit`, `#print axioms` = `[propext, Classical.choice,
  Quot.sound]` only for the main theorem and all corollaries. Details and
  per-lemma compile status: `FORMALIZE.md`.
- **Evidence:**
  - `ChangGeneral.lean` (this folder), SHA-256 in `SHA256SUMS.txt`.
  - `FORMALIZE.md` (this folder): exact statements, frozen-piece mapping,
    compile/axiom evidence.
  - Frozen ingredient read and imported, not modified:
    `proofs/analytic/Erdos787Analytic/BernsteinChang.lean`
    (`sum_exp_bern_le:349`, `exp_avg_le_avg_exp:371`,
    `bernFun_avg_subset:400`, uniform Chang `:447`).
  - Independent check: the `#print axioms` run described above (standard
    axioms only) plus a `sorry`/`admit` text scan (no matches).
- **What failed, and why:** Three transient, resolved issues only:
  (1) spurious `ring` after `field_simp` closed its goal — removed;
  (2) `Fintype.card_pos` `Nonempty G` failure after over-omitting
  `[AddCommGroup G]` on the positivity helper — omit only
  `[DecidableEq G]`; (3) a PowerShell UTF-8 BOM corrupted a throwaway
  axiom-check copy — redone by byte copy. No proof step blocked; nothing
  was left as a conditional lemma. The `{-1,0,1}` spanning representation
  was out of scope for Theorem A and is not claimed (see `FORMALIZE.md` §5).
- **Retention:** `ChangGeneral.lean` is the unique evidence (new file,
  only in this folder); `FORMALIZE.md` and this record are its notes;
  `SHA256SUMS.txt` pins all three. Regenerate/verify by the single-file
  compile above against the canonical frozen oleans. The throwaway
  axiom-check copy under `C:\Temp\opencode\` is reproducible from
  `ChangGeneral.lean` by appending the four `#print axioms` lines quoted
  in `FORMALIZE.md` §4 and is not retained evidence.
- **Next experiment or stopping reason:** Stopping reason: task complete.
  Successors: (a) integrator may promote `ChangGeneral.lean` into
  `proofs/analytic/Erdos787Analytic/` and register this experiment in
  `experiments/INDEX.md` (both outside this track's write scope);
  (b) formalize the `{-1,0,1}` spanning glue (`IsDissociatedModulo {0}`
  vs `DissociatedSet`) if Phase-4 box assembly is pursued in Lean.
