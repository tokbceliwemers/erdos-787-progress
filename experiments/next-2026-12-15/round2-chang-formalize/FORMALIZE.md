# R2-A — Formalizing Track 1 Theorem A (general-measure Chang) in Lean

Date: 2026-12-15. Track folder:
`experiments/next-2026-12-15/round2-chang-formalize/`.
Lean file: `ChangGeneral.lean` (241 lines, new file in this folder only;
no frozen file modified).

## Verdict

**COMPLETE — Lean-checked, zero `sorry`.** Track 1 Theorem A is proved in
Lean for an arbitrary probability `p` on an arbitrary finite abelian group
`G`, reusing the frozen Bernstein bound by import. `#print axioms` on the
main theorem (and all corollaries) gives only the standard three axioms
(quoted in §4).

## 1. What is proved (exact statements, `ChangGeneral.lean` lines)

Setting (line 27): `{G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]`,
same variables as frozen `BernsteinChang.lean`. `fourierCoeff` is the frozen
definition (`FiniteFourier.lean:24`):
`fourierCoeff f ψ = (card G)⁻¹ * ∑ x, f x * conj (ψ x)`.
The measure density is `fun x => (Fintype.card G : ℂ) * (p x : ℂ)` (the Lean
object `f_p = M • p` of `LOWD-CLOSE.md` §1), so
`fourierCoeff f_p γ = ∑ x, p x * conj (γ x)` — Phase 4's unnormalized
`|p̂(γ)|` (modulus; Lean uses the conjugate convention, cf.
`CHANG.md` §1 translation note). `DissociatedSet` is the frozen definition
(`ChangDissociated.lean:20`, subset sums distinct).

| Line | Declaration | Statement (essence) | Status |
|---|---|---|---|
| 33 | `exp_weighted_avg_le_avg_exp_general` | `p ≥ 0`, `∑ p = 1` ⇒ `exp (t * ∑ p·F) ≤ ∑ p·exp (t·F)` | proved |
| 49 | `fourierCoeff_measureDensity_apply_general` | `fourierCoeff (M • p) γ = ∑ x, p x * conj (γ x)` | proved |
| 65 | `bernFun_weighted_avg_general` | `a γ = ∑ p x·conj (γ x)` ⇒ `∑ x, p x * bernFun a σ x = ∑ γ∈σ, ‖a γ‖²` | proved |
| 101 | `card_mul_sum_sq_pos_general` | `∑ p = 1` ⇒ `0 < (card G) * ∑ p²` | proved |
| 124 | `sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general` | **Theorem A**: `p ≥ 0`, `∑ p = 1`, `DissociatedSet σ` ⇒ `∑ γ∈σ, ‖fourierCoeff (M • p) γ‖² ≤ 2 log (M * ∑ p²)` | **proved** |
| 198 | `card_mul_sq_le_two_mul_log_measure_general` | cardinality form: `(card σ)·η² ≤ 2 log (M·P2)` if `η ≤ ‖â γ‖` on `σ` | proved |
| 215 | `sum_norm_sq_fourierCoeff_measure_le_two_mul_log_two_add_general` | Phase-4 quoted form: `… ≤ 2 log (2 + M·P2)` | proved |
| 231 | `sum_norm_sq_fourierCoeff_measure_zmod_le_two_mul_log_general` | specialization `G = ZMod M` (`[NeZero M]`), `M` explicit | proved |

Notes on normalization/specialization:

- The bound is parametrization-independent: `σ` ranges over
  `Finset (AddChar G ℂ)`, so for `G = ZMod M` it applies verbatim to
  dissociated sets of `stdAddChar`-parametrized characters; no separate
  `stdAddChar` identification lemma is needed for the sum/cardinality forms.
- At `ρ = τ = 1/(8D)` the cardinality corollary gives
  `d ≤ 2 τ⁻² log(MP2) = 128 D² log(MP2) ≤ 128 D² log(2+MP2)`, i.e.
  Track 1's corollary with `C_Ch = 2` (`CHANG.md` §1).
- Uniform-on-`A` case: `p = 1_A/|A|` gives `MP2 = M/|A|` and recovers the
  frozen `sum_norm_sq_fourierCoeff_le_two_mul_log`, as a special case
  (not needed for the proof).

## 2. Proof structure vs the frozen pieces (roadmap discharged)

Proof of Theorem A (lines 124–193), following `CHANG.md` §2 /
`LOWD-CLOSE.md` §3.2, for arbitrary real `t`, concluded at `t = 1/2`:

| Step (paper) | Lean realization here | Frozen piece reused / replaced |
|---|---|---|
| Step 1 Bernstein at `2t`: `∑_x e^{(2t)B} ≤ M ∏ cosh((2t)|a_γ|) ≤ M exp(2t²S₁)` (`cosh u ≤ e^{u²/2}`) | line 160 `sum_exp_bern_le (a:=a) (t:=2t) hdis`; lines 161–172 cosh product bound | **Reused by import, verbatim:** `sum_exp_bern_le` (`BernsteinChang.lean:349`), and `Real.cosh_le_exp_half_sq` (used frozen at `:494`). Arbitrary coefficients `a` — no change needed. |
| Step 2 Jensen under `p`: `e^{tS₁} ≤ E_p e^{tB}`, using `E_p B = S₁` | lines 143–144: `exp_weighted_avg_le_avg_exp_general` + `bernFun_weighted_avg_general` | **New weighted analogues** replacing `exp_avg_le_avg_exp` (`:371`, uniform over `A`) and `bernFun_avg_subset` (`:400`, uniform over `A`). Jensen via `convexOn_exp.map_sum_le` with weights `p` (same pattern as frozen `:380`). `E_p B = S₁` per-character: `∑ p(a_γ γ) = a_γ·conj(a_γ)`, real part `‖a_γ‖²`. |
| Step 3 `L²` transfer: `E_p e^{tB} ≤ √(MP2)·√(E_U e^{2tB})` | squared form, lines 145–159 + 176–186: `(∑ p·e^{tB})² ≤ (∑p²)(∑e^{2tB})` by `Finset.sum_mul_sq_le_sq_mul_sq`, then Bernstein gives the extra factor `M`, i.e. `(e^{tS₁})² ≤ (MP2)·e^{2t²S₁}` | New; the squared form is algebraically identical to Track 1 Step 3 (no `√` needed) and mirrors the frozen proof's squaring trick (`BernsteinChang.lean:465–524`). |
| Conclusion | lines 187–193: `Real.log_le_log`, `log_pow`, `log_mul`, `log_exp`; at `t = 1/2`, `S₁ ≤ log(MP2) + S₁/2` | same log manipulation pattern as frozen `:517–524`. |

No use of `sum_mul_entropy_charValue_le`
(`ChangEntropyIncrement.lean:454`, arbitrary `p`) — per `CHANG.md` §2.4 the
entropy route charges only active indices, while dissociated `σ` is charged
in full by Bernstein. That lemma was read (inventory) but is not needed.

### Exact import resolution

The file starts with `import Erdos787Analytic.BernsteinChang` (line 1) and
was compiled against the canonical oleans — no lemma was copied, no proof
text was transplanted from frozen files (the cosh/log/CS glue is re-derived
in the same standard patterns; the load-bearing Bernstein factor argument is
entirely in the imported frozen module).

Invocation (cwd = canonical `proofs/analytic`, so `lake env` picks up the
pinned toolchain `leanprover/lean4:v4.36.0` and `LEAN_PATH` includes
`.lake/build/lib/lean` + Mathlib oleans):

```
lake env lean C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\round2-chang-formalize\ChangGeneral.lean
```

Single-file compile only; no `lake build` was run. The run is a fresh
`lean` process reusing the canonical staged oleans (not a from-source
rebuild of dependencies).

## 3. Compile status per lemma

Final state: **exit 0, no errors, no warnings** (after removing the
unused-section-variable warnings with `omit … in` on lines 29, 46, 60, 98).

Per-declaration (each was compiled incrementally in this order):

| Declaration | Compile evidence |
|---|---|
| `exp_weighted_avg_le_avg_exp_general` (:33) | exit 0 in first compile batch (warnings only) |
| `fourierCoeff_measureDensity_apply_general` (:49) | exit 0 after deleting a trailing `ring` that `field_simp` had made vacuous ("No goals") |
| `bernFun_weighted_avg_general` (:65) | exit 0 in first compile batch |
| `card_mul_sum_sq_pos_general` (:101) | exit 0 after fixing `Fintype.card_pos` Nonempty failure caused by over-omitting `[AddCommGroup G]` (kept it; only `[DecidableEq G]` omitted) |
| `sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general` (:124) | exit 0, first try once the helper above was fixed |
| `card_mul_sq_le_two_mul_log_measure_general` (:198) | exit 0 |
| `sum_norm_sq_…_le_two_mul_log_two_add_general` (:215) | exit 0 |
| `sum_norm_sq_…_zmod_…_general` (:231) | exit 0 (`ZMod.card M` rewrite) |
| Full file | exit 0, zero warnings (final run) |

`sorry`/`admit` scan of `ChangGeneral.lean`: no matches.

## 4. Axioms

Checked on a byte copy of the final file with `#print axioms` appended
(copy at `C:\Temp\opencode\ChangGeneralAxiomCheck.lean` during the run;
the delivered `ChangGeneral.lean` itself contains no `#print` commands),
compiled the same way, exit 0:

```
'Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos787Analytic.card_mul_sq_le_two_mul_log_measure_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_le_two_mul_log_two_add_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos787Analytic.sum_norm_sq_fourierCoeff_measure_zmod_le_two_mul_log_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Standard axioms only, per `AGENTS.md`.

## 5. What is NOT proved here (honest scope)

- **`{-1,0,1}` spanning representation** of `S_τ(p)` by a maximal
  dissociated `Λ₀` (`CHANG.md` §2.3; `LOWD-CLOSE.md` §7 row 3): not part of
  Theorem A's sum statement and not formalized in this file. The frozen
  integer-span version (`exists_maximal_dissociated_span`,
  `ChangDissociated.lean:121`) and the dissociated-modulo machinery
  (`RelativeMeasure.lean`) remain the route; the glue lemma
  `IsDissociatedModulo {0} Δ ↔ DissociatedSet Δ` is the named next step.
- No Phase-4 assembly (boxes, oscillation, W1–W3) is touched; this file
  discharges only the Chang input (`LOWD-CLOSE.md` §7 row 2).
- Integration into the canonical tree (copying the file into
  `proofs/analytic/Erdos787Analytic/` and any root-import registration) is
  a parent/integrator decision; per task scope nothing outside this folder
  was modified, and `experiments/INDEX.md` registration is likewise left
  to the integrator.

## 6. Blockers encountered (all resolved; none remaining)

1. Import resolution: none — `lake env lean` from `proofs/analytic`
   resolved `Erdos787Analytic.BernsteinChang` against canonical oleans
   on the first compile.
2. `field_simp` closed its goal, leaving a spurious `ring` ("No goals"):
   removed.
3. `Fintype.card_pos` needs a `Nonempty G` instance; an `omit
   [AddCommGroup G]` on the positivity helper removed the instance
   source: fixed by omitting only `[DecidableEq G]`.
4. Axiom-check copy via PowerShell `Get-Content -Raw | Out-File -Encoding
   utf8` introduced a BOM that broke parsing ("expected token"); redoing
   it with a byte copy (`Copy-Item`) + ASCII append gave the clean result
   in §4. (The delivered file was never affected; it recompiled clean.)

No step blocked >30 min; no lemma was isolated as conditional.
