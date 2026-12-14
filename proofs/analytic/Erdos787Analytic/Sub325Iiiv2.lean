import Erdos787Analytic.Sub314Iiiv
import Erdos787Analytic.Sub322KmRecord2

/-!
# Sub270 — (iii-V) weighted span bound: necessary `β`, span-`χ` gain,
# conditional weighted bound, and the `β > 64/65` terminal branch

Scratch only: `C:\Temp\opencode\sub270_iiiv2.lean`.  No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`.  Verify with
`lake env lean C:\Temp\opencode\sub270_iiiv2.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Target, verbatim (Sub310 `hVrel`, `c₀ = 1/64` form used by Sub322
`RelPerStep269`): at every regular `ρ' ∈ [floor265 Γ ρ τ₀ X, 2·floor265]`,
`B' = Bohr(insert χ Γ, ρ')`, `Γ = univ.image γ`,

`(|G|/|B|)(1+1/64) ≤ ∑ ψ, ‖relCoeff264 X ψ‖² ‖μ̂_{B'}ψ‖² =: W270 X B'`.

What is proved here (namespace `Erdos787Analytic.Sub325Iiiv2`):

* §A Parseval identity `weightedSum270_eq_dens_sq270` (Sub127
  `sum_sq_dens127_mu`) and the total bound `weightedSum270_le`
  (`W ≤ |G|/|X|`).
* §B `(iii-β)` is **necessary**, not an extra sufficient hypothesis:
  `(iii-V)` at `c₀` forces `β := |X|/|B| ≤ 1/(1+c₀)`
  (`beta_le_of_weighted_ge270`); at `1/64`, `β ≤ 64/65`.  Contrapositively
  `β > 64/65 ⇒ W < (|G|/|B|)(1+1/64)` for every nonempty `B'`
  (`not_weighted_ge270_of_beta_gt270`): in the `β > 64/65` regime (iii-V)
  is *false*, so no proof of unconditional (iii-V) can exist there.
* §C span-`χ` gain, operationally: `spanChars268 γ ⊆ spanChars268 (snoc γ χ)`,
  `χ ∈ span(snoc) \ span(γ)`, hence
  `∑_{spanγ}‖rel‖² + τ₀² ≤ ∑_{span(snoc)}‖rel‖²` and
  `chiSq γ X + τ₀² ≤ chiSq (snoc γ χ) X`
  (Sub314 `spanSum_eq_chiSq_add_one268` for `γ` and `snoc γ χ`), plus
  `|G|/|B| + τ₀² ≤ ∑_{span(snoc)}‖rel‖²` (Sub314 `spanMass_ge268`).
* §D the χ-diagonal term `≥ τ₀²/4` for `ρ' ≤ 1/2` (Sub310 §G closeness,
  for `χ` itself only), the core reduction
  `(∑_{spanγ} weighted) + τ₀²/4 ≤ W`, and two conditional forms of (iii-V):
  `weighted_ge270_general` (conclusion `R + τ₀²/4 ≤ W`, i.e. (iii-V) with
  the explicit `c₀₂₇₀ = τ₀²·|B|/(4|G|)`) under the explicit weighted
  span-Γ modelling hypothesis (iii-W270)
  `R ≤ ∑_{ψ∈spanγ}‖rel‖²‖μ̂_{B'}ψ‖²`, and `weighted_ge270` (the `1/64`
  form, with (iii-β) `β ≤ 64/65` explicit) under the explicit excess form
  of (iii-W270).  `weighted_ge270_of_uniform270` records the uniform-weight
  route (`m ≤ ‖μ̂_{B'}ψ‖²` on all of `span(snoc)`) and
  `quarter_weight_cannot_close270` proves that route with the
  `1/2`-closeness weight `m = 1/4` can never close at `c₀ = 1/64`
  (as Sub314 §2 already shows closeness on span powers is false,
  `γ²⁵` weight `1/13²` in `ZMod 100`).  So (iii-β) alone is *not*
  sufficient for (iii-V); (iii-W270) is the genuine remaining modelling
  input, exactly as isolated by Sub314 `hVrel_of_spanWeighted268`.
  `(iii-β)` is included in `weighted_ge270` as the necessary compatibility
  guard (proved necessary in §B); the lower-bound step itself uses
  (iii-W270) and the χ-term.
* §E terminal branch: `β > 64/65` makes every density-gain clause
  `β(1+1/64) ≤ dens127 S B' x'` impossible (`dens127 ≤ 1`,
  Sub300 `dens127_le_one265`).  Hence in Sub314 v2's per-radius dichotomy
  the gain disjunct is false and the second branch
  `W < (|G|/|B|)(1+1/64)` is forced (`terminal_v2_second270`,
  `weighted_lt_of_beta_gt270`), and in Sub322 `RelPerStep269`'s per-step
  dichotomy (domination `∨` RelTransfer267-conclusion, consumed via
  `hRel269`/`hB3stage3` in `step269`) the transfer disjunct is impossible,
  so domination — the terminal alternative — must hold
  (`dom_of_beta_gt270`, for the verbatim RelPerStep269 conclusion shape).
  Caveat, stated plainly: `dom_of_beta_gt270` is conditional on a
  dichotomy *output* being supplied; `RelPerStep269_proved` itself
  requires (iii-V) as a hypothesis, which §B shows is false when
  `β > 64/65`.  In a real Sanders iteration this regime is therefore
  reached only as a density ceiling (`β ≤ 1`, `beta_le_one270`; a further
  `(1+1/64)` gain would exceed `1`), i.e. the iteration must have
  terminated (domination) before it — it is not a new source of progress.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub314Iiiv

namespace Erdos787Analytic.Sub325Iiiv2

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The weighted sum in (iii-V): `W270 X B' = ∑ ψ, ‖relCoeff264 X ψ‖²
‖μ̂_{B'}ψ‖²`. -/
noncomputable def weightedSum270 (X B' : Finset G) : ℝ :=
  ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
    ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2

theorem weightedSum270_nonneg (X B' : Finset G) : 0 ≤ weightedSum270 X B' :=
  Finset.sum_nonneg fun ψ _ =>
    mul_nonneg (pow_nonneg (norm_nonneg _) 2) (pow_nonneg (norm_nonneg _) 2)

/-! ## §A. Parseval identity and total bound -/

/-- **Weighted Parseval identity over translates** (Sub127
`sum_sq_dens127_mu`): `∑ x, (dens127 X B' x)² = |G|·α²·W270 X B'` with
`α = |X|/|G|`.  So (iii-V) is exactly "mean-square translate density of
`X` in `B'`-translates is `≥ α²·(|G|/|B|)(1+c₀)`". -/
theorem weightedSum270_eq_dens_sq270 {X B' : Finset G} (hX : X.Nonempty)
    (hB' : B'.Nonempty) :
    (∑ x : G, (dens127 X B' x) ^ 2) =
      (Fintype.card G : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        weightedSum270 X B' := by
  unfold weightedSum270 relCoeff264
  exact sum_sq_dens127_mu X B' hX hB'

/-- **Total Parseval bound:** `W270 X B' ≤ |G|/|X|` (Sub127
`sum_mu_sq127_le`, since every `‖μ̂_{B'}ψ‖ ≤ 1`).  This is what makes
(iii-β) necessary in §B. -/
theorem weightedSum270_le {X B' : Finset G} (hX : X.Nonempty)
    (hB' : B'.Nonempty) :
    weightedSum270 X B' ≤ (Fintype.card G : ℝ) / (X.card : ℝ) := by
  unfold weightedSum270 relCoeff264
  exact sum_mu_sq127_le hX hB'

/-- Span-restricted weighted bound ⇒ full weighted bound (Sub314
`weighted_ge_of_subset268`, restated for `weightedSum270`). -/
theorem weightedSum270_ge_of_subset270 {U : Finset (AddChar G ℂ)}
    {B' X : Finset G} {t : ℝ}
    (h : t ≤ ∑ ψ ∈ U, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) :
    t ≤ weightedSum270 X B' :=
  weighted_ge_of_subset268 h

/-! ## §B. `(iii-β)` is necessary -/

/-- `β ≤ 1` for `X ⊆ B`: a relative density never exceeds `1`. -/
theorem beta_le_one270 {B X : Finset G} (hB : B.Nonempty) (hXB : X ⊆ B) :
    (X.card : ℝ) / (B.card : ℝ) ≤ 1 := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  rw [div_le_one hBpos]
  exact_mod_cast Finset.card_le_card hXB

/-- **Necessity of (iii-β).**  If (iii-V) holds at `c₀` for some nonempty
`B'`, then `β = |X|/|B| ≤ 1/(1+c₀)`.  Proof: (iii-V) `≤ W ≤ |G|/|X|`
(total Parseval, §A) `= (|G|/|B|)/β`; cancel `|G|/|B| > 0`. -/
theorem beta_le_of_weighted_ge270 {B X B' : Finset G} {c₀ : ℝ}
    (hc₀ : 0 < 1 + c₀) (hX : X.Nonempty) (hB : B.Nonempty)
    (hB' : B'.Nonempty)
    (hW : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 + c₀) ≤
      weightedSum270 X B') :
    (X.card : ℝ) / (B.card : ℝ) ≤ 1 / (1 + c₀) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hRpos : (0 : ℝ) < (Fintype.card G : ℝ) / (B.card : ℝ) :=
    div_pos hGpos hBpos
  have hβpos : (0 : ℝ) < (X.card : ℝ) / (B.card : ℝ) :=
    div_pos hXpos hBpos
  have hle : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 + c₀) ≤
      (Fintype.card G : ℝ) / (X.card : ℝ) :=
    le_trans hW (weightedSum270_le hX hB')
  have heq : (Fintype.card G : ℝ) / (X.card : ℝ) =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        (1 / ((X.card : ℝ) / (B.card : ℝ))) := by
    field_simp
  rw [heq] at hle
  have h1 : (1 + c₀) ≤ 1 / ((X.card : ℝ) / (B.card : ℝ)) :=
    le_of_mul_le_mul_left hle hRpos
  have hβle : ((X.card : ℝ) / (B.card : ℝ)) * (1 + c₀) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left h1 hβpos.le
    rwa [mul_one_div_cancel hβpos.ne'] at hmul
  exact (le_div_iff₀ hc₀).mpr hβle

/-- Necessity at `c₀ = 1/64`: (iii-V) forces `β ≤ 64/65` — the explicit
(iii-β) hypothesis of `weighted_ge270`. -/
theorem beta_le_64_65_of_weighted_ge270 {B X B' : Finset G}
    (hX : X.Nonempty) (hB : B.Nonempty) (hB' : B'.Nonempty)
    (hW : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
      weightedSum270 X B') :
    (X.card : ℝ) / (B.card : ℝ) ≤ 64 / 65 := by
  have h := beta_le_of_weighted_ge270 (c₀ := (1 / 64 : ℝ))
    (by norm_num) hX hB hB' hW
  have e : (1 : ℝ) / (1 + (1 / 64 : ℝ)) = 64 / 65 := by norm_num
  rwa [e] at h

/-- **Terminal regime, weighted form.**  If `β > 64/65` then (iii-V) at
`c₀ = 1/64` is *false* for every nonempty `B'`: `W ≤ |G|/|X| =
(|G|/|B|)/β < (|G|/|B|)(65/64)`.  This is the exact negation of the
`hVrel` hypothesis of Sub310/Sub322 in this regime. -/
theorem not_weighted_ge270_of_beta_gt270 {B X B' : Finset G}
    (hX : X.Nonempty) (hB : B.Nonempty) (hXB : X ⊆ B) (hB' : B'.Nonempty)
    (hβ : (64 / 65 : ℝ) < (X.card : ℝ) / (B.card : ℝ)) :
    weightedSum270 X B' <
      ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 + (1 / 64 : ℝ)) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hRpos : (0 : ℝ) < (Fintype.card G : ℝ) / (B.card : ℝ) :=
    div_pos hGpos hBpos
  have hβpos : (0 : ℝ) < (X.card : ℝ) / (B.card : ℝ) :=
    lt_trans (by norm_num) hβ
  have heq : (Fintype.card G : ℝ) / (X.card : ℝ) =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        (1 / ((X.card : ℝ) / (B.card : ℝ))) := by
    field_simp
  have hinv : 1 / ((X.card : ℝ) / (B.card : ℝ)) < 1 + (1 / 64 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (show (0 : ℝ) < 64 / 65 by norm_num) hβ
    have e : (1 : ℝ) + 1 / 64 = 65 / 64 := by norm_num
    rw [e]
    simpa only [one_div_div] using h
  calc weightedSum270 X B' ≤ (Fintype.card G : ℝ) / (X.card : ℝ) :=
        weightedSum270_le hX hB'
    _ = ((Fintype.card G : ℝ) / (B.card : ℝ)) *
          (1 / ((X.card : ℝ) / (B.card : ℝ))) := heq
    _ < ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 + (1 / 64 : ℝ)) :=
        mul_lt_mul_of_pos_left hinv hRpos

/-! ## §C. Span-Γ ⊆ span-(Γ∪{χ}), χ-mass, and the chi-square gain -/

/-- `spanChars268 γ ⊆ spanChars268 (snoc γ χ)`: `coordKer (snoc γ χ)` is
the part of `coordKer γ` where `χ = 1` (`coordKer_snoc_eq_filter`), so a
character trivial on `coordKer γ` is trivial on `coordKer (snoc γ χ)`. -/
theorem spanγ_subset_span_snoc270 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} :
    spanChars268 γ ⊆ spanChars268 (Fin.snoc γ χ) := by
  intro ψ hψ
  rw [mem_spanChars268] at hψ ⊢
  intro y hy
  apply hψ
  rw [coordKer_snoc_eq_filter] at hy
  exact (Finset.mem_filter.mp hy).1

/-- `χ ∈ span(snoc γ χ)`: `χ` is trivial on `coordKer (snoc γ χ)` by
definition of that kernel. -/
theorem chi_mem_span_snoc270 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} :
    χ ∈ spanChars268 (Fin.snoc γ χ) := by
  rw [mem_spanChars268]
  intro y hy
  rw [coordKer_snoc_eq_filter] at hy
  exact (Finset.mem_filter.mp hy).2

/-- `χ ∉ spanChars268 γ` from activity (`∃ y ∈ coordKer γ, χ y ≠ 1`). -/
theorem chi_not_mem_spanγ270 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    χ ∉ spanChars268 γ := by
  intro hmem
  obtain ⟨y, hy, hyχ⟩ := hχact
  exact hyχ ((mem_spanChars268.mp hmem) y hy)

/-- **Span mass plus the χ-gain (unweighted):**
`∑_{spanγ}‖rel‖² + τ₀² ≤ ∑_{span(snoc)}‖rel‖²`, by
`insert χ (spanγ) ⊆ span(snoc)`, disjointness, and `τ₀ ≤ ‖rel X χ‖`. -/
theorem span_add_le270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {X : Finset G}
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0nn : 0 ≤ τ0) (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2) + τ0 ^ 2 ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 := by
  classical
  have hsub : insert χ (spanChars268 γ) ⊆ spanChars268 (Fin.snoc γ χ) :=
    Finset.insert_subset chi_mem_span_snoc270 spanγ_subset_span_snoc270
  have hle : (∑ ψ ∈ insert χ (spanChars268 γ), ‖relCoeff264 X ψ‖ ^ 2) ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ψ _ _ => pow_nonneg (norm_nonneg _) 2)
  rw [Finset.sum_insert (chi_not_mem_spanγ270 hχact)] at hle
  have hχle : τ0 ^ 2 ≤ ‖relCoeff264 X χ‖ ^ 2 :=
    pow_le_pow_left₀ hτ0nn hτ0coeff 2
  linarith

/-- **Span-(Γ∪{χ}) mass:** `|G|/|B| + τ₀² ≤ ∑_{span(snoc)}‖rel‖²`
(Sub314 `spanMass_ge268` + §C gain). -/
theorem span_snoc_mass_ge270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    {X : Finset G} {χ : AddChar G ℂ} (hρ0 : 0 < ρ) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0nn : 0 ≤ τ0) (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) + τ0 ^ 2 ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 := by
  have hmass := spanMass_ge268 hρ0 hX hXB
  have hgain := span_add_le270 hχact hτ0nn hτ0coeff
  linarith

/-- **Chi-square gain from adjoining χ:**
`chiSq γ X + τ₀² ≤ chiSq (snoc γ χ) X`, via Sub314 quotient Parseval
`spanSum_eq_chiSq_add_one268` at `γ` and at `snoc γ χ` plus §C.  This is
the `Q`-type gain of the assigned route at the level of `μ_X` (the
single character `χ` contributes `‖rel X χ‖² ≥ τ₀²`); Sub310 (iii-Q)
transfers the analogous quantity from `μ_X` to `μ_S`. -/
theorem chiSq_snoc_ge270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {X : Finset G}
    {χ : AddChar G ℂ} (hX : X.Nonempty)
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0nn : 0 ≤ τ0) (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    chiSq γ X + τ0 ^ 2 ≤ chiSq (Fin.snoc γ χ) X := by
  have hγ := spanSum_eq_chiSq_add_one268 (γ := γ) hX
  have hsnoc := spanSum_eq_chiSq_add_one268 (γ := Fin.snoc γ χ) hX
  have hgain := span_add_le270 hχact hτ0nn hτ0coeff
  linarith

/-! ## §D. The χ-term, the core reduction, and conditional (iii-V) -/

/-- **χ-diagonal term** (Sub310 §G, isolated): for `0 ≤ ρ' ≤ 1/2`,
`‖μ̂_{B'}χ‖ ≥ 1/2` on `B' = Bohr(insert χ Γ, ρ')`
(`half_le_norm_fourierCoeff_bohr_insert265`), so the single `χ`-term of
`W270` is `≥ τ₀²/4`.  This is the *only* character for which closeness is
available unconditionally. -/
theorem chi_term_ge270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {X : Finset G}
    {χ : AddChar G ℂ} {τ0 ρ' : ℝ} (hτ0nn : 0 ≤ τ0)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) (hρ'nn : 0 ≤ ρ') (hρ'le : ρ' ≤ 1 / 2) :
    τ0 ^ 2 / 4 ≤ ‖relCoeff264 X χ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset
        (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ ^ 2 := by
  have hhalf := half_le_norm_fourierCoeff_bohr_insert265
    (Γ := Finset.univ.image γ) (χ := χ) (ρ' := ρ') hρ'nn hρ'le
  have h1 : τ0 ^ 2 ≤ ‖relCoeff264 X χ‖ ^ 2 :=
    pow_le_pow_left₀ hτ0nn hτ0coeff 2
  have h2 : (1 / 4 : ℝ) ≤
      ‖fourierCoeff (densityOfSubset
        (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hhalf 2
    have e : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rwa [e] at h
  calc τ0 ^ 2 / 4 = τ0 ^ 2 * (1 / 4) := by ring
    _ ≤ ‖relCoeff264 X χ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ ^ 2 :=
        mul_le_mul h1 h2 (by norm_num) (pow_nonneg (norm_nonneg _) 2)

/-- **Core reduction:** the weighted sum over `spanγ` characters plus the
χ-diagonal lower bound `τ₀²/4` is `≤ W270` (the two index sets
`spanγ` and `{χ}` are disjoint by activity).  Everything beyond this is
the modelling hypothesis (iii-W270) on the span-Γ weighted sum. -/
theorem weighted_ge_of_spanγ270 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {X B' : Finset G} {χ : AddChar G ℂ} {τ0 : ℝ}
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    (hχterm : τ0 ^ 2 / 4 ≤ ‖relCoeff264 X χ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') χ‖ ^ 2) :
    (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) + τ0 ^ 2 / 4 ≤
      weightedSum270 X B' := by
  classical
  have hsub : insert χ (spanChars268 γ) ⊆ (Finset.univ : Finset (AddChar G ℂ)) :=
    Finset.subset_univ _
  have hle : (∑ ψ ∈ insert χ (spanChars268 γ), ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) ≤
      ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ψ _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) 2)
        (pow_nonneg (norm_nonneg _) 2))
  rw [Finset.sum_insert (chi_not_mem_spanγ270 hχact)] at hle
  unfold weightedSum270
  linarith

/-- Radii in `[floor, 2·floor]` satisfy `0 < ρ' ≤ 1/2` (Sub310
`floor265_bounds267`: `floor ≤ ρ/32`, `ρ ≤ 2`). -/
theorem floor_interval_bounds270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ ρ' τ0 : ℝ}
    {X : Finset G} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hge : floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X) :
    0 < ρ' ∧ ρ' ≤ 1 / 2 := by
  have hf := floor265_bounds267 hρ0 hdpos hτ0pos hτ014 hX hXB
  constructor <;> linarith [hf.1, hf.2, hρ2, hge, hle]

/-- **`weighted_ge270_general`:** (iii-V) with the explicit setup-dependent
gain `c₀₂₇₀ = τ₀²·|B|/(4|G|) > 0`, under the explicit hypotheses
(iii-β) (for this `c₀₂₇₀`; necessary by §B) and (iii-W270) the weighted
span-Γ mass bound at every regular radius in the floor interval.
Conclusion per radius: both forms `R + τ₀²/4 ≤ W` and
`R(1+c₀₂₇₀) ≤ W`. -/
theorem weighted_ge270_general {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hβ270 : (X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
      1 / (1 + τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (4 * (Fintype.card G : ℝ))))
    (hspanw270 : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
        ∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) + τ0 ^ 2 / 4 ≤
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ∧
      (((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 + τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (4 * (Fintype.card G : ℝ))) ≤
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ')) := by
  intro ρ' hge hle hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB hge hle
  have hχterm := chi_term_ge270 (γ := γ) hτ0pos.le hτ0coeff hb.1.le hb.2
  have hcore := weighted_ge_of_spanγ270 hχact hχterm
  have hspanw := hspanw270 ρ' hge hle hreg'
  have hmain : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) + τ0 ^ 2 / 4 ≤
      weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') := by
    linarith [hcore, hspanw]
  refine ⟨hmain, ?_⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have heq : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
      (1 + τ0 ^ 2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
        (4 * (Fintype.card G : ℝ))) =
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) + τ0 ^ 2 / 4 := by
    field_simp
  rw [heq]
  exact hmain

/-- **`weighted_ge270` (the `1/64` form of (iii-V)):** under the base
267 setup, the explicit necessary hypothesis (iii-β) `β ≤ 64/65`, and the
explicit weighted span-Γ modelling hypothesis (iii-W270) in excess form
`(∑_{spanγ} weighted) + τ₀²/4 ≥ (|G|/|B|)(1+1/64)` at every regular floor
radius, the full weighted bound `(|G|/|B|)(1+1/64) ≤ W270 X B'` holds —
verbatim the `hVrel` hypothesis of Sub310 `FibreConditionalMeanLemma267`
at `c₀ = 1/64`, hence of Sub322 `RelPerStep269`.  The χ-term `τ₀²/4` is
proved (§D); the excess over `|G|/|B|` in the span-Γ weighted sum is the
remaining modelling input (cf. Sub314: the unweighted span mass
`spanMass_ge268` does not supply it, since `‖μ̂_{B'}ψ‖ ≥ 1/2` fails on
span powers).  (iii-β) is the necessary guard of §B. -/
theorem weighted_ge270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hβ270 : (X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤ 64 / 65)
    (hspanw270 : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2) +
          τ0 ^ 2 / 4) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') := by
  intro ρ' hge hle hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB hge hle
  have hχterm := chi_term_ge270 (γ := γ) hτ0pos.le hτ0coeff hb.1.le hb.2
  have hcore := weighted_ge_of_spanγ270 hχact hχterm
  have hspanw := hspanw270 ρ' hge hle hreg'
  linarith [hcore, hspanw]

/-- Density consequence at one radius from `weighted_ge270` (Sub314
`exists_dens_of_weighted_ge268`): the `β(1+1/64)` density gain for `S`
in a `B'`-translate, i.e. the density clause of
`RelTransfer267`/`RelPerStep269`. -/
theorem dens_gain270_of_weighted270 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ : ℝ} {S X : Finset G} (hX : X.Nonempty) (hρ0 : 0 < ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} {ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hV : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
      weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ')) :
    ∃ x' : G,
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (1 / 64 : ℝ)) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  unfold weightedSum270 at hV
  exact exists_dens_of_weighted_ge268 hX hρ0 hlink hρ'pos hV

/-- Uniform-weight route to (iii-V): if `m ≤ ‖μ̂_{B'}ψ‖²` for *all*
`ψ ∈ span(snoc γ χ)` and `m·(|G|/|B| + τ₀²) ≥ (|G|/|B|)(1+1/64)`, then
(iii-V) holds (span-(Γ∪{χ}) mass §C).  The next lemma shows `m = 1/4`
(the `1/2`-closeness weight) can never satisfy the numeric hypothesis,
so this route needs `m` close to `1` on span powers — false in general
(Sub314 `ZMod 100` example). -/
theorem weighted_ge270_of_uniform270 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 m : ℝ} (hmnn : 0 ≤ m) (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hβ270 : (X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤ 64 / 65)
    (huniform270 : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ∀ ψ ∈ spanChars268 (Fin.snoc γ χ),
        m ≤ ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2)
    (hnum270 : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
      m * (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) + τ0 ^ 2)) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') := by
  intro ρ' hge hle hreg'
  have hunif := huniform270 ρ' hge hle hreg'
  have hmass := span_snoc_mass_ge270 hρ0 hX hXB hχact hτ0pos.le hτ0coeff
  have hle1 : m * (∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2) ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    calc m * ‖relCoeff264 X ψ‖ ^ 2
        = ‖relCoeff264 X ψ‖ ^ 2 * m := by ring
      _ ≤ ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hunif ψ hψ) (pow_nonneg (norm_nonneg _) 2)
  have hm_le : m * (((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) + τ0 ^ 2) ≤
      m * (∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hmass hmnn
  have hspan : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 :=
    le_trans hnum270 (le_trans hm_le hle1)
  exact weightedSum270_ge_of_subset270 hspan

/-- **1/4-closeness can never close (iii-V) at `1/64`:** for `R ≥ 1` and
`0 ≤ τ₀ ≤ 1/4`, `(1/4)R + τ₀²/4 < R(1+1/64)`.  So the diagonal/`1/2`-
closeness inputs alone (Sub310 §G shadow `1 + τ₀²/4 ≤ W`) are
arithmetically insufficient for (iii-V) whenever `|G|/|B| ≥ 1`; the gain
must come from the span-Γ weighted excess (iii-W270). -/
theorem quarter_weight_cannot_close270 {R τ0 : ℝ} (hR : 1 ≤ R)
    (hτ0nn : 0 ≤ τ0) (hτ0 : τ0 ≤ 1 / 4) :
    (1 / 4 : ℝ) * R + τ0 ^ 2 / 4 < R * (1 + (1 / 64 : ℝ)) := by
  have hτsq : τ0 ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hτ0nn hτ0 2
    have e : ((1 / 4 : ℝ)) ^ 2 = 1 / 16 := by norm_num
    rwa [e] at h
  nlinarith [hτsq, hR]

/-! ## §E. Terminal branch: `β > 64/65` -/

/-- **Density gain is impossible at `β > 64/65`:** `dens127 ≤ 1`
(Sub300 `dens127_le_one265`) but `β(1+1/64) > 1`.  Hence every
density-gain clause of Sub314 v2 / Sub310 / Sub322 `RelPerStep269` is
false in this regime, for every nonempty `B'` and centre. -/
theorem dens_gain_impossible270 {S B' : Finset G} (hB' : B'.Nonempty)
    {β : ℝ} (hβ : (64 / 65 : ℝ) < β) (x' : G) :
    ¬ β * (1 + (1 / 64 : ℝ)) ≤ dens127 S B' x' := by
  intro h
  have hle := dens127_le_one265 (S := S) hB' x'
  have hgt : (1 : ℝ) < β * (1 + (1 / 64 : ℝ)) := by
    have e : (1 : ℝ) + 1 / 64 = 65 / 64 := by norm_num
    rw [e]
    calc (1 : ℝ) = (64 / 65 : ℝ) * (65 / 64) := by norm_num
      _ < β * (65 / 64) :=
          mul_lt_mul_of_pos_right hβ (by norm_num)
  linarith

/-- **v2 second branch is forced at `β > 64/65`:** in Sub314 v2's
per-radius dichotomy `(density gain) ∨ (W < threshold)`, the gain
disjunct is impossible (§E above), so the second branch
`W < (|G|/|B|)(1+1/64)` must hold.  (Consistently, §B proves this
directly from total Parseval.)  Abstract form: any such dichotomy at a
nonempty `B'` resolves to the second branch. -/
theorem terminal_v2_second270 {S X B' : Finset G} {β R : ℝ}
    (hB' : B'.Nonempty) (hβ : (64 / 65 : ℝ) < β)
    (hdich : (∃ x' : G, β * (1 + (1 / 64 : ℝ)) ≤ dens127 S B' x') ∨
      weightedSum270 X B' < R * (1 + (1 / 64 : ℝ))) :
    weightedSum270 X B' < R * (1 + (1 / 64 : ℝ)) := by
  rcases hdich with ⟨x', hx'⟩ | hlt
  · exact absurd hx' (dens_gain_impossible270 hB' hβ x')
  · exact hlt

/-- **v2 second branch at floor radii (concrete):** under the base setup
and `β > 64/65`, at every `ρ' ∈ [floor, 2·floor]` (regular or not) the
weighted sum is below the (iii-V) threshold — i.e. Sub314 v2's second
branch is the only possible branch, and Sub310's `hVrel` hypothesis is
false there. -/
theorem weighted_lt_of_beta_gt270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hβ : (64 / 65 : ℝ) < (X.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') <
        ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) := by
  intro ρ' hge hle
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB hge hle
  have hB' : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hb.1.le⟩
  have hB : (bohrSet (Finset.univ.image γ) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ0.le⟩
  exact not_weighted_ge270_of_beta_gt270 hX hB hXB hB' hβ

/-- **Terminal alternative for the `RelPerStep269` consumer:**
given a per-step dichotomy output of Sub322 `RelPerStep269` shape
(domination `∨` RelTransfer267-conclusion — the output fed through
`KmInputs269.hRel269` and `hB3stage3` into `step269`), if `β > 64/65`
then the transfer disjunct is impossible (its density clause
`β(1+1/64) ≤ dens127 S B' x'` contradicts `dens127 ≤ 1`), so domination
holds.  This is the precise sense in which the `β > 64/65` regime closes
the step269 alternative at the RelPerStep level: it cannot produce a
further `(1+1/64)` density-gain step, because such a gain would exceed
the ceiling `β ≤ 1`.  (See the caveat in the file header: producing the
dichotomy output itself via `RelPerStep269_proved` requires (iii-V),
false in this regime by §B; v2's proved dichotomy is the unconditional
per-radius form, and there §E forces its second branch.) -/
theorem dom_of_beta_gt270 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    {S X : Finset G}
    (hβ : (64 / 65 : ℝ) < (X.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hdich : compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ) ∨
      ∃ (χ' : AddChar G ℂ) (ρ' : ℝ) (x' : G) (τ : ℝ),
        (∃ y ∈ coordKer γ, χ' y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
        τ ≤ ‖relCoeff264 X χ'‖ ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
        ((ρ * (1 / 2) * τ ^ 2) /
          (1000000 * ((Finset.univ.image γ).card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
                (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ' ∧
        IsRegularBohr (insert χ' (Finset.univ.image γ)) ρ' ∧
        ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (1 + (1 / 64 : ℝ)) ≤
          dens127 S (bohrSet (insert χ' (Finset.univ.image γ)) ρ') x' ∧
        (1 / 32 : ℝ) ≤ condMeanSq264 γ
          (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ' / 2) :
    compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ) := by
  rcases hdich with hdom | ⟨χ', ρ', x', τ, -, -, -, -, hρ'pos, -, -, -, hdens, -⟩
  · exact hdom
  · exact absurd hdens
      (dens_gain_impossible270 ⟨0, zero_mem_bohrSet hρ'pos.le⟩ hβ x')

end Erdos787Analytic.Sub325Iiiv2

#print axioms Erdos787Analytic.Sub325Iiiv2.weighted_ge270
#print axioms Erdos787Analytic.Sub325Iiiv2.weighted_ge270_general
#print axioms Erdos787Analytic.Sub325Iiiv2.dom_of_beta_gt270
#print axioms Erdos787Analytic.Sub325Iiiv2.not_weighted_ge270_of_beta_gt270
