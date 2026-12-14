import Erdos787Analytic.TuranConflict

/-!
# Sub262 scratch: sharp Bogolyubov-Ruzsa dimension attempt

Scratch only: `C:\Temp\opencode\sub262_bogsharp.lean`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic` with
`lake env lean C:\Temp\opencode\sub262_bogsharp.lean`.

What is proved here (all unconditional except the explicitly named
fourth-mass domination hypotheses):

* `re_repConv_ge262` / `bohrSet_densitySpectrum_subset_of_massDom262`:
  the Sub67 proof (`TuranConflict.lean:21661-21783`) with the sufficient
  condition `η²·(|G|/|S|) < 1/2` replaced by the exact fourth-mass
  domination `compFourth S η < (1/2)·specFourth S η`, through the same
  `repConv` (Fourier coefficients `‖μ̂‖⁴`) and the same split.
* `exists_dissociated_bohrSet_subset_of_massDom262`: the Sub67 Chang-rank
  form (`:22130`) under that domination hypothesis, for a general `η ≥ 0`:
  a dissociated `D ⊆ Spec_η` with `|D|·η² ≤ 2 log (|G|/|S|)` and
  `bohrSet D (1/(2(|D|+1))) ⊆ 2•S - 2•S` (signed-sum step verbatim in
  structure from `:22148-22163`).
* `bogolyubov_sharp_quarter262`: at `η = 1/4` in `ZMod N`, under domination
  at `1/4`: `|Γ| ≤ 32·log (2/α)`, radius `1/(2(|Γ|+1)) ≥ exp(-10·log (2/α))`,
  `bohrSet Γ ρ ⊆ 2•S - 2•S`, where `α = |S|/N`.  Constants `C₁ = 32`, `C₃ = 10`.
* `parseval_counterexample262` / `domination_fails262`: an abstract spectrum
  (`1` once, `1/8` on 4032 further indices) with `‖a‖∞ ≤ 1`, `a₀ = 1`,
  `∑ aᵢ² = 64 = 1/α` for `α = 1/64`, but complement fourth mass
  `4032/4096 > (1/2)·1 = (1/2)·` spectrum fourth mass at `η = 1/4`.
  Hence domination at a constant threshold does NOT follow from
  Parseval + `‖μ̂‖ ≤ 1` + trivial coefficient alone (the scalar inputs
  of the Sub67 proof).  This is a counterexample to that derivation step,
  not to the Bogolyubov statement itself.
* `quarter_sub67_condition262`: Sub67's condition at `η = 1/4` holds iff
  `α > 1/8`; for `α ≤ 1/8` it fails, forcing `η ≲ √α` and the `1/α` factor
  in `bogolyubov_honest` (`|D| ≤ 8 log(1/δ)/δ`, `TuranConflict.lean:30199`).
* Budget: `log_two_div_le_of_floor262` (the Sub117 chain of
  `MidpointCount.lean:12887`, via `log_Mdbl_le_sharp` at
  `TuranConflict.lean:33051`: `log (2/α) ≤ 1050·log x` for `x ≥ 2^88` under
  `α ≥ 1/(34·Mdbl⁴)`) and `two_pow_le_K_of_floor262`:
  `d ≤ 32·log(2/α)` implies `2^d ≤ 8·exp(363·x)` for `x ≥ 65536`
  (in particular under the in-tree largeness `2^88 ≤ x`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub67Bogolyubov
open scoped Pointwise

namespace Erdos787Analytic.Sub286BogSharp

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Fourth-power Fourier mass on the `η`-large spectrum of the subset
density. -/
noncomputable def specFourth (S : Finset G) (η : ℝ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter
      (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
    ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4

/-- Fourth-power Fourier mass off the `η`-large spectrum. -/
noncomputable def compFourth (S : Finset G) (η : ℝ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter
      (fun ψ : AddChar G ℂ => ¬ η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
    ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4

/-! ## §A. The Sub67 argument with exact fourth-mass domination -/

/-- Real-part lower bound for `repConv` on `bohrSet (Spec_η) (1/2)` in terms
of the exact fourth masses (cf. `Sub67Bogolyubov.re_repConv_pos_of_mem_bohr`,
`TuranConflict.lean:21661`, whose proof bounds the complement mass by
`η²·(|G|/|S|)` via Parseval). -/
theorem re_repConv_ge262 {S : Finset G} {η : ℝ} {x : G}
    (hx : x ∈ bohrSet (densitySpectrum S η) (1 / 2)) :
    (1 / 2 : ℝ) * specFourth S η - compFourth S η ≤ (repConv S x).re := by
  have hSpecRe : ∀ ψ ∈ densitySpectrum S η, (1 / 2 : ℝ) ≤ (ψ x).re := by
    intro ψ hψ
    have hb : ‖ψ x - 1‖ ≤ 1 / 2 := mem_bohrSet.mp hx ψ hψ
    have habs := Complex.abs_re_le_norm (ψ x - 1)
    rw [Complex.sub_re, Complex.one_re] at habs
    have h1 : |(ψ x).re - 1| ≤ 1 / 2 := le_trans habs hb
    have h2 := (abs_le.mp h1).1
    linarith
  have hnotRe : ∀ ψ : AddChar G ℂ, (-1 : ℝ) ≤ (ψ x).re := by
    intro ψ
    have habs := Complex.abs_re_le_norm (ψ x)
    rw [AddChar.norm_apply] at habs
    have h2 := (abs_le.mp habs).1
    linarith
  have hsplit : (repConv S x).re =
      (∑ ψ ∈ densitySpectrum S η,
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re) +
      ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re := by
    rw [re_repConv]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖)
      (fun ψ : AddChar G ℂ =>
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re)).symm
  have hSpec_lb : (1 / 2 : ℝ) * specFourth S η ≤
      ∑ ψ ∈ densitySpectrum S η,
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re := by
    unfold specFourth densitySpectrum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    calc (1 / 2 : ℝ) * ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4
        = ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (1 / 2) := by ring
      _ ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re :=
          mul_le_mul_of_nonneg_left (hSpecRe ψ hψ)
            (pow_nonneg (norm_nonneg (fourierCoeff (densityOfSubset S) ψ)) _)
  have hComp_lb : -compFourth S η ≤
      ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re := by
    unfold compFourth
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun ψ _ => ?_
    calc -(‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4)
        = ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (-1) := by ring
      _ ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 * (ψ x).re :=
          mul_le_mul_of_nonneg_left (hnotRe ψ)
            (pow_nonneg (norm_nonneg (fourierCoeff (densityOfSubset S) ψ)) _)
  rw [hsplit]
  linarith [hSpec_lb, hComp_lb]

/-- **Bogolyubov containment under fourth-mass domination.**  If the
complement fourth mass is `< (1/2)·` the spectrum fourth mass at threshold
`η`, then `bohrSet (Spec_η) (1/2) ⊆ 2•S - 2•S`.  (Sub67's
`bohrSet_densitySpectrum_subset` at `:21773` is the special case obtained
by bounding the complement mass by `η²·(|G|/|S|)`.) -/
theorem bohrSet_densitySpectrum_subset_of_massDom262 {S : Finset G}
    (hS : S.Nonempty) {η : ℝ}
    (hdom : compFourth S η < (1 / 2 : ℝ) * specFourth S η) :
    bohrSet (densitySpectrum S η) (1 / 2) ⊆ 2 • S - 2 • S := by
  intro x hx
  have hre := re_repConv_ge262 hx
  have hpos : 0 < (repConv S x).re := by linarith [hre, hdom]
  have hne : repConv S x ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact mem_two_nsmul_sub_two_nsmul_of_repConv_ne_zero hS hne

/-- **Chang-rank Bogolyubov under fourth-mass domination (general `η`).**
A dissociated `D ⊆ Spec_η` with `|D|·η² ≤ 2 log (|G|/|S|)` (Bernstein-Chang,
`BernsteinChang.lean:528`) and Bohr radius `1/(2(|D|+1))` over `D` contained
in `2•S - 2•S`.  This is Sub67's `exists_dissociated_bohrSet_subset`
(`TuranConflict.lean:22130`) with its hypothesis
`η²·(|G|/|S|) < 1/2` replaced by exact fourth-mass domination. -/
theorem exists_dissociated_bohrSet_subset_of_massDom262 {S : Finset G}
    (hS : S.Nonempty) {η : ℝ} (hη0 : 0 ≤ η)
    (hdom : compFourth S η < (1 / 2 : ℝ) * specFourth S η) :
    ∃ D ⊆ densitySpectrum S η, DissociatedSet D ∧
      (D.card : ℝ) * η ^ 2 ≤
        2 * Real.log ((Fintype.card G : ℝ) / (S.card : ℝ)) ∧
      bohrSet D (1 / (2 * ((D.card : ℝ) + 1))) ⊆ 2 • S - 2 • S := by
  obtain ⟨D, hDsubF, hDdis, hDmaxF, -⟩ :=
    largeSpectrum_subset_span_maximal_dissociated (densityOfSubset S) η
  have hDsub : D ⊆ densitySpectrum S η := hDsubF
  have hDmax : ∀ D' : Finset (AddChar G ℂ), D' ⊆ densitySpectrum S η →
      DissociatedSet D' → D ⊆ D' → D' = D := hDmaxF
  have hcard : (D.card : ℝ) * η ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) / (S.card : ℝ)) :=
    card_mul_sq_le_two_mul_log_of_dissociated hS hDdis hη0
      (fun γ hγ => (Finset.mem_filter.mp (hDsubF hγ)).2)
  refine ⟨D, hDsub, hDdis, hcard, ?_⟩
  intro x hx
  have hxSpec : x ∈ bohrSet (densitySpectrum S η) (1 / 2) := by
    rw [mem_bohrSet]
    intro χ hχ
    have hsigned := signedSum_of_mem_densitySpectrum_maximal hDsub hDdis hDmax hχ
    have hρnn : 0 ≤ 1 / (2 * ((D.card : ℝ) + 1)) := by positivity
    have hleD : ∀ γ ∈ D, ‖γ x - 1‖ ≤ 1 / (2 * ((D.card : ℝ) + 1)) :=
      fun γ hγ => mem_bohrSet.mp hx γ hγ
    have hnorm := norm_signedSum_char_sub_one_le hsigned hρnn hleD
    refine le_trans hnorm ?_
    have ha0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((D.card : ℝ) + 1))]
    have hhalf : (1 / 2 : ℝ) * (2 * ((D.card : ℝ) + 1)) = (D.card : ℝ) + 1 := by ring
    rw [hhalf]
    linarith
  exact bohrSet_densitySpectrum_subset_of_massDom262 hS hdom hxSpec

/-! ## §B. Sharp form at `η = 1/4` in `ZMod N`, conditional on domination -/

/-- **Sharp Bogolyubov at constant threshold `η = 1/4`, conditional on
fourth-mass domination at `1/4`.**  With `α = |S|/N`:
`|Γ| ≤ 32·log (2/α)`, radius `ρ = 1/(2(|Γ|+1)) ≥ exp(-10·log (2/α))`
(i.e. `ρ ≥ (α/2)^10`), and `bohrSet Γ ρ ⊆ 2•S - 2•S`.  Constants
`C₁ = 32`, `C₂ = 0`, `C₃ = 10`. -/
theorem bogolyubov_sharp_quarter262 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : S.Nonempty)
    (hdom : compFourth S (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ)) :
    ∃ Γ : Finset (AddChar (ZMod N) ℂ),
      (Γ.card : ℝ) ≤ 32 * Real.log (2 / ((S.card : ℝ) / (N : ℝ))) ∧
      Real.exp (-10 * Real.log (2 / ((S.card : ℝ) / (N : ℝ)))) ≤
        1 / (2 * ((Γ.card : ℝ) + 1)) ∧
      bohrSet Γ (1 / (2 * ((Γ.card : ℝ) + 1))) ⊆ 2 • S - 2 • S := by
  classical
  set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
  set L : ℝ := Real.log (2 / α) with hLdef
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hαpos : 0 < α := div_pos hSposR hNposR
  have hαle1 : α ≤ 1 := by
    rw [hαdef, div_le_one hNposR]
    have hle : S.card ≤ N := by
      have hcc := Finset.card_le_card (Finset.subset_univ S)
      rwa [Finset.card_univ, ZMod.card N] at hcc
    exact_mod_cast hle
  obtain ⟨D, _hDsub, _hDdis, hcard, hBohr⟩ :=
    exists_dissociated_bohrSet_subset_of_massDom262 (G := ZMod N) hS
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hdom
  rw [ZMod.card N] at hcard
  have hlogeq : (N : ℝ) / (S.card : ℝ) = 1 / α := by
    rw [hαdef, one_div_div]
  rw [hlogeq] at hcard
  have hlogle : Real.log (1 / α) ≤ L := by
    rw [hLdef]
    refine Real.log_le_log (by positivity) ?_
    calc (1 : ℝ) / α = 1 * (1 / α) := by ring
      _ ≤ 2 * (1 / α) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 / α := by ring
  have hcard32 : (D.card : ℝ) ≤ 32 * L := by
    have h16 : (D.card : ℝ) * (1 / 16 : ℝ) ≤ 2 * L := by
      have hsq : ((1 / 4 : ℝ)) ^ 2 = 1 / 16 := by norm_num
      rw [hsq] at hcard
      linarith [hcard, hlogle]
    linarith
  -- Radius lower bound: `exp (-10L) ≤ 1 / (2(|D|+1))`.
  have ht2 : (2 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]
    linarith [hαle1]
  have htpos : (0 : ℝ) < 2 / α := by positivity
  have hexpL : Real.exp L = 2 / α := by
    rw [hLdef, Real.exp_log htpos]
  have hlogt_le : L ≤ 2 / α - 1 := by
    rw [hLdef]
    exact Real.log_le_sub_one_of_pos htpos
  have hpow : (512 : ℝ) * (2 / α) ≤ (2 / α) ^ 10 := by
    have h9 : (512 : ℝ) ≤ (2 / α) ^ 9 := by
      calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
        _ ≤ (2 / α) ^ 9 := pow_le_pow_left₀ (by norm_num) ht2 9
    calc (512 : ℝ) * (2 / α) ≤ (2 / α) ^ 9 * (2 / α) :=
          mul_le_mul_of_nonneg_right h9 htpos.le
      _ = (2 / α) ^ 10 := by ring
  have hexp10 : Real.exp (10 * L) = (2 / α) ^ 10 := by
    have h : Real.exp (10 * L) = (Real.exp L) ^ 10 := by
      rw [← Real.exp_nat_mul]
      congr 1
    rw [h, hexpL]
  have h64 : 64 * L + 2 ≤ Real.exp (10 * L) := by
    rw [hexp10]
    linarith [hpow, hlogt_le, ht2]
  have h2le : 2 * ((D.card : ℝ) + 1) ≤ Real.exp (10 * L) := by linarith [hcard32, h64]
  have hpos2 : (0 : ℝ) < 2 * ((D.card : ℝ) + 1) := by positivity
  have hradius : Real.exp (-10 * L) ≤ 1 / (2 * ((D.card : ℝ) + 1)) := by
    have hneg : (-10 : ℝ) * L = -(10 * L) := by ring
    rw [hneg, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos (10 * L)) hpos2).mpr h2le
  exact ⟨D, hcard32, hradius, hBohr⟩

/-! ## §C. The exact obstruction: domination does not follow from the
scalar inputs of the Sub67 proof -/

/-- Sub67's sufficient condition `η²·(1/α) < 1/2` at `η = 1/4` holds iff
`α > 1/8`.  Hence for `α ≤ 1/8` Sub67 forces `η ≲ √α`, and its Chang bound
`|D|·η² ≤ 2 log (1/α)` gives the genuine `1/α` factor
(`bogolyubov_honest`, `|D| ≤ 8 log(1/δ)/δ`). -/
theorem quarter_sub67_condition262 {α : ℝ} (hα : 0 < α) :
    ((1 / 4 : ℝ)) ^ 2 * (1 / α) < 1 / 2 ↔ (1 / 8 : ℝ) < α := by
  have he : ((1 / 4 : ℝ)) ^ 2 * (1 / α) = (1 / α) / 16 := by ring
  rw [he]
  constructor
  · intro h
    have h8 : (1 : ℝ) / α < 8 := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 16 by norm_num)).mp h
      linarith
    have hmul := mul_lt_mul_of_pos_right h8 hα
    rw [one_div_mul_cancel hα.ne'] at hmul
    linarith
  · intro h
    refine (div_lt_iff₀ (show (0 : ℝ) < 16 by norm_num)).mpr ?_
    rw [div_lt_iff₀ hα]
    linarith

/-- Abstract spectrum: `1` at index `0`, `1/8` at the other 4032 indices
of `Fin 4033`. -/
noncomputable def coeff262 : Fin 4033 → ℝ := fun i => if i = 0 then 1 else 1 / 8

theorem coeff262_zero262 : coeff262 0 = 1 := by simp [coeff262]

theorem coeff262_ne_zero262 {i : Fin 4033} (hi : i ≠ 0) : coeff262 i = 1 / 8 := by
  simp [coeff262, hi]

theorem coeff262_le_one262 (i : Fin 4033) : coeff262 i ≤ 1 := by
  by_cases hi : i = 0
  · subst hi; rw [coeff262_zero262]
  · rw [coeff262_ne_zero262 hi]; norm_num

/-- Parseval mass of the abstract spectrum: `∑ coeff² = 64`, i.e. `1/α`
for `α = 1/64`, with `coeff₀ = 1` and all values `≤ 1`. -/
theorem parseval_counterexample262 :
    (∑ i : Fin 4033, (coeff262 i) ^ 2) = 64 := by
  have hmem0 : (0 : Fin 4033) ∈ (Finset.univ : Finset (Fin 4033)) := Finset.mem_univ 0
  have herase : ∀ i ∈ Finset.univ.erase (0 : Fin 4033), (coeff262 i) ^ 2 = (1 / 64 : ℝ) := by
    intro i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    rw [coeff262_ne_zero262 hi0]
    norm_num
  calc (∑ i : Fin 4033, (coeff262 i) ^ 2)
      = (coeff262 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin 4033), (coeff262 i) ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ hmem0).symm
    _ = 1 + ∑ _i ∈ Finset.univ.erase (0 : Fin 4033), (1 / 64 : ℝ) := by
        rw [Finset.sum_congr rfl herase, coeff262_zero262]
        norm_num
    _ = 64 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hmem0, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- Spectrum fourth mass of the abstract spectrum at `η = 1/4` is `1`
(only the trivial coefficient). -/
theorem specFourth_counterexample262 :
    (∑ i ∈ Finset.univ.filter (fun i : Fin 4033 => (1 / 4 : ℝ) ≤ coeff262 i),
      (coeff262 i) ^ 4) = 1 := by
  have hfilter : Finset.univ.filter (fun i : Fin 4033 => (1 / 4 : ℝ) ≤ coeff262 i)
      = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hi : i = 0
    · subst hi
      rw [coeff262_zero262]
      norm_num
    · have h8 : coeff262 i = 1 / 8 := coeff262_ne_zero262 hi
      rw [h8]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd h hi
  rw [hfilter, Finset.sum_singleton, coeff262_zero262]
  norm_num

/-- Complement fourth mass of the abstract spectrum at `η = 1/4` is
`4032/4096`. -/
theorem compFourth_counterexample262 :
    (∑ i ∈ Finset.univ.filter (fun i : Fin 4033 => ¬ (1 / 4 : ℝ) ≤ coeff262 i),
      (coeff262 i) ^ 4) = 4032 / 4096 := by
  have hfilter : Finset.univ.filter (fun i : Fin 4033 => ¬ (1 / 4 : ℝ) ≤ coeff262 i)
      = Finset.univ.erase (0 : Fin 4033) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    by_cases hi : i = 0
    · subst hi
      rw [coeff262_zero262]
      norm_num
    · have h8 : coeff262 i = 1 / 8 := coeff262_ne_zero262 hi
      rw [h8]
      constructor
      · intro _; exact ⟨hi, trivial⟩
      · intro _; norm_num
  have hmem0 : (0 : Fin 4033) ∈ (Finset.univ : Finset (Fin 4033)) := Finset.mem_univ 0
  have herase : ∀ i ∈ Finset.univ.erase (0 : Fin 4033), (coeff262 i) ^ 4 = (1 / 4096 : ℝ) := by
    intro i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    rw [coeff262_ne_zero262 hi0]
    norm_num
  rw [hfilter, Finset.sum_congr rfl herase, Finset.sum_const,
    Finset.card_erase_of_mem hmem0, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **Domination fails for the abstract spectrum.**  Although
`∑ coeff² = 64 = 1/α` (`α = 1/64`), `coeff₀ = 1`, `coeff ≤ 1` everywhere,
the complement fourth mass `4032/4096` is NOT `< (1/2)·` the spectrum
fourth mass `1` at `η = 1/4`.  So the domination hypothesis of
`bogolyubov_sharp_quarter262` cannot be derived from Parseval +
coefficient bounds alone; a further input (realizability / energy /
Sanders iteration) is needed. -/
theorem domination_fails262 :
    ¬ ((∑ i ∈ Finset.univ.filter (fun i : Fin 4033 => ¬ (1 / 4 : ℝ) ≤ coeff262 i),
        (coeff262 i) ^ 4)
      < (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter
        (fun i : Fin 4033 => (1 / 4 : ℝ) ≤ coeff262 i), (coeff262 i) ^ 4)) := by
  rw [compFourth_counterexample262, specFourth_counterexample262]
  norm_num

/-! ## §D. Budget: `2^d` against `K = 8·exp(363·kf)` -/

theorem log_two_le_one262 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- Sub117 chain (cf. `MidpointCount.lean:12887`, via
`log_Mdbl_le_sharp` `TuranConflict.lean:33051`): under
`α ≥ 1/(34·Mdbl⁴)`, `Mdbl ≥ 1`, `log Mdbl ≤ 250·log x + 700` and
`2^88 ≤ x`, one has `log (2/α) ≤ 1050·log x`.  (Prompt's `724·log kf`
uses the weaker coefficient `181` in `log Mdbl ≥ 181·log kf`,
`Sub166AssemblyScale.lean:105`; the in-tree sharp upper coefficient is
`250`, giving `4·250 + 50 = 1050` after the `log k ≥ 60` slack.) -/
theorem log_two_div_le_of_floor262 {x α Mdbl : ℝ}
    (hx88 : (2 : ℝ) ^ 88 ≤ x) (hx2 : 2 ≤ x) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log x + 700)
    (hαpos : 0 < α) (hα : 1 / (34 * Mdbl ^ 4) ≤ α) :
    Real.log (2 / α) ≤ 1050 * Real.log x := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx2
  have hMpos : (0 : ℝ) < Mdbl := lt_of_lt_of_le zero_lt_one hMdbl1
  have hL60 : (60 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 88) hx88
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have h2αle : (2 : ℝ) / α ≤ 68 * Mdbl ^ 4 := by
    have hdenpos : (0 : ℝ) < 34 * Mdbl ^ 4 := by positivity
    have hmult : (68 * Mdbl ^ 4) * (1 / (34 * Mdbl ^ 4))
        ≤ (68 * Mdbl ^ 4) * α :=
      mul_le_mul_of_nonneg_left hα (by positivity)
    have heq : (68 * Mdbl ^ 4) * (1 / (34 * Mdbl ^ 4)) = 2 := by
      field_simp
      norm_num
    rw [div_le_iff₀ hαpos]
    linarith [hmult, heq.le]
  have hlog68 : Real.log (68 : ℝ) ≤ 5 := by
    have h := Real.log_le_log (show (0 : ℝ) < 68 by norm_num)
      (show (68 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hlog68M : Real.log (68 * Mdbl ^ 4)
      = Real.log 68 + 4 * Real.log Mdbl := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hMpos.ne'), Real.log_pow]
    push_cast
    ring
  have hle : Real.log (2 / α) ≤ Real.log 68 + 4 * Real.log Mdbl :=
    le_trans (Real.log_le_log (div_pos (by norm_num) hαpos) h2αle)
      (le_of_eq hlog68M)
  linarith [hle, hlog68, hlogMdbl, hL60]

/-- **GAP-loss budget.**  If `d ≤ 32·L` with `L ≤ 1050·log x` and
`x ≥ 65536`, then `2^d ≤ 8·exp(363·x)`.  Proof uses only `log 2 ≤ 1` and
`log x ≤ 2√x` (via `log √x ≤ √x - 1`): the loss exponent is at most
`32·1050·2√x = 67200√x ≤ 363x` for `√x ≥ 256`.  In particular this holds
under the in-tree largeness `2^88 ≤ x`.  Note: this bounds the `2^d`
loss alone; a combined budget with other losses `ET + ER` still needs
`d·log 2 + ET + ER ≤ 363·x + log 8` (cf. `lam_le_K260`,
`Sub274BogolyubovGap.lean:386`). -/
theorem two_pow_le_K262 {d : ℕ} {L x : ℝ}
    (hd : (d : ℝ) ≤ 32 * L) (hx : 65536 ≤ x)
    (hL : L ≤ 1050 * Real.log x) :
    ((2 : ℝ) ^ d) ≤ 8 * Real.exp (363 * x) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hs256 : (256 : ℝ) ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hx
    have h65536 : Real.sqrt (65536 : ℝ) = 256 := by
      rw [show (65536 : ℝ) = (256 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h65536] at h
  have hsnn : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hxpos.le
  have hlogx_le : Real.log x ≤ 2 * Real.sqrt x := by
    have hspos : (0 : ℝ) < Real.sqrt x := lt_of_lt_of_le (by norm_num) hs256
    have h1 := Real.log_le_sub_one_of_pos hspos
    have h2 := Real.log_sqrt hxpos.le
    linarith
  have hlogxnn : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  have hdlog : (d : ℝ) * Real.log 2 ≤ 363 * x := by
    have hstep1 : (d : ℝ) * Real.log 2 ≤ (d : ℝ) :=
      calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left log_two_le_one262 (Nat.cast_nonneg d)
        _ = (d : ℝ) := mul_one _
    have hstep2 : (d : ℝ) ≤ 33600 * Real.log x := by linarith [hd, hL]
    have hstep3 : 33600 * Real.log x ≤ 67200 * Real.sqrt x := by
      linarith [hlogx_le]
    have hs2 : 256 * Real.sqrt x ≤ x := by
      have h := mul_le_mul_of_nonneg_right hs256 hsnn
      rw [← sq] at h
      rwa [hsq] at h
    linarith [hstep1, hstep2, hstep3, hs2, hs256]
  have h2d : ((2 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc ((2 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log 2) := h2d
    _ ≤ Real.exp (363 * x) := Real.exp_le_exp.mpr hdlog
    _ ≤ 8 * Real.exp (363 * x) := by
        have hpos := Real.exp_pos (363 * x)
        linarith

/-- Combined budget under the Sub117 floor chain. -/
theorem two_pow_le_K_of_floor262 {d : ℕ} {x α Mdbl : ℝ}
    (hd : (d : ℝ) ≤ 32 * Real.log (2 / α))
    (hx88 : (2 : ℝ) ^ 88 ≤ x) (hx2 : 2 ≤ x) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log x + 700)
    (hαpos : 0 < α) (hα : 1 / (34 * Mdbl ^ 4) ≤ α) :
    ((2 : ℝ) ^ d) ≤ 8 * Real.exp (363 * x) := by
  have hL := log_two_div_le_of_floor262 hx88 hx2 hMdbl1 hlogMdbl hαpos hα
  have hx65536 : (65536 : ℝ) ≤ x := by
    refine le_trans ?_ hx88
    have h16 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
    rw [h16]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact two_pow_le_K262 hd hx65536 hL

end Erdos787Analytic.Sub286BogSharp

#print axioms Erdos787Analytic.Sub286BogSharp.re_repConv_ge262
#print axioms Erdos787Analytic.Sub286BogSharp.bohrSet_densitySpectrum_subset_of_massDom262
#print axioms Erdos787Analytic.Sub286BogSharp.exists_dissociated_bohrSet_subset_of_massDom262
#print axioms Erdos787Analytic.Sub286BogSharp.bogolyubov_sharp_quarter262
#print axioms Erdos787Analytic.Sub286BogSharp.quarter_sub67_condition262
#print axioms Erdos787Analytic.Sub286BogSharp.parseval_counterexample262
#print axioms Erdos787Analytic.Sub286BogSharp.domination_fails262
#print axioms Erdos787Analytic.Sub286BogSharp.log_two_div_le_of_floor262
#print axioms Erdos787Analytic.Sub286BogSharp.two_pow_le_K_of_floor262
