import Erdos787Analytic.Sub286BogSharp
import Erdos787Analytic.Sub282Km58
import Erdos787Analytic.BohrSets
import Erdos787Analytic.RelativeCloseness
import Erdos787Analytic.MidpointCount

/-!
# Sub263 scratch: Sanders iteration step for fourth-mass domination

Scratch only: `C:\Temp\opencode\sub263_sanders_iter.lean`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic` with
`lake env lean C:\Temp\opencode\sub263_sanders_iter.lean`.

Namespace `Erdos787Analytic.Sub293SandersIter`.

What is proved (unconditional, from in-tree lemmas):

* §A fourth-mass algebra at `η = 1/4`: `specFourth + compFourth` is the
  total fourth mass, `1 ≤ specFourth S (1/4)` (trivial character),
  failure of domination gives `1/2 ≤ compFourth`, and
  `16 * compFourth ≤ ∑_{off} ‖μ̂‖²` (off-spectrum coefficients `< 1/4`).
* §B one parametrized Sanders/Parseval step: for *any* finset `E` of
  characters with `0 ∉ E`, a maximal dissociated `D' ⊆ E` and radius
  `ρ' = 1/(4(|D'|+1))` give closeness `‖χt-1‖ ≤ 1/2` on
  `B' = Bohr(D',ρ')` for all `χ ∈ E` (in-tree representation lemma
  `norm_sub_one_le_of_rep`), hence `‖μ̂_{B'}χ‖ ≥ 1/2` on `E`, hence
  (in-tree `exists_dens_ge_alpha_mul_sum127`) a translate of `B'` with
  `S`-density `≥ α(1 + (∑_{E}‖μ̂‖²)/4)`, plus the Chang rank bound
  `|D'|τ² ≤ 2log(1/α)` at any threshold `τ` below the `E`-coefficients
  and the Bohr size bound.
* §C two corollaries: `E = off-spec` (density `≥ α(1+4·compFourth) ≥ 3α`
  if domination fails; rank uncontrolled — see report) and
  `E = E_τ`, `τ = √α/2` (density `≥ 2α`, rank `|D'|τ² ≤ 2log(1/α)`,
  i.e. `|D'| ≤ 8log(1/α)/α` — the `1/α` factor is exactly the gap).
  Dichotomy `sanders_dichotomy263`.
* §D abstract termination: a density sequence growing by `(1+c)` at
  every non-dominating step reaches domination within
  `log(2/α₀)/log(1+c) + 1` steps.
* §E budget for FibreUniform: `d ≤ 32L` (sharp) and `d ≤ 1000L²`
  both give `2^d ≤ 8exp(363x)` under `L ≤ 724log x + 5`, `2^88 ≤ x`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy

namespace Erdos787Analytic.Sub293SandersIter

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Fourth-mass algebra at `η = 1/4` -/

theorem specFourth_add_compFourth263 (S : Finset G) :
    specFourth S (1 / 4 : ℝ) + compFourth S (1 / 4 : ℝ)
      = ∑ ψ : AddChar G ℂ, ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 := by
  unfold specFourth compFourth
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ψ : AddChar G ℂ => (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖)
    (fun ψ => ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4)

theorem one_le_specFourth263 {S : Finset G} (hS : S.Nonempty) :
    (1 : ℝ) ≤ specFourth S (1 / 4 : ℝ) := by
  unfold specFourth
  have h0mem : (0 : AddChar G ℂ) ∈ Finset.univ.filter
      (fun ψ : AddChar G ℂ => (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ 0, ?_⟩
    rw [fourierCoeff_densityOfSubset_zero hS]
    norm_num
  have hterm : ‖fourierCoeff (densityOfSubset S) (0 : AddChar G ℂ)‖ ^ 4 = 1 := by
    rw [fourierCoeff_densityOfSubset_zero hS]
    norm_num
  calc (1 : ℝ) = ‖fourierCoeff (densityOfSubset S) (0 : AddChar G ℂ)‖ ^ 4 := hterm.symm
    _ ≤ ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4 :=
      Finset.single_le_sum (fun ψ _ => pow_nonneg (norm_nonneg _) _) h0mem

/-- Off-spectrum L² mass: `16 * compFourth ≤ ∑_{off} ‖μ̂‖²`. -/
theorem sixteen_mul_compFourth_le263 (S : Finset G) :
    16 * compFourth S (1 / 4 : ℝ) ≤
      ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := by
  unfold compFourth
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ hψ => ?_
  have hlt : ‖fourierCoeff (densityOfSubset S) ψ‖ < 1 / 4 :=
    lt_of_not_ge (Finset.mem_filter.mp hψ).2
  have hnn : (0 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ := norm_nonneg _
  have hsq : ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hnn hlt.le 2
  calc (16 : ℝ) * ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 4
      = ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 *
        (16 * ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2) := by ring
    _ ≤ ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hnn 2)
        norm_num at hsq ⊢
        linarith [hsq]
    _ = ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 := mul_one _

/-- Failure of domination at `1/4` forces `1/2 ≤ compFourth`. -/
theorem half_le_compFourth_of_not_dom263 {S : Finset G} (hS : S.Nonempty)
    (hnd : ¬ compFourth S (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) ≤ compFourth S (1 / 4 : ℝ) := by
  push_neg at hnd
  have h1 := one_le_specFourth263 hS
  linarith [hnd, h1]

/-! ## §B. One parametrized Bohr density-increment step -/

/-- Closeness of the average of `conj χ` over `B'` to `1` from pointwise
closeness `‖χt-1‖ ≤ 1/2` on `B'`. -/
theorem norm_avg_conj_sub_one_le263 {B' : Finset G} (hB' : B'.Nonempty)
    {χ : AddChar G ℂ} (hclose : ∀ t ∈ B', ‖χ t - 1‖ ≤ 1 / 2) :
    ‖((B'.card : ℂ))⁻¹ * ∑ t ∈ B', (starRingEnd ℂ) (χ t) - 1‖ ≤ 1 / 2 := by
  classical
  have hcardC : ((B'.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB').ne'
  have hcardR : (0 : ℝ) < (B'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB'
  have heq : ((B'.card : ℂ))⁻¹ * ∑ t ∈ B', (starRingEnd ℂ) (χ t) - 1 =
      ((B'.card : ℂ))⁻¹ * ∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1) := by
    have hsum1 : (∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1)) =
        (∑ t ∈ B', (starRingEnd ℂ) (χ t)) - ((B'.card : ℂ)) := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    calc ((B'.card : ℂ))⁻¹ * ∑ t ∈ B', (starRingEnd ℂ) (χ t) - 1
        = ((B'.card : ℂ))⁻¹ *
            ((∑ t ∈ B', (starRingEnd ℂ) (χ t)) - ((B'.card : ℂ))) := by
          rw [mul_sub, inv_mul_cancel₀ hcardC]
      _ = ((B'.card : ℂ))⁻¹ * ∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1) := by
          rw [hsum1]
  rw [heq, norm_mul]
  have hnorm_inv : ‖((B'.card : ℂ))⁻¹‖ = ((B'.card : ℝ))⁻¹ := by simp
  rw [hnorm_inv]
  have hsumle : ‖∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1)‖ ≤ (B'.card : ℝ) * (1 / 2) := by
    calc ‖∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1)‖
        ≤ ∑ t ∈ B', ‖(starRingEnd ℂ) (χ t) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ B', (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have heq2 : (starRingEnd ℂ) (χ t) - 1 = (starRingEnd ℂ) (χ t - 1) := by
            rw [map_sub]
            simp
          rw [heq2, Complex.norm_conj]
          exact hclose t ht
      _ = (B'.card : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ((B'.card : ℝ))⁻¹ * ‖∑ t ∈ B', ((starRingEnd ℂ) (χ t) - 1)‖
      ≤ ((B'.card : ℝ))⁻¹ * ((B'.card : ℝ) * (1 / 2)) :=
        mul_le_mul_of_nonneg_left hsumle (inv_nonneg.mpr hcardR.le)
    _ = 1 / 2 := by field_simp

/-- **Parametrized Sanders step.** For any finset `E` of characters
(`0 ∉ E`), with `D'` maximal dissociated in `E` and
`ρ' = 1/(4(|D'|+1))`, `B' = Bohr(D', ρ')`: every `χ ∈ E` is
`1/2`-close to `1` on `B'`, and some translate `x + B'` has
`S`-density at least `α(1 + (∑_{χ∈E}‖μ̂χ‖²)/4)`. -/
theorem exists_bohr_density_increment_of_finset263 {S : Finset G} (hS : S.Nonempty)
    (E : Finset (AddChar G ℂ)) (h0E : (0 : AddChar G ℂ) ∉ E) :
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ) (x : G),
      DissociatedSet D' ∧ D' ⊆ E ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      0 < ρ' ∧ (bohrSet D' ρ').Nonempty ∧
      (∀ χ ∈ E, ∀ t ∈ bohrSet D' ρ', ‖χ t - 1‖ ≤ 1 / 2) ∧
      ((S.card : ℝ) / (Fintype.card G : ℝ)) *
        (1 + (∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2) / 4) ≤
        dens127 S (bohrSet D' ρ') x ∧
      (((ρ' / 10) ^ D'.card) * (Fintype.card G : ℝ) ≤
        ((bohrSet D' ρ').card : ℝ)) := by
  classical
  obtain ⟨D', hDsub, hDdis, hDmax, -⟩ := exists_maximal_dissociated_span E
  set d : ℝ := (D'.card : ℝ) with hddef
  set ρ' : ℝ := 1 / (4 * (d + 1)) with hρ'def
  have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ'pos : 0 < ρ' := by rw [hρ'def]; positivity
  have hρ'nn : (0 : ℝ) ≤ ρ' := hρ'pos.le
  have hB'ne : (bohrSet D' ρ').Nonempty := ⟨0, zero_mem_bohrSet hρ'nn⟩
  have hclose : ∀ χ ∈ E, ∀ t ∈ bohrSet D' ρ', ‖χ t - 1‖ ≤ 1 / 2 := by
    intro χ hχ t ht
    obtain ⟨S₁, hS₁, T₁, hT₁, hrep⟩ :=
      exists_subset_add_eq_sum_of_maximal_dissociated hDdis hDmax hDsub hχ
    have ht' : t ∈ bohrSet ((∅ : Finset (AddChar G ℂ)) ∪ D') ρ' := by
      simpa using ht
    have h1 := norm_sub_one_le_of_rep ht' hS₁ hT₁ hrep
    have hcardle : S₁.card + T₁.card ≤ 2 * D'.card := by
      have hSle := Finset.card_le_card hS₁
      have hTle := Finset.card_le_card hT₁
      omega
    have hcastle : (((S₁.card + T₁.card : ℕ)) : ℝ) ≤ 2 * d := by
      rw [hddef]
      exact_mod_cast hcardle
    refine le_trans h1 (le_trans
      (mul_le_mul_of_nonneg_right hcastle hρ'nn) ?_)
    rw [hρ'def, mul_one_div,
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d + 1))]
    have heq : (1 / 2 : ℝ) * (4 * (d + 1)) = 2 * d + 2 := by ring
    rw [heq]
    linarith [hdnn]
  -- Fourier coefficients of `B'` on `E` are `≥ 1/2`.
  have hBspec : ∀ χ ∈ E, (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset (bohrSet D' ρ')) χ‖ := by
    intro χ hχ
    rw [fourierCoeff_densityOfSubset_apply hB'ne]
    have havg := norm_avg_conj_sub_one_le263 hB'ne (hclose χ hχ)
    have htri := abs_norm_sub_norm_le (((bohrSet D' ρ').card : ℂ)⁻¹ * ∑ t ∈ bohrSet D' ρ', (starRingEnd ℂ) (χ t)) (1 : ℂ)
    rw [norm_one] at htri
    have habs := (abs_le.mp (le_trans htri havg)).1
    linarith [habs]
  obtain ⟨x, hx⟩ := exists_dens_ge_alpha_mul_sum127 S (bohrSet D' ρ') hS hB'ne
  -- Lower bound for the Parseval sum `S₂ ≥ 1 + (∑_E ‖μ̂‖²)/4`.
  set f : AddChar G ℂ → ℝ := fun ψ =>
    ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset (bohrSet D' ρ')) ψ‖ ^ 2 with hfdef
  have hf0 : f 0 = 1 := by
    rw [hfdef]
    simp only []
    rw [fourierCoeff_densityOfSubset_zero hS, fourierCoeff_densityOfSubset_zero hB'ne]
    norm_num
  have hfE : ∀ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 / 4 ≤ f χ := by
    intro χ hχ
    rw [hfdef]
    simp only []
    have hb := hBspec χ hχ
    have hb2 : (1 / 2 : ℝ) ^ 2 ≤ ‖fourierCoeff (densityOfSubset (bohrSet D' ρ')) χ‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hb 2
    have hnn : (0 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 := sq_nonneg _
    calc ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 / 4
        = ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 * (1 / 2 : ℝ) ^ 2 := by ring
      _ ≤ ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset (bohrSet D' ρ')) χ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hb2 hnn
  have hsumge : (1 : ℝ) + (∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2) / 4 ≤
      ∑ ψ : AddChar G ℂ, f ψ := by
    have hsub : (∑ ψ ∈ insert (0 : AddChar G ℂ) E, f ψ) ≤ ∑ ψ : AddChar G ℂ, f ψ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun ψ _ _ => by rw [hfdef]; positivity)
    rw [Finset.sum_insert h0E, hf0] at hsub
    have hEge : (∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2) / 4 ≤
        ∑ χ ∈ E, f χ := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum hfE
    linarith [hsub, hEge]
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (Fintype.card G : ℝ) := by positivity
  have hρ'le2 : ρ' ≤ 2 := by
    rw [hρ'def]
    have h1 : (1 : ℝ) / (4 * (d + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) (by linarith [hdnn])
    linarith [h1]
  have hsize := pow_card_mul_le_card_bohrSet (Γ := D') (ρ := ρ') hρ'nn hρ'le2
  refine ⟨D', ρ', x, hDdis, hDsub, rfl, hρ'pos, hB'ne, hclose, ?_, hsize⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hαnn) hx
  calc (1 : ℝ) + (∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2) / 4
      ≤ ∑ ψ : AddChar G ℂ, f ψ := hsumge
    _ = ∑ ψ : AddChar G ℂ,
        ‖fourierCoeff (densityOfSubset S) ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset (bohrSet D' ρ')) ψ‖ ^ 2 := rfl

/-! ## §C. Corollaries: off-spectrum and `τ = √α/2` threshold -/

/-- **Off-spectrum step.** If domination fails at `1/4`, the off-spectrum
L² mass is `≥ 16·compFourth ≥ 8`, so §B with `E = off-spec` gives a
translate of `Bohr(D',ρ')` (`D'` maximal dissociated in the off-spectrum)
of density `≥ α(1+4·compFourth) ≥ 3α`.  The rank `|D'|` is uncontrolled
here (off-spectrum coefficients may be arbitrarily small); see report. -/
theorem sanders_step_offspec263 {S : Finset G} (hS : S.Nonempty)
    (hnd : ¬ compFourth S (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ) (x : G),
      DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧ 0 < ρ' ∧
      (bohrSet D' ρ').Nonempty ∧
      (∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
        ∀ t ∈ bohrSet D' ρ', ‖χ t - 1‖ ≤ 1 / 2) ∧
      ((S.card : ℝ) / (Fintype.card G : ℝ)) * (1 + 4 * compFourth S (1 / 4 : ℝ)) ≤
        dens127 S (bohrSet D' ρ') x ∧
      3 * ((S.card : ℝ) / (Fintype.card G : ℝ)) ≤ dens127 S (bohrSet D' ρ') x ∧
      (((ρ' / 10) ^ D'.card) * (Fintype.card G : ℝ) ≤
        ((bohrSet D' ρ').card : ℝ)) := by
  classical
  set E := Finset.univ.filter
    (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖fourierCoeff (densityOfSubset S) ψ‖) with hEdef
  have h0E : (0 : AddChar G ℂ) ∉ E := by
    intro hmem
    have h := (Finset.mem_filter.mp hmem).2
    rw [fourierCoeff_densityOfSubset_zero hS] at h
    norm_num at h
  obtain ⟨D', ρ', x, hDdis, _hDsub, hρ'eq, hρ'pos, hB'ne, hclose, hdens, hsize⟩ :=
    exists_bohr_density_increment_of_finset263 hS E h0E
  have hcomp := half_le_compFourth_of_not_dom263 hS hnd
  have h16 := sixteen_mul_compFourth_le263 S
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (Fintype.card G : ℝ) := by positivity
  have hSumge : 4 * compFourth S (1 / 4 : ℝ) ≤
      (∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2) / 4 := by
    have h16' : 16 * compFourth S (1 / 4 : ℝ) ≤
        ∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 := h16
    linarith [h16']
  have hdens1 : ((S.card : ℝ) / (Fintype.card G : ℝ)) *
      (1 + 4 * compFourth S (1 / 4 : ℝ)) ≤ dens127 S (bohrSet D' ρ') x :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith [hSumge]) hαnn) hdens
  have hdens3 : 3 * ((S.card : ℝ) / (Fintype.card G : ℝ)) ≤
      dens127 S (bohrSet D' ρ') x := by
    refine le_trans ?_ hdens1
    have : (3 : ℝ) ≤ 1 + 4 * compFourth S (1 / 4 : ℝ) := by linarith [hcomp]
    calc 3 * ((S.card : ℝ) / (Fintype.card G : ℝ))
        ≤ (1 + 4 * compFourth S (1 / 4 : ℝ)) *
          ((S.card : ℝ) / (Fintype.card G : ℝ)) :=
        mul_le_mul_of_nonneg_right this hαnn
      _ = ((S.card : ℝ) / (Fintype.card G : ℝ)) *
          (1 + 4 * compFourth S (1 / 4 : ℝ)) := by ring
  exact ⟨D', ρ', x, hDdis, hρ'eq, hρ'pos, hB'ne, hclose, hdens1, hdens3, hsize⟩

/-- **Threshold-`τ` step, `τ = √α/2`.** If domination fails at `1/4`, then
for `E_τ = {τ ≤ ‖μ̂‖ < 1/4}` one has `∑_{E_τ}‖μ̂‖² ≥ 4` (the `‖μ̂‖ < τ`
tail contributes `≤ τ²/α = 1/4` to the fourth mass, and the `E_τ` fourth
mass is `≥ 1/4`), so §B gives density `≥ 2α` on a translate of
`Bohr(D',ρ')` with `|D'|τ² ≤ 2log(1/α)`, i.e. `|D'| ≤ 8log(1/α)/α`. -/
theorem sanders_step_tau263 {S : Finset G} (hS : S.Nonempty)
    (hnd : ¬ compFourth S (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ) (x : G),
      DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧ 0 < ρ' ∧
      (bohrSet D' ρ').Nonempty ∧
      (D'.card : ℝ) * (Real.sqrt (((S.card : ℝ) / (Fintype.card G : ℝ))) / 2) ^ 2 ≤
        2 * Real.log (1 / (((S.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      (∀ χ ∈ D', Real.sqrt (((S.card : ℝ) / (Fintype.card G : ℝ))) / 2 ≤
        ‖fourierCoeff (densityOfSubset S) χ‖) ∧
      2 * ((S.card : ℝ) / (Fintype.card G : ℝ)) ≤ dens127 S (bohrSet D' ρ') x ∧
      (((ρ' / 10) ^ D'.card) * (Fintype.card G : ℝ) ≤
        ((bohrSet D' ρ').card : ℝ)) := by
  classical
  set α : ℝ := (S.card : ℝ) / (Fintype.card G : ℝ) with hαdef
  set τ : ℝ := Real.sqrt α / 2 with hτdef
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hαpos : 0 < α := by rw [hαdef]; positivity
  have hτnn : 0 ≤ τ := by rw [hτdef]; positivity
  have hτsq : τ ^ 2 = α / 4 := by
    rw [hτdef, div_pow, Real.sq_sqrt hαpos.le]
    norm_num
  set a : AddChar G ℂ → ℝ := fun ψ => ‖fourierCoeff (densityOfSubset S) ψ‖ with hadef
  set E := Finset.univ.filter (fun ψ : AddChar G ℂ => τ ≤ a ψ ∧ a ψ < 1 / 4) with hEdef
  set Off := Finset.univ.filter (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ a ψ) with hOffdef
  have h0E : (0 : AddChar G ℂ) ∉ E := by
    intro hmem
    have h := (Finset.mem_filter.mp hmem).2
    have ha0 : a 0 = 1 := by
      rw [hadef]
      simp only []
      rw [fourierCoeff_densityOfSubset_zero hS]
      norm_num
    rw [ha0] at h
    norm_num at h
  have hEsubOff : E ⊆ Off := by
    intro ψ hψ
    rw [hEdef] at hψ
    have h2 := (Finset.mem_filter.mp hψ).2
    rw [hOffdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, by
      push Not
      exact h2.2⟩
  -- Total off-spectrum L² mass is `1/α` (Parseval).
  have hparseval : (∑ ψ : AddChar G ℂ, (a ψ) ^ 2) = 1 / α := by
    have h := sum_norm_fourierCoeff_density_sq127 hS
    rw [hαdef, one_div_div]
    exact h
  -- Tail bound: `∑_{Off\E} a⁴ ≤ τ² * (1/α) = 1/4`.
  have htail : (∑ ψ ∈ Off \ E, (a ψ) ^ 4) ≤ 1 / 4 := by
    have hterm : ∀ ψ ∈ Off \ E, (a ψ) ^ 4 ≤ τ ^ 2 * (a ψ) ^ 2 := by
      intro ψ hψ
      have hmemOff : ψ ∈ Off := (Finset.mem_sdiff.mp hψ).1
      have hnotE : ψ ∉ E := (Finset.mem_sdiff.mp hψ).2
      have ha14 : a ψ < 1 / 4 := by
        have h := (Finset.mem_filter.mp hmemOff).2
        exact lt_of_not_ge h
      have haτ : a ψ < τ := by
        by_contra hc
        push Not at hc
        exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hc, ha14⟩)
      have hann : (0 : ℝ) ≤ a ψ := norm_nonneg _
      have hsq : (a ψ) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hann haτ.le 2
      calc (a ψ) ^ 4 = (a ψ) ^ 2 * (a ψ) ^ 2 := by ring
        _ ≤ τ ^ 2 * (a ψ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg hann 2)
    calc (∑ ψ ∈ Off \ E, (a ψ) ^ 4) ≤ ∑ ψ ∈ Off \ E, τ ^ 2 * (a ψ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = τ ^ 2 * ∑ ψ ∈ Off \ E, (a ψ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ τ ^ 2 * ∑ ψ : AddChar G ℂ, (a ψ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hτnn 2)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun ψ _ _ => pow_nonneg (norm_nonneg _) 2)
      _ = (α / 4) * (1 / α) := by rw [hτsq, hparseval]
      _ = 1 / 4 := by field_simp
  -- Fourth mass on `E` is `≥ 1/4`, hence L² mass `≥ 4`.
  have hcomp := half_le_compFourth_of_not_dom263 hS hnd
  have hsplit : (∑ ψ ∈ Off \ E, (a ψ) ^ 4) + (∑ ψ ∈ E, (a ψ) ^ 4) =
      compFourth S (1 / 4 : ℝ) := by
    have h := Finset.sum_sdiff (f := fun ψ : AddChar G ℂ => (a ψ) ^ 4) hEsubOff
    rw [h]
    rfl
  have hEfourth : (1 / 4 : ℝ) ≤ ∑ ψ ∈ E, (a ψ) ^ 4 := by linarith [htail, hcomp, hsplit]
  have hESq : (4 : ℝ) ≤ ∑ ψ ∈ E, (a ψ) ^ 2 := by
    have hterm : ∀ ψ ∈ E, 16 * (a ψ) ^ 4 ≤ (a ψ) ^ 2 := by
      intro ψ hψ
      have h2 := (Finset.mem_filter.mp hψ).2
      have hann : (0 : ℝ) ≤ a ψ := norm_nonneg _
      have hsq : (a ψ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hann h2.2.le 2
      calc 16 * (a ψ) ^ 4 = (a ψ) ^ 2 * (16 * (a ψ) ^ 2) := by ring
        _ ≤ (a ψ) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hann 2)
            norm_num at hsq ⊢
            linarith [hsq]
        _ = (a ψ) ^ 2 := mul_one _
    have hsum : 16 * (∑ ψ ∈ E, (a ψ) ^ 4) ≤ ∑ ψ ∈ E, (a ψ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    linarith [hEfourth, hsum]
  -- Apply the parametrized step to `E`.
  obtain ⟨D', ρ', x, hDdis, hDsub, hρ'eq, hρ'pos, hB'ne, _hclose, hdens, hsize⟩ :=
    exists_bohr_density_increment_of_finset263 hS E h0E
  have hspecD : ∀ χ ∈ D', τ ≤ a χ := by
    intro χ hχ
    have hχE := hDsub hχ
    exact (Finset.mem_filter.mp hχE).2.1
  have hrank : (D'.card : ℝ) * τ ^ 2 ≤ 2 * Real.log (1 / α) := by
    have h := card_mul_sq_le_two_mul_log_of_dissociated hS hDdis hτnn
      (fun χ hχ => hspecD χ hχ)
    rw [hαdef, one_div_div]
    exact h
  have hdens2 : 2 * α ≤ dens127 S (bohrSet D' ρ') x := by
    refine le_trans ?_ hdens
    have hhd : (4 : ℝ) ≤ ∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2 := hESq
    calc (2 : ℝ) * α = α * 2 := by ring
      _ ≤ α * (1 + (∑ χ ∈ E, ‖fourierCoeff (densityOfSubset S) χ‖ ^ 2) / 4) :=
          mul_le_mul_of_nonneg_left (by linarith [hhd]) hαpos.le
  refine ⟨D', ρ', x, hDdis, hρ'eq, hρ'pos, hB'ne, ?_, ?_, hdens2, hsize⟩
  · rw [hτdef, hαdef] at hrank
    exact hrank
  · intro χ hχ
    exact hspecD χ hχ

/-- **Dichotomy at `η = 1/4`.** Either fourth-mass domination holds for
`S` itself (then `bogolyubov_sharp_quarter262` applies), or the
threshold-`τ` Sanders step gives density `≥ 2α` on a translate of
`Bohr(D', 1/(4(|D'|+1)))` with `|D'|τ² ≤ 2log(1/α)`, `τ = √α/2`. -/
theorem sanders_dichotomy263 {S : Finset G} (hS : S.Nonempty) :
    compFourth S (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ) ∨
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ) (x : G),
      DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧ 0 < ρ' ∧
      (bohrSet D' ρ').Nonempty ∧
      (D'.card : ℝ) * (Real.sqrt (((S.card : ℝ) / (Fintype.card G : ℝ))) / 2) ^ 2 ≤
        2 * Real.log (1 / (((S.card : ℝ) / (Fintype.card G : ℝ)))) ∧
      2 * ((S.card : ℝ) / (Fintype.card G : ℝ)) ≤ dens127 S (bohrSet D' ρ') x ∧
      (((ρ' / 10) ^ D'.card) * (Fintype.card G : ℝ) ≤
        ((bohrSet D' ρ').card : ℝ)) := by
  by_cases hdom : compFourth S (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth S (1 / 4 : ℝ)
  · exact Or.inl hdom
  · obtain ⟨D', ρ', x, h1, h2, h3, h4, h5, _h6, h7, h8⟩ := sanders_step_tau263 hS hdom
    exact Or.inr ⟨D', ρ', x, h1, h2, h3, h4, h5, h7, h8⟩

/-! ## §D. Abstract termination from a per-step density growth -/

/-- If every non-dominating step multiplies the density by `(1+c)`,
then after `n` non-dominating steps `α₀(1+c)ⁿ ≤ αₙ`. -/
theorem alpha_ge_pow_of_not_dom263 {a : ℕ → ℝ} {α0 c : ℝ} {Dom : ℕ → Prop}
    (hc : 0 ≤ c) (ha0 : a 0 = α0)
    (hstep : ∀ j, ¬ Dom j → a j * (1 + c) ≤ a (j + 1)) :
    ∀ n, (∀ j < n, ¬ Dom j) → α0 * (1 + c) ^ n ≤ a n := by
  intro n
  induction n with
  | zero => intro _; rw [pow_zero, mul_one, ha0]
  | succ n ih =>
    intro hlt
    have hprev : α0 * (1 + c) ^ n ≤ a n := ih (fun j hj => hlt j (by omega))
    have hstepn : a n * (1 + c) ≤ a (n + 1) := hstep n (hlt n (by omega))
    have h1c : (0 : ℝ) ≤ 1 + c := by linarith [hc]
    calc α0 * (1 + c) ^ (n + 1) = (α0 * (1 + c) ^ n) * (1 + c) := by
          rw [pow_succ]; ring
      _ ≤ a n * (1 + c) := mul_le_mul_of_nonneg_right hprev h1c
      _ ≤ a (n + 1) := hstepn

/-- Termination: starting from density `α₀ ∈ (0,1/2]`, if a step either
reaches domination or multiplies density by `(1+c)`, and densities stay
`≤ 1/2`, then domination occurs within `log(2/α₀)/log(1+c) + 1` steps. -/
theorem exists_dom_le263 {a : ℕ → ℝ} {α0 c : ℝ} {Dom : ℕ → Prop}
    (hα0 : 0 < α0) (hαle : α0 ≤ 1 / 2) (hc : 0 < c)
    (ha0 : a 0 = α0) (hab : ∀ j, a j ≤ 1 / 2)
    (hstep : ∀ j, Dom j ∨ a j * (1 + c) ≤ a (j + 1)) :
    ∃ j, Dom j ∧ (j : ℝ) ≤ Real.log (2 / α0) / Real.log (1 + c) + 1 := by
  classical
  set R : ℝ := Real.log (2 / α0) / Real.log (1 + c) with hRdef
  have hlog1c : 0 < Real.log (1 + c) := Real.log_pos (by linarith [hc])
  have h2α : (4 : ℝ) ≤ 2 / α0 := by
    rw [le_div_iff₀ hα0]
    linarith [hαle]
  have hRnn : 0 ≤ R := by
    rw [hRdef]
    apply div_nonneg _ hlog1c.le
    exact Real.log_nonneg (by linarith [h2α])
  set n : ℕ := ⌊R⌋₊ + 1 with hndef
  by_cases hex : ∃ j < n, Dom j
  · obtain ⟨j, hjn, hDom⟩ := hex
    refine ⟨j, hDom, ?_⟩
    have hjle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn.le
    have hfloor : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le hRnn
    rw [hndef] at hjle
    push_cast at hjle
    linarith [hjle, hfloor]
  · exfalso
    push Not at hex
    have hgrowth := alpha_ge_pow_of_not_dom263 hc.le ha0
      (fun j hj => (hstep j).resolve_left hj) n hex
    have han : a n ≤ 1 / 2 := hab n
    have hle1 : α0 * (1 + c) ^ n ≤ 1 / 2 := le_trans hgrowth han
    have hpowle : (1 + c) ^ n ≤ 1 / (2 * α0) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α0)]
      calc (1 + c) ^ n * (2 * α0) = 2 * (α0 * (1 + c) ^ n) := by ring
        _ ≤ 2 * (1 / 2 : ℝ) := by linarith [hle1]
        _ = 1 := by norm_num
    have hlogle : (n : ℝ) * Real.log (1 + c) ≤ Real.log (2 / α0) := by
      have h1 : Real.log ((1 + c) ^ n) ≤ Real.log (2 / α0) := by
        refine le_trans (Real.log_le_log (by positivity) hpowle) ?_
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α0) hα0]
        nlinarith [hα0]
      rwa [Real.log_pow] at h1
    have hnR : R < (n : ℝ) := by
      rw [hndef]
      push_cast
      exact Nat.lt_floor_add_one R
    rw [hRdef, div_lt_iff₀ hlog1c] at hnR
    linarith [hlogle, hnR]

/-! ## §E. Budget for the FibreUniform application -/

/-- Sharp-rank budget: `d ≤ 32L`, `L ≤ 724log x + 5`, `2^88 ≤ x` give
`2^d ≤ 8exp(363x)`.  (Via in-tree `two_pow_le_K262`, whose largeness
hypothesis is `65536 ≤ x` and whose log bound is `1050log x`.) -/
theorem two_pow_le_K_of_floor263 {d : ℕ} {x α : ℝ}
    (hd : (d : ℝ) ≤ 32 * Real.log (2 / α))
    (hx88 : (2 : ℝ) ^ 88 ≤ x)
    (hL : Real.log (2 / α) ≤ 724 * Real.log x + 5) :
    ((2 : ℝ) ^ d) ≤ 8 * Real.exp (363 * x) := by
  have hx2 : (2 : ℝ) ≤ x := by
    refine le_trans ?_ hx88
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 ≤ 88 by norm_num) (a := (2 : ℝ))
    simpa using h
  have hlogx60 : (60 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 88) hx88
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9, h]
  have hL1050 : Real.log (2 / α) ≤ 1050 * Real.log x := by
    linarith [hL, hlogx60]
  have hx65536 : (65536 : ℝ) ≤ x := by
    refine le_trans ?_ hx88
    have h16 : (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
    rw [h16]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact two_pow_le_K262 hd hx65536 hL1050

/-- Quadratic-rank budget: `d ≤ 1000L²`, `L ≤ 724log x + 5`, `2^88 ≤ x`
still give `2^d ≤ 8exp(363x)`.  Proof: with `s = x^{1/4}` (iterated
sqrt), `log x = 4log s ≤ 4s`, `L ≤ 2901s`, `L² ≤ 2901²√x ≤ 2901²x/2^44`,
and `1000·2901² ≤ 363·2^44`. -/
theorem two_pow_le_K_of_sq263 {d : ℕ} {x L : ℝ}
    (hd : (d : ℝ) ≤ 1000 * L ^ 2) (hL0 : 0 ≤ L)
    (hx88 : (2 : ℝ) ^ 88 ≤ x)
    (hL : L ≤ 724 * Real.log x + 5) :
    ((2 : ℝ) ^ d) ≤ 8 * Real.exp (363 * x) := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx88
  have h144 : ((2 : ℝ) ^ 44) ^ 2 = (2 : ℝ) ^ 88 := by
    rw [← pow_mul]
  have h44le : (2 : ℝ) ^ 44 ≤ Real.sqrt x := by
    have h1 : Real.sqrt (((2 : ℝ) ^ 44) ^ 2) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (by rw [h144]; exact hx88)
    rwa [Real.sqrt_sq (by positivity)] at h1
  set s : ℝ := Real.sqrt (Real.sqrt x) with hsdef
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hs22 : (2 : ℝ) ^ 22 ≤ s := by
    have h1 : ((2 : ℝ) ^ 22) ^ 2 ≤ Real.sqrt x := by
      calc ((2 : ℝ) ^ 22) ^ 2 = (2 : ℝ) ^ 44 := by rw [← pow_mul]
        _ ≤ Real.sqrt x := h44le
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [← hsdef] at h2
    exact h2
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs22
  have hs1 : (1 : ℝ) ≤ s :=
    le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hs22
  have hs2 : s ^ 2 = Real.sqrt x := by
    rw [hsdef]
    exact Real.sq_sqrt (Real.sqrt_nonneg x)
  have hlogx : Real.log x ≤ 4 * s := by
    have h1 : Real.log s ≤ s :=
      le_trans (Real.log_le_sub_one_of_pos hspos) (by linarith [hspos])
    have h2 : Real.log s = Real.log x / 4 := by
      rw [hsdef, Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hxpos.le]
      ring
    rw [h2] at h1
    linarith [h1]
  have hLle : L ≤ 2901 * s := by
    calc L ≤ 724 * Real.log x + 5 := hL
      _ ≤ 724 * (4 * s) + 5 := by linarith [hlogx]
      _ ≤ 2901 * s := by linarith [hs1]
  have hLsq : L ^ 2 ≤ 2901 ^ 2 * Real.sqrt x := by
    calc L ^ 2 ≤ (2901 * s) ^ 2 := pow_le_pow_left₀ hL0 hLle 2
      _ = 2901 ^ 2 * Real.sqrt x := by rw [mul_pow, hs2]
  have hsqrtle : Real.sqrt x ≤ x / (2 : ℝ) ^ 44 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 44)]
    calc Real.sqrt x * (2 : ℝ) ^ 44 ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left h44le (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hxpos.le
  have hexp_arg : (d : ℝ) * Real.log 2 ≤ 363 * x := by
    have hnum : (1000 : ℝ) * 2901 ^ 2 ≤ 363 * (2 : ℝ) ^ 44 := by norm_num
    calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) := by
          calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left log_two_le_one262 (Nat.cast_nonneg _)
            _ = (d : ℝ) := mul_one _
      _ ≤ 1000 * L ^ 2 := hd
      _ ≤ 1000 * (2901 ^ 2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hLsq (by norm_num)
      _ ≤ 1000 * (2901 ^ 2 * (x / (2 : ℝ) ^ 44)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrtle (by positivity)) (by norm_num)
      _ = ((1000 * 2901 ^ 2) / (2 : ℝ) ^ 44) * x := by ring
      _ ≤ 363 * x :=
          mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 44)).mpr hnum)
            hxpos.le
  have h2d : ((2 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc ((2 : ℝ) ^ d) = Real.exp ((d : ℝ) * Real.log 2) := h2d
    _ ≤ Real.exp (363 * x) := Real.exp_le_exp.mpr hexp_arg
    _ ≤ 8 * Real.exp (363 * x) := by
        have hpos := Real.exp_pos (363 * x)
        linarith

end Erdos787Analytic.Sub293SandersIter

#print axioms Erdos787Analytic.Sub293SandersIter.specFourth_add_compFourth263
#print axioms Erdos787Analytic.Sub293SandersIter.one_le_specFourth263
#print axioms Erdos787Analytic.Sub293SandersIter.sixteen_mul_compFourth_le263
#print axioms Erdos787Analytic.Sub293SandersIter.half_le_compFourth_of_not_dom263
#print axioms Erdos787Analytic.Sub293SandersIter.exists_bohr_density_increment_of_finset263
#print axioms Erdos787Analytic.Sub293SandersIter.sanders_step_offspec263
#print axioms Erdos787Analytic.Sub293SandersIter.sanders_step_tau263
#print axioms Erdos787Analytic.Sub293SandersIter.sanders_dichotomy263
#print axioms Erdos787Analytic.Sub293SandersIter.exists_dom_le263
#print axioms Erdos787Analytic.Sub293SandersIter.two_pow_le_K_of_floor263
#print axioms Erdos787Analytic.Sub293SandersIter.two_pow_le_K_of_sq263
