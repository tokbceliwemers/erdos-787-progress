import Erdos787Analytic.BernsteinChang
import Erdos787Analytic.BohrSets

/-!
# Riesz-product Chernoff bound and the relative Chang bound

This module formalizes Sanders' relative-entropy Chernoff argument
([Sanders 2012, Lemma 4.6], via Green–Ruzsa): a set `Λ` of characters
is `K`-dissociated with respect to the uniform measure on a finset
`B₀` if every Riesz product `∏ (1 + Re (ω_λ λ))` has `B₀`-average at
most `e^K`.  For such `Λ`, the Bernstein factor bound gives
`E_{B₀} exp (∑ c_λ Re (ω_λ λ)) ≤ e^K ∏ cosh (c_λ)`.  Applied with
`f = 1_X`, `X ⊆ B₀`, Jensen over `X` and Cauchy–Schwarz then bound
`∑_{λ∈Λ} |â_λ|² ≤ 2 log (|B₀|/|X|) + 2` for `(1, μ_{B₀})`-dissociated
`Λ` — the relative Chang bound with no `d log (1/ρ)` error term.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `Λ` is `K`-dissociated with respect to the uniform measure on
`B₀` if every Riesz product has average at most `exp K`. -/
def IsDissociatedWrt (B0 : Finset G) (K : ℝ) (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ ω : AddChar G ℂ → ℂ, (∀ γ, ‖ω γ‖ ≤ 1) →
    ((B0.card : ℝ))⁻¹ * (∑ x ∈ B0, ∏ γ ∈ Λ, (1 + ((ω γ * γ x).re))) ≤
      Real.exp K

/-- Riesz–Chernoff bound: for `K`-dissociated `Λ` with respect to the
uniform measure on `B₀`, and phases `ω` in the unit disk,
`E_{B₀} exp (∑ c_γ Re (ω_γ γ)) ≤ e^K ∏ cosh (c_γ)`. -/
theorem avg_exp_sum_le_of_dissociated {B0 : Finset G} (hB0 : B0.Nonempty)
    {K : ℝ} {Λ : Finset (AddChar G ℂ)} (hΛ : IsDissociatedWrt B0 K Λ)
    {c : AddChar G ℂ → ℝ} {ω : AddChar G ℂ → ℂ}
    (hc : ∀ γ ∈ Λ, 0 ≤ c γ) (hω : ∀ γ ∈ Λ, ‖ω γ‖ ≤ 1) :
    ((B0.card : ℝ))⁻¹ * (∑ x ∈ B0, Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))) ≤
      Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ) := by
  classical
  have htanh_nn : ∀ γ ∈ Λ, 0 ≤ Real.tanh (c γ) := by
    intro γ hγ
    rw [Real.tanh_eq]
    refine div_nonneg ?_ (by positivity)
    have h := Real.exp_le_exp.mpr (show -(c γ) ≤ c γ by linarith [hc γ hγ])
    linarith [h]
  have htanh_le : ∀ γ ∈ Λ, Real.tanh (c γ) ≤ 1 := by
    intro γ hγ
    rw [Real.tanh_eq]
    refine (div_le_one (by positivity)).mpr ?_
    have h2 := Real.exp_pos (-(c γ))
    linarith [h2]
  have hpoint : ∀ x : G, Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re)) ≤
      (∏ γ ∈ Λ, Real.cosh (c γ)) *
        ∏ γ ∈ Λ, (1 + (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re)) := by
    intro x
    calc Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))
        = ∏ γ ∈ Λ, Real.exp (c γ * ((ω γ * γ x).re)) := by
          rw [Real.exp_sum]
      _ ≤ ∏ γ ∈ Λ, (Real.cosh (c γ) + ((ω γ * γ x).re) * Real.sinh (c γ)) := by
          refine Finset.prod_le_prod₀ (fun γ _ => (Real.exp_pos _).le) (fun γ hγ => ?_)
          have hnorm1 : ‖ω γ * γ x‖ ≤ 1 := by
            rw [norm_mul, AddChar.norm_apply, mul_one]
            exact hω γ hγ
          have habs : |(ω γ * γ x).re| ≤ 1 :=
            le_trans (Complex.abs_re_le_norm _) hnorm1
          exact exp_mul_le_cosh_add_sinh_mul (abs_le.mp habs).1 (abs_le.mp habs).2
      _ = (∏ γ ∈ Λ, Real.cosh (c γ)) *
            ∏ γ ∈ Λ, (1 + (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun γ hγ => ?_
          have hcosh : Real.cosh (c γ) ≠ 0 := (Real.cosh_pos _).ne'
          have hre : (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re) =
              Real.tanh (c γ) * ((ω γ * γ x).re) := by
            have heq : (ω γ * (Real.tanh (c γ) : ℂ)) * γ x =
                (Real.tanh (c γ) : ℂ) * (ω γ * γ x) := by ring
            rw [heq]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
          rw [hre, Real.tanh_eq, Real.cosh_eq, Real.sinh_eq]
          have hden : Real.exp (c γ) + Real.exp (-(c γ)) ≠ 0 :=
            (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
          field_simp [hden]
  set ω' : AddChar G ℂ → ℂ := fun γ =>
    if γ ∈ Λ then ω γ * (Real.tanh (c γ) : ℂ) else 0 with hω'def
  have hω'_eq : ∀ γ ∈ Λ, ω' γ = ω γ * (Real.tanh (c γ) : ℂ) :=
    fun γ hγ => if_pos hγ
  have hω' : ∀ γ, ‖ω' γ‖ ≤ 1 := by
    intro γ
    by_cases hγ : γ ∈ Λ
    · rw [hω'_eq γ hγ, norm_mul]
      calc ‖ω γ‖ * ‖(Real.tanh (c γ) : ℂ)‖
          ≤ 1 * 1 := mul_le_mul (hω γ hγ)
            (by simp only [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (htanh_nn γ hγ)]; exact htanh_le γ hγ)
            (norm_nonneg _)
            zero_le_one
        _ = 1 := one_mul _
    · simp [hω'def, hγ]
  calc ((B0.card : ℝ))⁻¹ * (∑ x ∈ B0, Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re)))
      ≤ ((B0.card : ℝ))⁻¹ * (∑ x ∈ B0, (∏ γ ∈ Λ, Real.cosh (c γ)) *
          ∏ γ ∈ Λ, (1 + (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((B0.card : ℝ))⁻¹ * ((∏ γ ∈ Λ, Real.cosh (c γ)) *
          (∑ x ∈ B0, ∏ γ ∈ Λ, (1 + ((ω' γ * γ x).re)))) := by
        have hprod : ∀ x ∈ B0, (∏ γ ∈ Λ, Real.cosh (c γ)) *
            ∏ γ ∈ Λ, (1 + (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re)) =
            (∏ γ ∈ Λ, Real.cosh (c γ)) *
              ∏ γ ∈ Λ, (1 + ((ω' γ * γ x).re)) := by
          intro x _
          congr 1
          exact Finset.prod_congr rfl fun γ hγ => by rw [hω'_eq γ hγ]
        rw [Finset.sum_congr rfl hprod]
        congr 1
        exact (Finset.mul_sum ..).symm
    _ = (∏ γ ∈ Λ, Real.cosh (c γ)) *
          (((B0.card : ℝ))⁻¹ * (∑ x ∈ B0, ∏ γ ∈ Λ, (1 + ((ω' γ * γ x).re)))) := by
        ring
    _ ≤ (∏ γ ∈ Λ, Real.cosh (c γ)) * Real.exp K :=
        mul_le_mul_of_nonneg_left (hΛ ω' hω')
          (Finset.prod_nonneg fun γ _ => (Real.cosh_pos _).le)
    _ = Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ) := by ring

/-- Relative Chang bound via the Riesz–Chernoff argument: if `Λ` is
`(1, μ_{B₀})`-dissociated and `X ⊆ B₀` is nonempty, then
`∑_{γ∈Λ} |â_γ|² ≤ 2 log (|B₀|/|X|) + 2`, where `â_γ` are the Fourier
coefficients of the density of `X`. -/
theorem sum_sq_le_of_isDissociatedWrt {B0 X : Finset G}
    (hX : X ⊆ B0) (hXne : X.Nonempty) (hB0 : B0.Nonempty)
    {Λ : Finset (AddChar G ℂ)} (hΛ : IsDissociatedWrt B0 1 Λ) :
    ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
      2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2 := by
  classical
  set a : AddChar G ℂ → ℂ := fun γ => fourierCoeff (densityOfSubset X) γ with hadef
  set S2 : ℝ := ∑ γ ∈ Λ, ‖a γ‖ ^ 2 with hS2def
  have ha_le : ∀ γ, ‖a γ‖ ≤ 1 :=
    fun γ => norm_fourierCoeff_densityOfSubset_le_one hXne γ
  set ω : AddChar G ℂ → ℂ := fun γ =>
    if a γ = 0 then 1 else a γ / ((‖a γ‖ : ℝ) : ℂ) with hωdef
  have hωnorm : ∀ γ, ‖ω γ‖ ≤ 1 := by
    intro γ
    by_cases h : a γ = 0
    · simp [hωdef, h]
    · have hnormpos : (0 : ℝ) < ‖a γ‖ := norm_pos_iff.mpr h
      have hωeq : ω γ = a γ / ((‖a γ‖ : ℝ) : ℂ) := by simp [hωdef, h]
      rw [hωeq, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self hnormpos.ne']
  have hωa : ∀ γ, ω γ * (starRingEnd ℂ) (a γ) = ((‖a γ‖ : ℝ) : ℂ) := by
    intro γ
    by_cases h : a γ = 0
    · simp [hωdef, h]
    · have hnormpos : (0 : ℝ) < ‖a γ‖ := norm_pos_iff.mpr h
      have hωeq : ω γ = a γ / ((‖a γ‖ : ℝ) : ℂ) := by simp [hωdef, h]
      calc ω γ * (starRingEnd ℂ) (a γ)
          = (a γ * (starRingEnd ℂ) (a γ)) / ((‖a γ‖ : ℝ) : ℂ) := by
            rw [hωeq, div_mul_eq_mul_div]
        _ = (((‖a γ‖ : ℝ) ^ 2 : ℝ) : ℂ) / ((‖a γ‖ : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((‖a γ‖ : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, pow_two,
              mul_div_cancel_left₀ _ (by exact_mod_cast hnormpos.ne' :
                ((‖a γ‖ : ℝ) : ℂ) ≠ 0)]
  set F2 : G → ℝ := fun x => ∑ γ ∈ Λ, (‖a γ‖ / 2) * ((ω γ * γ x).re) with hF2def
  have ha : ∀ γ, a γ = ((X.card : ℂ))⁻¹ * ∑ x ∈ X, (starRingEnd ℂ) (γ x) :=
    fun γ => fourierCoeff_densityOfSubset_apply hXne γ
  have hγsum : ∀ γ, ((X.card : ℂ))⁻¹ * (∑ x ∈ X, γ x) = (starRingEnd ℂ) (a γ) := by
    intro γ
    have h2 := congrArg (starRingEnd ℂ) (ha γ)
    simp only [map_mul, map_inv₀, map_sum, Complex.conj_conj, map_natCast] at h2
    exact h2.symm
  have hper : ∀ γ, ((X.card : ℝ))⁻¹ * (∑ x ∈ X, ((ω γ * γ x).re)) = ‖a γ‖ := by
    intro γ
    have hre : (∑ x ∈ X, ((ω γ * γ x).re)) = (∑ x ∈ X, (ω γ * γ x)).re :=
      (Complex.re_sum X _).symm
    have hsumx : (∑ x ∈ X, (ω γ * γ x)) = ω γ * (∑ x ∈ X, γ x) :=
      (Finset.mul_sum ..).symm
    have hcast : (((X.card : ℝ))⁻¹ : ℂ) * (∑ x ∈ X, γ x) =
        (starRingEnd ℂ) (a γ) := by
      push_cast
      exact hγsum γ
    calc ((X.card : ℝ))⁻¹ * (∑ x ∈ X, ((ω γ * γ x).re))
        = ((((X.card : ℝ))⁻¹ : ℂ) * (ω γ * (∑ x ∈ X, γ x))).re := by
          rw [hre, hsumx]
          simp [Complex.mul_re]
      _ = (ω γ * (starRingEnd ℂ) (a γ)).re := by
          congr 1
          calc (((X.card : ℝ))⁻¹ : ℂ) * (ω γ * (∑ x ∈ X, γ x)) =
              ω γ * ((((X.card : ℝ))⁻¹ : ℂ) * (∑ x ∈ X, γ x)) := by ring
            _ = ω γ * (starRingEnd ℂ) (a γ) := by rw [hcast]
      _ = ‖a γ‖ := by
          rw [hωa]
          simp only [Complex.ofReal_re]
  have hmF : ((X.card : ℝ))⁻¹ * (∑ x ∈ X, F2 x) = S2 / 2 := by
    calc ((X.card : ℝ))⁻¹ * (∑ x ∈ X, F2 x)
        = ∑ γ ∈ Λ, (‖a γ‖ / 2) *
            (((X.card : ℝ))⁻¹ * (∑ x ∈ X, ((ω γ * γ x).re))) := by
          rw [Finset.mul_sum]
          have hterm : ∀ x ∈ X, ((X.card : ℝ))⁻¹ * F2 x =
              ∑ γ ∈ Λ, (‖a γ‖ / 2) * (((X.card : ℝ))⁻¹ * ((ω γ * γ x).re)) := by
            intro x _
            simp only [hF2def]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun γ _ => by ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          exact (Finset.mul_sum ..).symm
      _ = ∑ γ ∈ Λ, (‖a γ‖ / 2) * ‖a γ‖ :=
          Finset.sum_congr rfl fun γ _ => by rw [hper γ]
      _ = ∑ γ ∈ Λ, ‖a γ‖ ^ 2 / 2 :=
          Finset.sum_congr rfl fun γ _ => by ring
      _ = S2 / 2 := (Finset.sum_div ..).symm
  have hJensen := exp_avg_le_avg_exp hXne F2 1
  simp only [one_mul] at hJensen
  rw [hmF] at hJensen
  have hB0cardpos : (0 : ℝ) < (B0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB0
  have hXcardpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXne
  have hCS : (∑ x ∈ X, Real.exp (F2 x)) ^ 2 ≤
      (X.card : ℝ) * (∑ x ∈ B0, Real.exp (2 * F2 x)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq X
      (fun x => Real.exp (F2 x)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h1
    have hexp : ∀ x : G, (Real.exp (F2 x)) ^ 2 = Real.exp (2 * F2 x) := by
      intro x
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun x _ => hexp x)] at h1
    refine le_trans h1 ?_
    calc ((∑ x ∈ X, Real.exp (2 * F2 x)) * (X.card : ℝ))
        = (X.card : ℝ) * (∑ x ∈ X, Real.exp (2 * F2 x)) := by ring
      _ ≤ (X.card : ℝ) * (∑ x ∈ B0, Real.exp (2 * F2 x)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hX
              (fun x _ _ => (Real.exp_pos _).le)) (Nat.cast_nonneg _)
  have hChernoff := avg_exp_sum_le_of_dissociated hB0 hΛ
    (c := fun γ => ‖a γ‖) (ω := ω) (fun γ _ => norm_nonneg _) (fun γ _ => hωnorm γ)
  have hF2exp : ∀ x : G, Real.exp (2 * F2 x) =
      Real.exp (∑ γ ∈ Λ, ‖a γ‖ * ((ω γ * γ x).re)) := by
    intro x
    congr 1
    simp only [hF2def]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hsumB0 : (∑ x ∈ B0, Real.exp (2 * F2 x)) ≤
      (B0.card : ℝ) * (Real.exp 1 * ∏ γ ∈ Λ, Real.cosh ‖a γ‖) := by
    calc (∑ x ∈ B0, Real.exp (2 * F2 x))
        = ∑ x ∈ B0, Real.exp (∑ γ ∈ Λ, ‖a γ‖ * ((ω γ * γ x).re)) :=
          Finset.sum_congr rfl fun x _ => hF2exp x
      _ = (B0.card : ℝ) * (((B0.card : ℝ))⁻¹ *
            (∑ x ∈ B0, Real.exp (∑ γ ∈ Λ, ‖a γ‖ * ((ω γ * γ x).re)))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hB0cardpos.ne', one_mul]
      _ ≤ (B0.card : ℝ) * (Real.exp 1 * ∏ γ ∈ Λ, Real.cosh ‖a γ‖) :=
          mul_le_mul_of_nonneg_left hChernoff (Nat.cast_nonneg _)
  have hprodcosh : (∏ γ ∈ Λ, Real.cosh ‖a γ‖) ≤ Real.exp (S2 / 2) := by
    calc (∏ γ ∈ Λ, Real.cosh ‖a γ‖)
        ≤ ∏ γ ∈ Λ, Real.exp (‖a γ‖ ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun γ _ => (Real.cosh_pos _).le)
            (fun γ _ => Real.cosh_le_exp_half_sq _)
      _ = Real.exp (∑ γ ∈ Λ, ‖a γ‖ ^ 2 / 2) := (Real.exp_sum ..).symm
      _ = Real.exp (S2 / 2) := by rw [← Finset.sum_div]
  have hexp_le : Real.exp S2 ≤
      ((B0.card : ℝ) / (X.card : ℝ)) * Real.exp 1 * Real.exp (S2 / 2) := by
    calc Real.exp S2 = (Real.exp (S2 / 2)) ^ 2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
      _ ≤ (((X.card : ℝ))⁻¹ * (∑ x ∈ X, Real.exp (F2 x))) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hJensen 2
      _ = ((X.card : ℝ))⁻¹ ^ 2 * ((∑ x ∈ X, Real.exp (F2 x)) ^ 2) := by
          rw [mul_pow]
      _ ≤ ((X.card : ℝ))⁻¹ ^ 2 * ((X.card : ℝ) *
            (∑ x ∈ B0, Real.exp (2 * F2 x))) :=
          mul_le_mul_of_nonneg_left hCS
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      _ ≤ ((X.card : ℝ))⁻¹ ^ 2 * ((X.card : ℝ) *
            ((B0.card : ℝ) * (Real.exp 1 * ∏ γ ∈ Λ, Real.cosh ‖a γ‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsumB0 (Nat.cast_nonneg _))
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      _ ≤ ((X.card : ℝ))⁻¹ ^ 2 * ((X.card : ℝ) *
            ((B0.card : ℝ) * (Real.exp 1 * Real.exp (S2 / 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprodcosh (Real.exp_pos 1).le)
                (Nat.cast_nonneg _))
              (Nat.cast_nonneg _))
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      _ = ((B0.card : ℝ) / (X.card : ℝ)) * Real.exp 1 * Real.exp (S2 / 2) := by
          field_simp [hXcardpos.ne']
  have hlogineq : S2 ≤ Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 1 + S2 / 2 := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h
    have hlog2 : Real.log (((B0.card : ℝ) / (X.card : ℝ)) * Real.exp 1 *
        Real.exp (S2 / 2)) =
        Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 1 + S2 / 2 := by
      rw [Real.log_mul (mul_ne_zero (div_ne_zero hB0cardpos.ne' hXcardpos.ne')
        (Real.exp_ne_zero 1)) (Real.exp_ne_zero _),
        Real.log_mul (div_ne_zero hB0cardpos.ne' hXcardpos.ne') (Real.exp_ne_zero 1),
        Real.log_exp, Real.log_exp]
    rwa [hlog2] at h
  show S2 ≤ 2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2
  linarith [hlogineq]

/-- Cardinality form of the relative bound: for `(1, μ_{B₀})`-dissociated
`Λ` in the `δ`-large spectrum of `X ⊆ B₀`,
`|Λ| δ² ≤ 2 log (|B₀| / |X|) + 2` — no `d log (1/ρ)` error term. -/
theorem card_mul_sq_le_of_isDissociatedWrt {B0 X : Finset G}
    (hX : X ⊆ B0) (hXne : X.Nonempty) (hB0 : B0.Nonempty)
    {Λ : Finset (AddChar G ℂ)} (hΛ : IsDissociatedWrt B0 1 Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ Λ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) :
    (Λ.card : ℝ) * δ ^ 2 ≤
      2 * Real.log (((B0.card : ℝ)) / (X.card : ℝ)) + 2 := by
  refine le_trans ?_ (sum_sq_le_of_isDissociatedWrt hX hXne hB0 hΛ)
  calc (Λ.card : ℝ) * δ ^ 2 = ∑ γ ∈ Λ, δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 :=
        Finset.sum_le_sum fun γ hγ => pow_le_pow_left₀ hδ (hspec γ hγ) 2

end Erdos787Analytic
