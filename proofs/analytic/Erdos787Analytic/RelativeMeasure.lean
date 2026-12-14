import Erdos787Analytic.BernsteinChang
import Erdos787Analytic.BohrSets

/-!
# Weighted relative Chang bound

This module generalizes `RelativeEntropy` from the uniform measure on a
finset to an arbitrary nonnegative weight `w : G → ℝ` (a probability
density when `∑ x, w x = 1`).  A set `Λ` of characters is
`K`-dissociated with respect to `w` if every Riesz product has
`w`-expectation at most `e^K`.  The Riesz--Chernoff bound and the
Jensen/Cauchy--Schwarz argument then give, for `X` on which
`w x ≥ c₀ > 0`, the bound `∑_{γ∈Λ} |â_γ|² ≤ 2 log ((c₀|X|)⁻¹) + 2K`.

This is the form needed for Sanders' local Chang argument, where `w`
is a convolution power of Bohr-set densities: `Λ` dissociated modulo
the large spectrum of `w`'s smoothing factor has small
`|ŵ(ξ)|` at every nontrivial signed sum `ξ`, hence small
`w`-relative entropy, while `w` is constant and positive on the Bohr
set containing `X`.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `Λ` is `K`-dissociated with respect to the weight `w` if every
Riesz product has `w`-expectation at most `exp K`. -/
def IsDissociatedWrtMeasure (w : G → ℝ) (K : ℝ)
    (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ ω : AddChar G ℂ → ℂ, (∀ γ, ‖ω γ‖ ≤ 1) →
    (∑ x, w x * ∏ γ ∈ Λ, (1 + ((ω γ * γ x).re))) ≤ Real.exp K

/-- Weighted Riesz--Chernoff bound. -/
theorem avg_exp_sum_le_of_isDissociatedMeasure {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) {K : ℝ} {Λ : Finset (AddChar G ℂ)}
    (hΛ : IsDissociatedWrtMeasure w K Λ)
    {c : AddChar G ℂ → ℝ} {ω : AddChar G ℂ → ℂ}
    (hc : ∀ γ ∈ Λ, 0 ≤ c γ) (hω : ∀ γ ∈ Λ, ‖ω γ‖ ≤ 1) :
    (∑ x, w x * Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re))) ≤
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
  calc (∑ x, w x * Real.exp (∑ γ ∈ Λ, c γ * ((ω γ * γ x).re)))
      ≤ ∑ x, w x * ((∏ γ ∈ Λ, Real.cosh (c γ)) *
          ∏ γ ∈ Λ, (1 + (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re))) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hpoint x) (hw x)
    _ = (∏ γ ∈ Λ, Real.cosh (c γ)) *
          (∑ x, w x * ∏ γ ∈ Λ, (1 + ((ω' γ * γ x).re))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          have hprod : (∏ γ ∈ Λ, (1 + (((ω γ * (Real.tanh (c γ) : ℂ)) * γ x).re))) =
              ∏ γ ∈ Λ, (1 + ((ω' γ * γ x).re)) :=
            Finset.prod_congr rfl fun γ hγ => by rw [hω'_eq γ hγ]
          rw [hprod]
          ring
    _ ≤ (∏ γ ∈ Λ, Real.cosh (c γ)) * Real.exp K :=
        mul_le_mul_of_nonneg_left (hΛ ω' hω')
          (Finset.prod_nonneg fun γ _ => (Real.cosh_pos _).le)
    _ = Real.exp K * ∏ γ ∈ Λ, Real.cosh (c γ) := by ring

/-- Weighted relative Chang bound: if `Λ` is `K`-dissociated with
respect to `w ≥ 0`, `X` is nonempty, and `w x ≥ c₀ > 0` on `X`, then
`∑_{γ∈Λ} |â_γ|² ≤ 2 log ((c₀|X|)⁻¹) + 2K`. -/
theorem sum_sq_le_of_isDissociatedMeasure {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) {X : Finset G} (hXne : X.Nonempty)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hwX : ∀ x ∈ X, c₀ ≤ w x)
    {K : ℝ} {Λ : Finset (AddChar G ℂ)}
    (hΛ : IsDissociatedWrtMeasure w K Λ) :
    ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 ≤
      2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K := by
  classical
  set a : AddChar G ℂ → ℂ := fun γ => fourierCoeff (densityOfSubset X) γ with hadef
  set S2 : ℝ := ∑ γ ∈ Λ, ‖a γ‖ ^ 2 with hS2def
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
  have hXcardpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXne
  have hCS0 : (∑ x ∈ X, Real.exp (F2 x)) ^ 2 ≤
      (X.card : ℝ) * (∑ x ∈ X, Real.exp (2 * F2 x)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq X
      (fun x => Real.exp (F2 x)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hexp : ∀ x : G, (Real.exp (F2 x)) ^ 2 = Real.exp (2 * F2 x) := by
      intro x
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun x _ => hexp x)] at h1
    refine le_trans h1 ?_
    rw [mul_comm]
  have hF2exp : ∀ x : G, Real.exp (2 * F2 x) =
      Real.exp (∑ γ ∈ Λ, ‖a γ‖ * ((ω γ * γ x).re)) := by
    intro x
    congr 1
    simp only [hF2def]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  have hc0sum : c₀ * (∑ x ∈ X, Real.exp (2 * F2 x)) ≤
      Real.exp K * ∏ γ ∈ Λ, Real.cosh ‖a γ‖ := by
    have h1 : c₀ * (∑ x ∈ X, Real.exp (2 * F2 x)) ≤
        ∑ x, w x * Real.exp (2 * F2 x) := by
      calc c₀ * (∑ x ∈ X, Real.exp (2 * F2 x))
          = ∑ x ∈ X, c₀ * Real.exp (2 * F2 x) := by rw [Finset.mul_sum]
        _ ≤ ∑ x ∈ X, w x * Real.exp (2 * F2 x) :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_right (hwX x hx) (Real.exp_pos _).le
        _ ≤ ∑ x, w x * Real.exp (2 * F2 x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
              (fun x _ _ => mul_nonneg (hw x) (Real.exp_pos _).le)
    have h2 : (∑ x, w x * Real.exp (2 * F2 x)) =
        ∑ x, w x * Real.exp (∑ γ ∈ Λ, ‖a γ‖ * ((ω γ * γ x).re)) :=
      Finset.sum_congr rfl fun x _ => by rw [hF2exp x]
    have h3 := avg_exp_sum_le_of_isDissociatedMeasure hw hΛ
      (c := fun γ => ‖a γ‖) (ω := ω) (fun γ _ => norm_nonneg _)
      (fun γ _ => hωnorm γ)
    exact le_trans h1 (h2 ▸ h3)
  have hprodcosh : (∏ γ ∈ Λ, Real.cosh ‖a γ‖) ≤ Real.exp (S2 / 2) := by
    calc (∏ γ ∈ Λ, Real.cosh ‖a γ‖)
        ≤ ∏ γ ∈ Λ, Real.exp (‖a γ‖ ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun γ _ => (Real.cosh_pos _).le)
            (fun γ _ => Real.cosh_le_exp_half_sq _)
      _ = Real.exp (∑ γ ∈ Λ, ‖a γ‖ ^ 2 / 2) := (Real.exp_sum ..).symm
      _ = Real.exp (S2 / 2) := by rw [← Finset.sum_div]
  have hexp_le : Real.exp S2 ≤
      (c₀ * (X.card : ℝ))⁻¹ * Real.exp K * Real.exp (S2 / 2) := by
    have hstep : (∑ x ∈ X, Real.exp (F2 x)) ^ 2 ≤
        (X.card : ℝ) * (c₀⁻¹ * (Real.exp K * ∏ γ ∈ Λ, Real.cosh ‖a γ‖)) := by
      refine le_trans hCS0 ?_
      have hle : (∑ x ∈ X, Real.exp (2 * F2 x)) ≤
          c₀⁻¹ * (Real.exp K * ∏ γ ∈ Λ, Real.cosh ‖a γ‖) :=
        (le_inv_mul_iff₀ hc₀).mpr hc0sum
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    calc Real.exp S2 = (Real.exp (S2 / 2)) ^ 2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
      _ ≤ (((X.card : ℝ))⁻¹ * (∑ x ∈ X, Real.exp (F2 x))) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hJensen 2
      _ = ((X.card : ℝ))⁻¹ ^ 2 * ((∑ x ∈ X, Real.exp (F2 x)) ^ 2) := by
          rw [mul_pow]
      _ ≤ ((X.card : ℝ))⁻¹ ^ 2 *
            ((X.card : ℝ) * (c₀⁻¹ * (Real.exp K * ∏ γ ∈ Λ, Real.cosh ‖a γ‖))) :=
          mul_le_mul_of_nonneg_left hstep
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      _ ≤ ((X.card : ℝ))⁻¹ ^ 2 *
            ((X.card : ℝ) * (c₀⁻¹ * (Real.exp K * Real.exp (S2 / 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprodcosh (Real.exp_pos K).le)
                (inv_nonneg.mpr hc₀.le))
              (Nat.cast_nonneg _))
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      _ = (c₀ * (X.card : ℝ))⁻¹ * Real.exp K * Real.exp (S2 / 2) := by
          field_simp [hXcardpos.ne', hc₀.ne']
  have hlogineq : S2 ≤ Real.log ((c₀ * (X.card : ℝ))⁻¹) + K + S2 / 2 := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h
    have hlog2 : Real.log ((c₀ * (X.card : ℝ))⁻¹ * Real.exp K *
        Real.exp (S2 / 2)) =
        Real.log ((c₀ * (X.card : ℝ))⁻¹) + K + S2 / 2 := by
      rw [Real.log_mul (mul_ne_zero (inv_ne_zero (mul_ne_zero hc₀.ne'
        hXcardpos.ne')) (Real.exp_ne_zero K)) (Real.exp_ne_zero _),
        Real.log_mul (inv_ne_zero (mul_ne_zero hc₀.ne' hXcardpos.ne'))
          (Real.exp_ne_zero K),
        Real.log_exp, Real.log_exp]
    rwa [hlog2] at h
  show S2 ≤ 2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K
  linarith [hlogineq]

/-- Cardinality form of the weighted relative bound. -/
theorem card_mul_sq_le_of_isDissociatedMeasure {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) {X : Finset G} (hXne : X.Nonempty)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hwX : ∀ x ∈ X, c₀ ≤ w x)
    {K : ℝ} {Λ : Finset (AddChar G ℂ)}
    (hΛ : IsDissociatedWrtMeasure w K Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ Λ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) :
    (Λ.card : ℝ) * δ ^ 2 ≤
      2 * Real.log ((c₀ * (X.card : ℝ))⁻¹) + 2 * K := by
  refine le_trans ?_ (sum_sq_le_of_isDissociatedMeasure hw hXne hc₀ hwX hΛ)
  calc (Λ.card : ℝ) * δ ^ 2 = ∑ γ ∈ Λ, δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ Λ, ‖fourierCoeff (densityOfSubset X) γ‖ ^ 2 :=
        Finset.sum_le_sum fun γ hγ => pow_le_pow_left₀ hδ (hspec γ hγ) 2

/-- Weighted randomisation bound: if `Δ` is dissociated modulo `S`
(no nontrivial `{-1,0,1}`-signed sum of `Δ` lies in `S`) and every
`w`-Fourier coefficient outside `S` has modulus `≤ θ`, then every
Riesz product over `Δ` has `w`-expectation at most
`1 + θ · 2^|Δ|`.  This is the expansion step of Sanders' local Chang
argument: with `θ = 4^{-k}` and `|Δ| ≤ k` the bound is `≤ 2`. -/
theorem sum_weighted_riesz_le_of_dissociatedModulo {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1)
    {S Δ : Finset (AddChar G ℂ)}
    (hdiss : ∀ ε : AddChar G ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
      (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
      (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ θ)
    {ω : AddChar G ℂ → ℂ} (hω : ∀ γ, ‖ω γ‖ ≤ 1) :
    (∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re))) ≤
      1 + θ * (2 : ℝ) ^ Δ.card := by
  classical
  set coeff : AddChar G ℂ → ℤ → ℂ := fun γ j =>
    if j = 1 then ω γ / 2
    else if j = -1 then (starRingEnd ℂ) (ω γ) / 2 else 1 with hcoeffdef
  have hcoeff1 : ∀ γ, coeff γ 1 = ω γ / 2 := fun γ => by simp [hcoeffdef]
  have hcoeff0 : ∀ γ, coeff γ 0 = 1 := fun γ => by simp [hcoeffdef]
  have hcoeffm1 : ∀ γ, coeff γ (-1) = (starRingEnd ℂ) (ω γ) / 2 :=
    fun γ => by simp [hcoeffdef]
  have hJ : ∀ j ∈ ({-1, 0, 1} : Finset ℤ), j = -1 ∨ j = 0 ∨ j = 1 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    tauto
  have hconj : ∀ (ψ : AddChar G ℂ) (x : G), (starRingEnd ℂ) (ψ x) = (ψ x)⁻¹ := by
    intro ψ x
    have h1 : (ψ x) * (starRingEnd ℂ) (ψ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
      simp
    rw [mul_comm] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hfactor : ∀ (γ : AddChar G ℂ) (x : G),
      ((1 + ((ω γ * γ x).re) : ℝ) : ℂ) =
        ∑ j ∈ ({-1, 0, 1} : Finset ℤ), coeff γ j * ((j • γ) x) := by
    intro γ x
    have hsumJ : (∑ j ∈ ({-1, 0, 1} : Finset ℤ), coeff γ j * ((j • γ) x)) =
        coeff γ (-1) * (((-1 : ℤ) • γ) x) + coeff γ 0 * (((0 : ℤ) • γ) x) +
          coeff γ 1 * (((1 : ℤ) • γ) x) := by
      rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
      ring
    have hzre : (((ω γ * γ x).re) : ℂ) =
        (ω γ * γ x + (starRingEnd ℂ) (ω γ * γ x)) / 2 := by
      rw [Complex.add_conj]
      push_cast
      ring
    calc ((1 + ((ω γ * γ x).re) : ℝ) : ℂ)
        = 1 + (ω γ * γ x + (starRingEnd ℂ) (ω γ * γ x)) / 2 := by
          push_cast
          rw [hzre]
      _ = coeff γ (-1) * (((-1 : ℤ) • γ) x) + coeff γ 0 * (((0 : ℤ) • γ) x) +
            coeff γ 1 * (((1 : ℤ) • γ) x) := by
          have hneg : (((-1 : ℤ) • γ) x) = (γ x)⁻¹ := by
            simp only [neg_one_smul]
            exact AddChar.neg_apply' γ x
          rw [hcoeffm1, hcoeff0, hcoeff1, hneg]
          simp only [one_smul, zero_smul, AddChar.zero_apply, mul_one]
          have hconj' : (starRingEnd ℂ) (ω γ * γ x) =
              (starRingEnd ℂ) (ω γ) * (γ x)⁻¹ := by
            rw [map_mul, hconj γ x]
          rw [hconj']
          simp only [zero_zsmul, AddChar.zero_apply]
          ring
      _ = ∑ j ∈ ({-1, 0, 1} : Finset ℤ), coeff γ j * ((j • γ) x) := hsumJ.symm
  have hexpand : ∀ x : G,
      ((∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)) : ℝ) : ℂ) =
        ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          ∏ γ : ↥Δ, coeff γ.val (ε γ) * (((ε γ) • γ.val) x) := by
    intro x
    calc ((∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)) : ℝ) : ℂ)
        = ∏ γ ∈ Δ, ((1 + ((ω γ * γ x).re) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
      _ = ∏ γ : ↥Δ, ((1 + ((ω γ.val * γ.val x).re) : ℝ) : ℂ) :=
          (Finset.prod_attach Δ _).symm
      _ = ∏ γ : ↥Δ, ∑ j ∈ ({-1, 0, 1} : Finset ℤ),
              coeff γ.val j * ((j • γ.val) x) :=
          Finset.prod_congr rfl fun γ _ => hfactor γ.val x
      _ = ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
              ∏ γ : ↥Δ, coeff γ.val (ε γ) * (((ε γ) • γ.val) x) :=
          Finset.prod_univ_sum _ _
  have hexpect : ((∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)) : ℝ) : ℂ) =
      ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
        (∏ γ : ↥Δ, coeff γ.val (ε γ)) *
          (∑ x, (w x : ℂ) * ((∑ γ : ↥Δ, (ε γ) • γ.val) x)) := by
    have h1 : ((∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)) : ℝ) : ℂ) =
        ∑ x, (w x : ℂ) * ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          ∏ γ : ↥Δ, coeff γ.val (ε γ) * (((ε γ) • γ.val) x) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [hexpand x]
    rw [h1]
    have h2 : (∑ x, (w x : ℂ) * ∑ ε ∈ Fintype.piFinset
          (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          ∏ γ : ↥Δ, coeff γ.val (ε γ) * (((ε γ) • γ.val) x)) =
        ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          ∑ x, (w x : ℂ) * ∏ γ : ↥Δ,
            coeff γ.val (ε γ) * (((ε γ) • γ.val) x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ε _ => by rw [Finset.mul_sum]
    rw [h2]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have h3 : ∀ x : G, (∏ γ : ↥Δ, coeff γ.val (ε γ) * (((ε γ) • γ.val) x)) =
        (∏ γ : ↥Δ, coeff γ.val (ε γ)) * ((∑ γ : ↥Δ, (ε γ) • γ.val) x) := by
      intro x
      rw [Finset.prod_mul_distrib, AddChar.sum_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h3 x]; ring
  -- Bounds for each signed sum.
  have hεmem : ∀ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
      ∀ γ : ↥Δ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1 := by
    intro ε hε γ
    exact hJ (ε γ) (Fintype.mem_piFinset.mp hε γ)
  have hnormcoeff : ∀ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
      ‖∏ γ : ↥Δ, coeff γ.val (ε γ)‖ ≤
        ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2) := by
    intro ε hε
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun γ _ => norm_nonneg _) (fun γ _ => ?_)
    rcases hεmem ε hε γ with h | h | h
    · rw [h, hcoeffm1]
      simp only [show ((-1 : ℤ) = 0) ↔ False by decide, if_false]
      rw [norm_div, Complex.norm_conj, Complex.norm_two]
      have hh := hω γ.val
      linarith [hh]
    · rw [h, hcoeff0]
      simp
    · rw [h, hcoeff1]
      simp only [show ((1 : ℤ) = 0) ↔ False by decide, if_false]
      rw [norm_div, Complex.norm_two]
      have hh := hω γ.val
      linarith [hh]
  have hsigned_notmem : ∀ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
      ε ≠ 0 → (∑ γ : ↥Δ, (ε γ) • γ.val) ∉ S := by
    intro ε hε hε0 hmem
    set ε' : AddChar G ℂ → ℤ := fun γ => if h : γ ∈ Δ then ε ⟨γ, h⟩ else 0 with hε'def
    have hε'val : ∀ γ : ↥Δ, ε' γ.val = ε γ := by
      intro γ
      simp [hε'def, γ.property]
    have hsigned : (∑ γ ∈ Δ, ε' γ • γ) = ∑ γ : ↥Δ, (ε γ) • γ.val := by
      rw [← Finset.sum_attach Δ (fun γ => ε' γ • γ)]
      exact Finset.sum_congr rfl fun γ _ => by rw [hε'val γ]
    have hmem' : (∑ γ ∈ Δ, ε' γ • γ) ∈ S := hsigned ▸ hmem
    have hall := hdiss ε' (fun γ hγ => by simp [hε'def, hγ])
      (fun γ => by
        by_cases hγ : γ ∈ Δ
        · have h1 : ε' γ = ε ⟨γ, hγ⟩ := by simp [hε'def, hγ]
          rw [h1]
          exact hεmem ε hε ⟨γ, hγ⟩
        · simp [hε'def, hγ]) hmem'
    exact hε0 (funext fun γ => by
      have h1 := hall γ.val
      rwa [hε'val γ] at h1)
  have hperbound : ∀ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
      ‖(∏ γ : ↥Δ, coeff γ.val (ε γ)) *
          (∑ x, (w x : ℂ) * ((∑ γ : ↥Δ, (ε γ) • γ.val) x))‖ ≤
        if ε = 0 then (1 : ℝ)
        else θ * ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2) := by
    intro ε hε
    by_cases hε0 : ε = 0
    · subst hε0
      simp only [if_true]
      have hcoeffprod : (∏ γ : ↥Δ, coeff γ.val ((0 : ↥Δ → ℤ) γ)) = 1 := by
        simp [hcoeff0]
      have hEw : (∑ x, (w x : ℂ) *
          ((∑ γ : ↥Δ, ((0 : ↥Δ → ℤ) γ) • γ.val) x)) = 1 := by
        simp only [Pi.zero_apply, zero_zsmul, Finset.sum_const_zero,
          AddChar.zero_apply, mul_one]
        have hcast : ((∑ x, w x : ℝ) : ℂ) = ∑ x, (w x : ℂ) := by
          rw [Complex.ofReal_sum]
        rw [← hcast, hw1]
        simp
      rw [hcoeffprod, hEw, mul_one, norm_one]
    · simp only [if_neg hε0]
      rw [norm_mul]
      have h1 := hnormcoeff ε hε
      have h2 := hθ (∑ γ : ↥Δ, (ε γ) • γ.val) (hsigned_notmem ε hε hε0)
      have hprodnn : 0 ≤ ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2) :=
        Finset.prod_nonneg fun γ _ => by split_ifs <;> norm_num
      calc ‖∏ γ : ↥Δ, coeff γ.val (ε γ)‖ *
            ‖∑ x, (w x : ℂ) * ((∑ γ : ↥Δ, (ε γ) • γ.val) x)‖
          ≤ (∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2)) * θ :=
            mul_le_mul h1 h2 (norm_nonneg _) hprodnn
        _ = θ * ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2) := by ring
  have hsumf : (∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
        ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2)) = (2 : ℝ) ^ Δ.card := by
    rw [Finset.sum_prod_piFinset ({-1, 0, 1} : Finset ℤ)
      (fun _ j => if j = 0 then (1 : ℝ) else 1 / 2)]
    have hγ2 : ∀ γ : ↥Δ, (∑ j ∈ ({-1, 0, 1} : Finset ℤ),
        (if j = 0 then (1 : ℝ) else 1 / 2)) = 2 := by
      intro γ
      rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
      norm_num
    rw [Finset.prod_congr rfl (fun γ _ => hγ2 γ : ∀ γ ∈ (Finset.univ : Finset ↥Δ),
        (∑ j ∈ ({-1, 0, 1} : Finset ℤ), (if j = 0 then (1 : ℝ) else 1 / 2)) = 2)]
    simp
  have hLHSnn : 0 ≤ ∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)) := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hw x) ?_
    refine Finset.prod_nonneg fun γ hγ => ?_
    have hnorm1 : ‖ω γ * γ x‖ ≤ 1 := by
      rw [norm_mul, AddChar.norm_apply, mul_one]
      exact hω γ
    have habs : |(ω γ * γ x).re| ≤ 1 :=
      le_trans (Complex.abs_re_le_norm _) hnorm1
    have hge := (abs_le.mp habs).1
    linarith
  have hPmem0 : (0 : ↥Δ → ℤ) ∈
      Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)) :=
    Fintype.mem_piFinset.mpr fun γ => by
      simp only [Pi.zero_apply]
      decide
  calc (∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)))
      = ‖((∑ x, w x * ∏ γ ∈ Δ, (1 + ((ω γ * γ x).re)) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHSnn]
    _ = ‖∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          (∏ γ : ↥Δ, coeff γ.val (ε γ)) *
            (∑ x, (w x : ℂ) * ((∑ γ : ↥Δ, (ε γ) • γ.val) x))‖ := by
        rw [hexpect]
    _ ≤ ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          ‖(∏ γ : ↥Δ, coeff γ.val (ε γ)) *
            (∑ x, (w x : ℂ) * ((∑ γ : ↥Δ, (ε γ) • γ.val) x))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
          (if ε = 0 then (1 : ℝ)
          else θ * ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2)) :=
        Finset.sum_le_sum hperbound
    _ = 1 + ∑ ε ∈ (Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ))).erase 0,
          θ * ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2) := by
        have h1 := Finset.add_sum_erase
          (Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)))
          (fun ε => if ε = 0 then (1 : ℝ)
            else θ * ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2)) hPmem0
        rw [← h1]
        congr 1
        · simp
        · exact Finset.sum_congr rfl fun ε hε =>
            if_neg (Finset.ne_of_mem_erase hε)
    _ ≤ 1 + θ * (2 : ℝ) ^ Δ.card := by
        have h1 : (∑ ε ∈ (Fintype.piFinset
              (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ))).erase 0,
              θ * ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2)) ≤
            θ * ∑ ε ∈ Fintype.piFinset (fun _ : ↥Δ => ({-1, 0, 1} : Finset ℤ)),
              ∏ γ : ↥Δ, (if ε γ = 0 then (1 : ℝ) else 1 / 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
            (fun ε _ _ => mul_nonneg hθ0
              (Finset.prod_nonneg fun γ _ => by split_ifs <;> norm_num))
        rw [hsumf] at h1
        linarith [h1]

/-- Corollary: if `θ · 2^|Δ| ≤ 1`, a set dissociated modulo `S` with
`w`-coefficients `≤ θ` outside `S` is `(log 2)`-dissociated with
respect to `w`. -/
theorem isDissociatedMeasure_log_two_of_dissociatedModulo {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1)
    {S Δ : Finset (AddChar G ℂ)}
    (hdiss : ∀ ε : AddChar G ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
      (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
      (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ θ)
    (hbound : θ * (2 : ℝ) ^ Δ.card ≤ 1) :
    IsDissociatedWrtMeasure w (Real.log 2) Δ := by
  intro ω hω
  refine le_trans (sum_weighted_riesz_le_of_dissociatedModulo hw hw1 hdiss hθ0 hθ hω) ?_
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  rw [hexp2]
  linarith [hbound]

/-- `Δ` is dissociated modulo `S` if no nontrivial
`{-1, 0, 1}`-signed sum of elements of `Δ` lies in `S`. -/
def IsDissociatedModulo (S Δ : Finset (AddChar G ℂ)) : Prop :=
  ∀ ε : AddChar G ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) →
    (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
    (∑ γ ∈ Δ, ε γ • γ) ∈ S → ∀ γ, ε γ = 0

/-- A maximal dissociated-modulo-`S` subset of any finset exists. -/
theorem exists_maximal_isDissociatedModulo (S Spec : Finset (AddChar G ℂ)) :
    ∃ Δ : Finset (AddChar G ℂ), Δ ⊆ Spec ∧ IsDissociatedModulo S Δ ∧
      (∀ Δ' : Finset (AddChar G ℂ), Δ' ⊆ Spec → IsDissociatedModulo S Δ' →
        Δ ⊆ Δ' → Δ' = Δ) := by
  classical
  let 𝒟 : Finset (Finset (AddChar G ℂ)) :=
    Spec.powerset.filter (IsDissociatedModulo S)
  have hne : 𝒟.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [𝒟, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      true_and]
    intro ε hsupp _ _ γ
    exact hsupp γ (Finset.notMem_empty γ)
  obtain ⟨Δ, hΔmax⟩ := Finset.exists_maximal hne
  have hΔmem : Δ ∈ 𝒟 := hΔmax.prop
  have hΔsub : Δ ⊆ Spec := (Finset.mem_filter.mp hΔmem).1 |> Finset.mem_powerset.mp
  have hΔdis : IsDissociatedModulo S Δ := (Finset.mem_filter.mp hΔmem).2
  refine ⟨Δ, hΔsub, hΔdis, ?_⟩
  intro Δ' hΔ'sub hΔ'dis hle
  have hΔ'mem : Δ' ∈ 𝒟 :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ'sub, hΔ'dis⟩
  exact Finset.Subset.antisymm (hΔmax.le_of_ge hΔ'mem hle) hle

/-- Representation modulo `S`: every `χ ∈ Spec` is a
`{-1, 0, 1}`-signed sum over a maximal dissociated-modulo-`S` set
`Δ ⊆ Spec`, plus an element of `S` (assuming `0 ∈ S` and `S` is
negation-closed). -/
theorem exists_rep_modulo_of_maximal {S Δ Spec : Finset (AddChar G ℂ)}
    (hdis : IsDissociatedModulo S Δ)
    (hmax : ∀ Δ' : Finset (AddChar G ℂ), Δ' ⊆ Spec →
      IsDissociatedModulo S Δ' → Δ ⊆ Δ' → Δ' = Δ)
    (hΔsub : Δ ⊆ Spec) (h0S : (0 : AddChar G ℂ) ∈ S)
    (hSneg : ∀ φ ∈ S, -φ ∈ S) {χ : AddChar G ℂ} (hχ : χ ∈ Spec) :
    ∃ ε : AddChar G ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) ∧
      (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
      ∃ φ ∈ S, χ = (∑ γ ∈ Δ, ε γ • γ) + φ := by
  classical
  by_cases hχΔ : χ ∈ Δ
  · refine ⟨fun γ => if γ = χ then 1 else 0, ?_, ?_, 0, h0S, ?_⟩
    · intro γ hγ
      have hγne : γ ≠ χ := fun h => hγ (h ▸ hχΔ)
      simp [hγne]
    · intro γ
      by_cases hγ : γ = χ <;> simp [hγ]
    · have hsum : (∑ γ ∈ Δ, (if γ = χ then (1 : ℤ) else 0) • γ) = χ := by
        rw [Finset.sum_eq_single χ]
        · simp
        · intro γ _ hγne
          simp [hγne]
        · intro hχmem
          exact absurd hχΔ hχmem
      rw [hsum, add_zero]
  · by_cases hins : IsDissociatedModulo S (insert χ Δ)
    · exfalso
      have heq := hmax (insert χ Δ) (Finset.insert_subset hχ hΔsub) hins
        (Finset.subset_insert χ Δ)
      exact hχΔ (heq ▸ Finset.mem_insert_self χ Δ)
    · obtain ⟨ε, hsupp, hvals, hmem, γ0, hγ0ne⟩ :
          ∃ ε : AddChar G ℂ → ℤ, (∀ γ ∉ insert χ Δ, ε γ = 0) ∧
            (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
            (∑ γ ∈ insert χ Δ, ε γ • γ) ∈ S ∧ ∃ γ, ε γ ≠ 0 := by
        unfold IsDissociatedModulo at hins
        push_neg at hins
        exact hins
      have hsumins : (∑ γ ∈ insert χ Δ, ε γ • γ) =
          ε χ • χ + (∑ γ ∈ Δ, ε γ • γ) := Finset.sum_insert hχΔ
      have hsuppΔ : ∀ γ ∉ Δ, γ ≠ χ → ε γ = 0 := by
        intro γ hγ hγne
        refine hsupp γ ?_
        simp only [Finset.mem_insert, not_or]
        exact ⟨hγne, hγ⟩
      by_cases hεχ : ε χ = 0
      · exfalso
        have hmemΔ : (∑ γ ∈ Δ, ε γ • γ) ∈ S := by
          have h1 : (∑ γ ∈ Δ, ε γ • γ) = ∑ γ ∈ insert χ Δ, ε γ • γ := by
            rw [hsumins, hεχ]
            simp
          rw [h1]
          exact hmem
        have hall := hdis ε (fun γ hγ => by
          by_cases hγ' : γ = χ
          · rw [hγ']; exact hεχ
          · exact hsuppΔ γ hγ hγ') hvals hmemΔ
        exact hγ0ne (hall γ0)
      · rcases hvals χ with hχv | hχv | hχv
        · -- `ε χ = -1`: take `ε' = ε` off `χ` and `0` at `χ`, `φ = -ξ`.
          refine ⟨fun γ => if γ = χ then 0 else ε γ, ?_, ?_,
            -(∑ γ ∈ insert χ Δ, ε γ • γ), hSneg _ hmem, ?_⟩
          · intro γ hγ
            by_cases hγ' : γ = χ
            · simp [hγ']
            · simp only [hγ', if_false]
              exact hsuppΔ γ hγ hγ'
          · intro γ
            by_cases hγ' : γ = χ
            · simp [hγ']
            · simp only [hγ', if_false]
              exact hvals γ
          · have hsumε' : (∑ γ ∈ Δ, (if γ = χ then (0 : ℤ) else ε γ) • γ) =
                ∑ γ ∈ Δ, ε γ • γ :=
              Finset.sum_congr rfl fun γ hγ => by
                have hγne : γ ≠ χ := fun h => hχΔ (h ▸ hγ)
                simp [hγne]
            have hξ : (∑ γ ∈ insert χ Δ, ε γ • γ) =
                -χ + (∑ γ ∈ Δ, ε γ • γ) := by
              rw [hsumins, hχv]
              simp
            rw [hsumε', hξ]
            abel
        · exact absurd hχv hεχ
        · -- `ε χ = 1`: take `ε' = -ε` off `χ` and `0` at `χ`, `φ = ξ`.
          refine ⟨fun γ => if γ = χ then 0 else -ε γ, ?_, ?_,
            (∑ γ ∈ insert χ Δ, ε γ • γ), hmem, ?_⟩
          · intro γ hγ
            by_cases hγ' : γ = χ
            · simp [hγ']
            · simp only [hγ', if_false]
              rw [hsuppΔ γ hγ hγ']
              simp
          · intro γ
            by_cases hγ' : γ = χ
            · simp [hγ']
            · simp only [hγ', if_false]
              rcases hvals γ with h | h | h <;> simp [h]
          · have hsumε' : (∑ γ ∈ Δ, (if γ = χ then (0 : ℤ) else -ε γ) • γ) =
                -(∑ γ ∈ Δ, ε γ • γ) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun γ hγ => ?_
              have hγne : γ ≠ χ := fun h => hχΔ (h ▸ hγ)
              simp [hγne]
            have hξ : (∑ γ ∈ insert χ Δ, ε γ • γ) =
                χ + (∑ γ ∈ Δ, ε γ • γ) := by
              rw [hsumins, hχv]
              simp
            rw [hsumε', hξ]
            abel

end Erdos787Analytic
