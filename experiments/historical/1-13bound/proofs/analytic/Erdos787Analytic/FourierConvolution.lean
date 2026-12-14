import Erdos787Analytic.FiniteFourier

/-!
# Fourier coefficients of convolutions and translations

This module proves the convolution and translation formulas for the
normalized Fourier coefficients defined in `FiniteFourier`, together with
the coefficient formula for iterated expectation convolutions.  These are
the elementary Fourier inputs behind the `r`-fold smoothing measure in the
Beker A.5 bootstrap.

Chang's logarithmic large-spectrum theorem and the full Beker A.5 argument
are not proved here.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Expectation convolution on `G`. -/
noncomputable def convExp (f g : G → ℂ) (z : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y, f y * g (z - y)

/-- Identity for expectation convolution, scaled so that its Fourier
coefficients are all `1`. -/
noncomputable def deltaFun : G → ℂ :=
  fun z => if z = 0 then (Fintype.card G : ℂ) else 0

/-- Iterated expectation convolutions. -/
noncomputable def iterConv (f : G → ℂ) : ℕ → G → ℂ
  | 0 => deltaFun
  | r + 1 => convExp (iterConv f r) f

omit [DecidableEq G] in
/-- Fourier coefficient of a translation `z ↦ f (z - a)`. -/
theorem fourierCoeff_translate (f : G → ℂ) (a : G) (ψ : AddChar G ℂ) :
    fourierCoeff (fun z => f (z - a)) ψ =
      (starRingEnd ℂ) (ψ a) * fourierCoeff f ψ := by
  unfold fourierCoeff
  calc
    (Fintype.card G : ℂ)⁻¹ *
        ∑ x, f (x - a) * (starRingEnd ℂ) (ψ x) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ u, f u * (starRingEnd ℂ) (ψ (a + u)) := by
      congr 1
      rw [← Equiv.sum_comp (Equiv.addLeft a)
        (fun x => f (x - a) * (starRingEnd ℂ) (ψ x))]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    _ = (starRingEnd ℂ) (ψ a) *
          ((Fintype.card G : ℂ)⁻¹ *
            ∑ u, f u * (starRingEnd ℂ) (ψ u)) := by
      simp only [Finset.mul_sum, AddChar.map_add_eq_mul, map_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring

/-- Fourier coefficient of the convolution identity. -/
theorem fourierCoeff_deltaFun (ψ : AddChar G ℂ) :
    fourierCoeff deltaFun ψ = 1 := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold fourierCoeff deltaFun
  simp [hN]

omit [DecidableEq G] in
/-- Convolution theorem for normalized Fourier coefficients. -/
theorem fourierCoeff_convExp (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (convExp f g) ψ =
      fourierCoeff f ψ * fourierCoeff g ψ := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold fourierCoeff convExp
  have hinner : ∀ y : G,
      (∑ z, f y * g (z - y) * (starRingEnd ℂ) (ψ z)) =
        (f y * (starRingEnd ℂ) (ψ y)) *
          ∑ u, g u * (starRingEnd ℂ) (ψ u) := by
    intro y
    calc
      (∑ z, f y * g (z - y) * (starRingEnd ℂ) (ψ z)) =
          ∑ u, f y * g u * (starRingEnd ℂ) (ψ (y + u)) := by
        rw [← Equiv.sum_comp (Equiv.addLeft y)
          (fun z => f y * g (z - y) * (starRingEnd ℂ) (ψ z))]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp
      _ = (f y * (starRingEnd ℂ) (ψ y)) *
            ∑ u, g u * (starRingEnd ℂ) (ψ u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [AddChar.map_add_eq_mul, map_mul]
        ring
  calc
    (Fintype.card G : ℂ)⁻¹ *
        ∑ z, ((Fintype.card G : ℂ)⁻¹ *
          ∑ y, f y * g (z - y)) * (starRingEnd ℂ) (ψ z) =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ z, ∑ y, f y * g (z - y) * (starRingEnd ℂ) (ψ z) := by
      have hstep : (Fintype.card G : ℂ)⁻¹ *
            ∑ z, ((Fintype.card G : ℂ)⁻¹ *
              ∑ y, f y * g (z - y)) * (starRingEnd ℂ) (ψ z) =
          ∑ z, ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
            ∑ y, f y * g (z - y) * (starRingEnd ℂ) (ψ z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [hstep, ← Finset.mul_sum]
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ y, ∑ z, f y * g (z - y) * (starRingEnd ℂ) (ψ z) := by
      congr 1
      exact Finset.sum_comm
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ((∑ y, f y * (starRingEnd ℂ) (ψ y)) *
            (∑ u, g u * (starRingEnd ℂ) (ψ u))) := by
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => hinner y
    _ = ((Fintype.card G : ℂ)⁻¹ *
          ∑ y, f y * (starRingEnd ℂ) (ψ y)) *
        ((Fintype.card G : ℂ)⁻¹ *
          ∑ u, g u * (starRingEnd ℂ) (ψ u)) := by ring

/-- Coefficients of iterated convolutions are powers. -/
theorem fourierCoeff_iterConv (f : G → ℂ) (ψ : AddChar G ℂ) :
    ∀ r : ℕ, fourierCoeff (iterConv f r) ψ = (fourierCoeff f ψ) ^ r := by
  intro r
  induction r with
  | zero => simp [iterConv, fourierCoeff_deltaFun]
  | succ r ih =>
      rw [iterConv, fourierCoeff_convExp, ih, pow_succ]

/-- Off-spectrum decay for iterated convolutions. -/
theorem norm_fourierCoeff_iterConv_le (f : G → ℂ) (ψ : AddChar G ℂ) (r : ℕ)
    (h : ‖fourierCoeff f ψ‖ ≤ 1 / 2) :
    ‖fourierCoeff (iterConv f r) ψ‖ ≤ (1 / 2) ^ r := by
  rw [fourierCoeff_iterConv, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h r

end Erdos787Analytic
