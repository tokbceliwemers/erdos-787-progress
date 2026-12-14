import Mathlib

/-!
# Finite Fourier analysis on an abelian group

This module begins the finite-abelian Fourier infrastructure needed for the
Beker A.5 bootstrap in the `1/13` synthesis.  It uses Mathlib's character
orthogonality and Pontryagin duality for finite abelian groups
(`AddChar.sum_apply_eq_ite`, `AddChar.card_eq`) to define normalized Fourier
coefficients and prove Fourier inversion, Parseval's identity, and the
Parseval bound for the large spectrum.

Chang's logarithmic large-spectrum theorem, the relative Chang--Sanders
step, and the rest of Beker A.5 are not proved here.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Normalized Fourier coefficient of `f : G → ℂ` at a character `ψ`. -/
noncomputable def fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * (starRingEnd ℂ) (ψ x)

/-- Orthogonality over the dual group. -/
theorem sum_char_mul_conj (x y : G) :
    ∑ ψ : AddChar G ℂ, ψ x * (starRingEnd ℂ) (ψ y) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ ψ : AddChar G ℂ,
      ψ x * (starRingEnd ℂ) (ψ y) = ψ (x - y) := by
    intro ψ
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  calc
    ∑ ψ : AddChar G ℂ, ψ x * (starRingEnd ℂ) (ψ y) =
        ∑ ψ : AddChar G ℂ, ψ (x - y) :=
      Finset.sum_congr rfl fun ψ _ => hterm ψ
    _ = if x - y = 0 then (Fintype.card G : ℂ) else 0 :=
      AddChar.sum_apply_eq_ite (x - y)
    _ = if x = y then (Fintype.card G : ℂ) else 0 := by
      by_cases h : x = y <;> simp [h, sub_eq_zero]

/-- Fourier inversion. -/
theorem fourier_inversion (f : G → ℂ) (x : G) :
    f x = ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x := by
  symm
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ ψ : AddChar G ℂ, (∑ y, f y * (starRingEnd ℂ) (ψ y)) * ψ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [fourierCoeff, mul_assoc]
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ y, ∑ ψ : AddChar G ℂ,
            (f y * (starRingEnd ℂ) (ψ y)) * ψ x := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Finset.sum_mul]
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ y, f y * (∑ ψ : AddChar G ℂ, ψ x * (starRingEnd ℂ) (ψ y)) := by
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      ring
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ y, f y * (if x = y then (Fintype.card G : ℂ) else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_char_mul_conj]
    _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
      congr 1
      have hterm : ∀ y : G,
          f y * (if x = y then (Fintype.card G : ℂ) else 0) =
            if y = x then f y * (Fintype.card G : ℂ) else 0 := by
        intro y
        by_cases h : x = y <;> simp [h, eq_comm]
      rw [Finset.sum_congr rfl fun y _ => hterm y,
        Finset.sum_ite_eq' Finset.univ x]
      simp
    _ = f x := by
      field_simp

omit [DecidableEq G] in
/-- Conjugate of a Fourier coefficient. -/
theorem conj_fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) :
    (starRingEnd ℂ) (fourierCoeff f ψ) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ x, (starRingEnd ℂ) (f x) * ψ x := by
  simp [fourierCoeff, map_mul, map_sum]

/-- Parseval's identity in complex form. -/
theorem fourier_parseval_complex (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ,
        fourierCoeff f ψ * (starRingEnd ℂ) (fourierCoeff f ψ) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ x, f x * (starRingEnd ℂ) (f x) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have horth : ∀ x y : G,
      (∑ ψ : AddChar G ℂ, (starRingEnd ℂ) (ψ x) * ψ y) =
        if y = x then (Fintype.card G : ℂ) else 0 := by
    intro x y
    calc
      (∑ ψ : AddChar G ℂ, (starRingEnd ℂ) (ψ x) * ψ y) =
          ∑ ψ : AddChar G ℂ, ψ y * (starRingEnd ℂ) (ψ x) :=
        Finset.sum_congr rfl fun ψ _ => mul_comm _ _
      _ = if y = x then (Fintype.card G : ℂ) else 0 :=
        sum_char_mul_conj y x
  have hexpand : ∀ ψ : AddChar G ℂ,
      fourierCoeff f ψ * (starRingEnd ℂ) (fourierCoeff f ψ) =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ x, ∑ y, (f x * (starRingEnd ℂ) (f y)) *
            ((starRingEnd ℂ) (ψ x) * ψ y) := by
    intro ψ
    rw [conj_fourierCoeff, fourierCoeff]
    have hfactor :
        ((Fintype.card G : ℂ)⁻¹ *
            (∑ x, f x * (starRingEnd ℂ) (ψ x))) *
          ((Fintype.card G : ℂ)⁻¹ *
            (∑ y, (starRingEnd ℂ) (f y) * ψ y)) =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ((∑ x, f x * (starRingEnd ℂ) (ψ x)) *
            (∑ y, (starRingEnd ℂ) (f y) * ψ y)) := by ring
    rw [hfactor, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  calc
    ∑ ψ : AddChar G ℂ,
        fourierCoeff f ψ * (starRingEnd ℂ) (fourierCoeff f ψ) =
        ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ ψ : AddChar G ℂ, ∑ x, ∑ y,
            (f x * (starRingEnd ℂ) (f y)) *
              ((starRingEnd ℂ) (ψ x) * ψ y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ => hexpand ψ
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ x, ∑ y, ∑ ψ : AddChar G ℂ,
            (f x * (starRingEnd ℂ) (f y)) *
              ((starRingEnd ℂ) (ψ x) * ψ y) := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ x, ∑ y, (f x * (starRingEnd ℂ) (f y)) *
            (if y = x then (Fintype.card G : ℂ) else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, horth x y]
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ((∑ x, f x * (starRingEnd ℂ) (f x)) * (Fintype.card G : ℂ)) := by
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hterm : ∀ y : G,
          (f x * (starRingEnd ℂ) (f y)) *
              (if y = x then (Fintype.card G : ℂ) else 0) =
            if y = x then
              (f x * (starRingEnd ℂ) (f x)) * (Fintype.card G : ℂ) else 0 := by
        intro y
        by_cases h : y = x <;> simp [h]
      rw [Finset.sum_congr rfl fun y _ => hterm y,
        Finset.sum_ite_eq' Finset.univ x]
      simp
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ x, f x * (starRingEnd ℂ) (f x) := by
      field_simp

/-- Parseval's identity in real norm-square form. -/
theorem fourier_parseval (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hψ : ∀ ψ : AddChar G ℂ,
      ((‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) =
        fourierCoeff f ψ * (starRingEnd ℂ) (fourierCoeff f ψ) := by
    intro ψ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hx : ∀ x : G,
      ((‖f x‖ ^ 2 : ℝ) : ℂ) = f x * (starRingEnd ℂ) (f x) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    ((∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) =
        ∑ ψ : AddChar G ℂ,
          fourierCoeff f ψ * (starRingEnd ℂ) (fourierCoeff f ψ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun ψ _ => hψ ψ
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ x, f x * (starRingEnd ℂ) (f x) :=
      fourier_parseval_complex f
    _ = (((Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => (hx x).symm

/-- Parseval bound for the large spectrum at threshold `η`. -/
theorem card_largeSpectrum_le (f : G → ℂ) {η : ℝ} (hη : 0 < η) :
    ((Finset.univ.filter
        (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff f ψ‖)).card : ℝ) * η ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  rw [← fourier_parseval]
  calc
    ((Finset.univ.filter
        (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff f ψ‖)).card : ℝ) * η ^ 2 =
        ∑ _ψ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff f ψ‖), η ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ψ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff f ψ‖),
          ‖fourierCoeff f ψ‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro ψ hψ
      exact pow_le_pow_left₀ hη.le (Finset.mem_filter.mp hψ).2 2
    _ ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ψ _ _ => sq_nonneg _)

end Erdos787Analytic
