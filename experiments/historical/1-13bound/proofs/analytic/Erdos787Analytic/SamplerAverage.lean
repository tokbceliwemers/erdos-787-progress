import Erdos787Analytic.SamplerMomentBound
import Mathlib.Analysis.Convex.Mul

/-!
# Power-mean averages over subsets (the Hoelder step of the sampler)

Hölder's inequality in the form needed by audit §1: error averages
over a translate of `A'_1` are bounded by `eζ` from the `L^{p₀}`
bound over `B#`.  This module proves the finite power-mean
inequality `(avg_s E)^p ≤ avg_s (E^p)` (Jensen for `x ↦ x^p` on
`[0,∞)`), its subset form `≤ (|t|/|s|) ζ^p` when
`avg_t (E^p) ≤ ζ^p`, and the root form: if additionally
`|t|/|s| ≤ e^p` then `avg_s E ≤ eζ`.
-/

namespace Erdos787Analytic

open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Power-mean inequality on a nonempty finset. -/
theorem avg_pow_le_avg_pow {s : Finset Ω} (hs : s.Nonempty)
    {E : Ω → ℝ} (hE : ∀ x ∈ s, 0 ≤ E x) (p : ℕ) :
    (((s.card : ℝ))⁻¹ * ∑ x ∈ s, E x) ^ p ≤
      ((s.card : ℝ))⁻¹ * ∑ x ∈ s, (E x) ^ p := by
  have hcard : ((s.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have hw : ∀ x ∈ s, 0 ≤ ((s.card : ℝ))⁻¹ :=
    fun x _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw1 : (∑ x ∈ s, ((s.card : ℝ))⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have h := (convexOn_pow (𝕜 := ℝ) p).map_sum_le (t := s)
    (w := fun _ => ((s.card : ℝ))⁻¹) (p := E) hw hw1
    (fun x hx => hE x hx)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact h

/-- Subset form: power-mean over a subset `s ⊆ t` is at most
`(|t|/|s|) ζ^p` when the `p`-moment over `t` is at most `ζ^p`. -/
theorem avg_pow_le_of_subset_avg_pow {s t : Finset Ω} (hst : s ⊆ t)
    (hs : s.Nonempty) (ht : t.Nonempty)
    {E : Ω → ℝ} (hE : ∀ x ∈ t, 0 ≤ E x) (p : ℕ)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h : ((t.card : ℝ))⁻¹ * ∑ x ∈ t, (E x) ^ p ≤ ζ ^ p) :
    (((s.card : ℝ))⁻¹ * ∑ x ∈ s, E x) ^ p ≤
      ((t.card : ℝ) / (s.card : ℝ)) * ζ ^ p := by
  have hscard : ((s.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have htcard : ((t.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  refine le_trans (avg_pow_le_avg_pow hs (fun x hx => hE x (hst hx)) p) ?_
  calc ((s.card : ℝ))⁻¹ * ∑ x ∈ s, (E x) ^ p
      ≤ ((s.card : ℝ))⁻¹ * ∑ x ∈ t, (E x) ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hst
            (fun x hx _ => pow_nonneg (hE x hx) p))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((t.card : ℝ) / (s.card : ℝ)) *
          (((t.card : ℝ))⁻¹ * ∑ x ∈ t, (E x) ^ p) := by
        field_simp [hscard, htcard]
    _ ≤ ((t.card : ℝ) / (s.card : ℝ)) * ζ ^ p :=
        mul_le_mul_of_nonneg_left h
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Root form: if `|t| / |s| ≤ e^p` then `avg_s E ≤ eζ`. -/
theorem avg_le_exp_mul_of_subset_avg_pow {s t : Finset Ω} (hst : s ⊆ t)
    (hs : s.Nonempty) (ht : t.Nonempty)
    {E : Ω → ℝ} (hE : ∀ x ∈ t, 0 ≤ E x) (p : ℕ) (hp : p ≠ 0)
    {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h : ((t.card : ℝ))⁻¹ * ∑ x ∈ t, (E x) ^ p ≤ ζ ^ p)
    (hratio : ((t.card : ℝ) / (s.card : ℝ)) ≤ Real.exp p) :
    ((s.card : ℝ))⁻¹ * ∑ x ∈ s, E x ≤ Real.exp 1 * ζ := by
  have hXnn : 0 ≤ ((s.card : ℝ))⁻¹ * ∑ x ∈ s, E x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x hx => hE x (hst hx))
  refine (pow_le_pow_iff_left₀ hXnn
    (mul_nonneg (Real.exp_pos 1).le hζ) hp).mp ?_
  refine le_trans (avg_pow_le_of_subset_avg_pow hst hs ht hE p hζ h) ?_
  calc ((t.card : ℝ) / (s.card : ℝ)) * ζ ^ p
      ≤ Real.exp p * ζ ^ p :=
        mul_le_mul_of_nonneg_right hratio (pow_nonneg hζ p)
    _ = (Real.exp 1 * ζ) ^ p := by
        rw [mul_pow, ← Real.exp_nat_mul]
        simp

/-- Averaging the pointwise moment bound (5) over `x ∈ X`: if for
every `x ∈ X` the `p`-th moment of the error over tuples is at most
`K^p`, then the tuple-average of the `X`-averaged `p`-th moment is
at most `K^p` (finite Fubini). -/
theorem sum_weighted_avg_pow_le_of_pointwise {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : Finset Ω} (hX : X.Nonempty)
    {wT : ι → ℝ} (hwT : ∀ a, 0 ≤ wT a)
    {E : ι → Ω → ℝ} (hE : ∀ a x, 0 ≤ E a x) (p : ℕ)
    {K : ℝ} (hpoint : ∀ x ∈ X, (∑ a, wT a * (E a x) ^ p) ≤ K ^ p) :
    (∑ a, wT a * (((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p)) ≤ K ^ p := by
  have hcard : ((X.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hX).ne'
  calc (∑ a, wT a * (((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p))
      = ((X.card : ℝ))⁻¹ * ∑ x ∈ X, ∑ a, wT a * (E a x) ^ p := by
        have h1 : ∀ a : ι, wT a * (((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p) =
            ((X.card : ℝ))⁻¹ * ∑ x ∈ X, wT a * (E a x) ^ p := by
          intro a
          calc wT a * (((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p)
              = ((X.card : ℝ))⁻¹ * (wT a * ∑ x ∈ X, (E a x) ^ p) := by ring
            _ = ((X.card : ℝ))⁻¹ * ∑ x ∈ X, wT a * (E a x) ^ p := by
                rw [Finset.mul_sum]
        calc (∑ a, wT a * (((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p))
            = ∑ a, ((X.card : ℝ))⁻¹ * ∑ x ∈ X, wT a * (E a x) ^ p :=
              Finset.sum_congr rfl fun a _ => h1 a
          _ = ((X.card : ℝ))⁻¹ * ∑ a, ∑ x ∈ X, wT a * (E a x) ^ p :=
              (Finset.mul_sum ..).symm
          _ = ((X.card : ℝ))⁻¹ * ∑ x ∈ X, ∑ a, wT a * (E a x) ^ p := by
              rw [Finset.sum_comm]
    _ ≤ ((X.card : ℝ))⁻¹ * ∑ _x ∈ X, K ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = K ^ p := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard, one_mul]

/-- Markov step (6), averaged over `X`: if `2K^p ≤ ζ^p`, at least
half of the tuple weight has `X`-averaged `p`-th error moment at
most `ζ^p`. -/
theorem half_good_avg_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset Ω} (hX : X.Nonempty)
    {wT : ι → ℝ} (hwT0 : ∀ a, 0 ≤ wT a) (hwT1 : (∑ a, wT a) = 1)
    {E : ι → Ω → ℝ} (hE : ∀ a x, 0 ≤ E a x) (p : ℕ)
    {K ζ : ℝ} (hK0 : 0 ≤ K) (hζ : 0 < ζ)
    (hmoment : ∀ x ∈ X, (∑ a, wT a * (E a x) ^ p) ≤ K ^ p)
    (hKζ : 2 * K ^ p ≤ ζ ^ p) :
    (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
      (fun a => ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p ≤ ζ ^ p), wT a := by
  have havg : ∀ x ∈ X, (∑ a, wT a * (E a x) ^ p) ≤ K ^ p := hmoment
  have hmoment' : EmpiricalTailMoment wT
      (fun a => ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p) 1 (K ^ p) := by
    unfold EmpiricalTailMoment
    simp only [pow_one]
    exact sum_weighted_avg_pow_le_of_pointwise hX hwT0 hE p havg
  have hE' : ∀ a, 0 ≤ ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p :=
    fun a => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ => pow_nonneg (hE a x) p)
  exact half_good_of_tail_moment wT hwT0 hwT1 _ hE' le_rfl
    (pow_nonneg hK0 p) (pow_pos hζ p) hmoment' hKζ

end Erdos787Analytic
