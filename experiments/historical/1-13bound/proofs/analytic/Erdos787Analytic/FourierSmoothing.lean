import Erdos787Analytic.FourierConvolution
import Erdos787Analytic.BohrSets

/-!
# Fourier smoothing estimate for the Beker A.5 bootstrap

This module proves the smoothing estimate (19) in the proof of
Beker's Theorem A.5: for `f` on a finite abelian group,
`‖f(·+t) - f‖∞ ≤ ∑_γ |f̂(γ)| |γ(t) - 1|` by Fourier inversion, and
specialized to `f = μ_X^{*r} * F` using
`fourierCoeff_convExp` and `fourierCoeff_iterConv`.  The split form
bounds the sum by `(ν + 2^{1-r}) ∑_γ |F̂(γ)|` when the characters with
`|μ̂_X(γ)| > 1/2` (the large spectrum) satisfy `|γ(t) - 1| ≤ ν`, and
the averaged form averages over `t` in a Bohr set where those
characters are `ν`-close to `1`.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Translation estimate by Fourier inversion. -/
theorem norm_sub_translate_le {f : G → ℂ} {t x : G} :
    ‖f (x + t) - f x‖ ≤ ∑ γ, ‖fourierCoeff f γ‖ * ‖γ t - 1‖ := by
  calc ‖f (x + t) - f x‖
      = ‖∑ γ, fourierCoeff f γ * γ x * (γ t - 1)‖ := by
        rw [fourier_inversion f (x + t), fourier_inversion f x,
          ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [AddChar.map_add_eq_mul]
        ring
    _ ≤ ∑ γ, ‖fourierCoeff f γ * γ x * (γ t - 1)‖ := norm_sum_le _ _
    _ = ∑ γ, ‖fourierCoeff f γ‖ * ‖γ t - 1‖ := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one]

/-- Smoothing estimate: translating the `r`-fold smoothed convolution
changes it by at most the weighted spectral sum. -/
theorem norm_sub_translate_conv_iter_le {μX F : G → ℂ} {r : ℕ} {t x : G} :
    ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
      ∑ γ, ‖fourierCoeff μX γ‖ ^ r * ‖fourierCoeff F γ‖ * ‖γ t - 1‖ := by
  refine le_trans (norm_sub_translate_le (f := convExp (iterConv μX r) F)
    (t := t) (x := x)) ?_
  refine Finset.sum_le_sum fun γ _ => ?_
  have hcoeff : fourierCoeff (convExp (iterConv μX r) F) γ =
      (fourierCoeff μX γ) ^ r * fourierCoeff F γ := by
    rw [fourierCoeff_convExp, fourierCoeff_iterConv]
  rw [hcoeff, norm_mul, norm_pow]

/-- Split-spectrum smoothing estimate: characters in `Spec` are
`ν`-close to `1` at `t`; off `Spec`, `|μ̂_X| ≤ 1/2` gives decay
`2 (1/2)^r`. -/
theorem norm_sub_translate_conv_iter_le_split {μX F : G → ℂ} {r : ℕ} {t x : G}
    {Spec : Finset (AddChar G ℂ)} {ν : ℝ}
    (hν : 0 ≤ ν) (hμX : ∀ γ, ‖fourierCoeff μX γ‖ ≤ 1)
    (hSpec : ∀ γ ∈ Spec, ‖γ t - 1‖ ≤ ν)
    (hoff : ∀ γ ∉ Spec, ‖fourierCoeff μX γ‖ ≤ 1 / 2) :
    ‖convExp (iterConv μX r) F (x + t) - convExp (iterConv μX r) F x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
  refine le_trans norm_sub_translate_conv_iter_le ?_
  calc (∑ γ, ‖fourierCoeff μX γ‖ ^ r * ‖fourierCoeff F γ‖ * ‖γ t - 1‖)
      ≤ ∑ γ, (ν + 2 * (1 / 2 : ℝ) ^ r) * ‖fourierCoeff F γ‖ := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have hb : (0 : ℝ) ≤ ‖fourierCoeff F γ‖ := norm_nonneg _
        by_cases hγ : γ ∈ Spec
        · have ha1 : ‖fourierCoeff μX γ‖ ^ r ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) (hμX γ)
          calc ‖fourierCoeff μX γ‖ ^ r * ‖fourierCoeff F γ‖ * ‖γ t - 1‖
              ≤ (1 * ‖fourierCoeff F γ‖) * ν :=
                mul_le_mul (mul_le_mul_of_nonneg_right ha1 hb) (hSpec γ hγ)
                  (norm_nonneg _) (mul_nonneg zero_le_one hb)
            _ = ν * ‖fourierCoeff F γ‖ := by ring
            _ ≤ (ν + 2 * (1 / 2 : ℝ) ^ r) * ‖fourierCoeff F γ‖ :=
                mul_le_mul_of_nonneg_right
                  (by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) r]) hb
        · have ha2 : ‖fourierCoeff μX γ‖ ^ r ≤ (1 / 2 : ℝ) ^ r :=
            pow_le_pow_left₀ (norm_nonneg _) (hoff γ hγ) r
          have hc2 : ‖γ t - 1‖ ≤ 2 := by
            calc ‖γ t - 1‖ ≤ ‖γ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by simp only [AddChar.norm_apply, norm_one]; norm_num
          calc ‖fourierCoeff μX γ‖ ^ r * ‖fourierCoeff F γ‖ * ‖γ t - 1‖
              ≤ ((1 / 2 : ℝ) ^ r * ‖fourierCoeff F γ‖) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right ha2 hb) hc2
                  (norm_nonneg _)
                  (mul_nonneg (pow_nonneg (by norm_num) _) hb)
            _ = 2 * (1 / 2 : ℝ) ^ r * ‖fourierCoeff F γ‖ := by ring
            _ ≤ (ν + 2 * (1 / 2 : ℝ) ^ r) * ‖fourierCoeff F γ‖ :=
                mul_le_mul_of_nonneg_right (by linarith [hν]) hb
    _ = (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) :=
        (Finset.mul_sum ..).symm

/-- Averaged smoothing estimate over a Bohr set: averaging translates
by `t ∈ B'` (a Bohr set for frequencies containing the large spectrum)
changes the smoothed convolution by at most the split bound. -/
theorem norm_avg_sub_translate_conv_iter_le {μX F : G → ℂ} {r : ℕ}
    {Γ' : Finset (AddChar G ℂ)} {ν : ℝ} {B' : Finset G} {Spec : Finset (AddChar G ℂ)}
    (hν : 0 ≤ ν) (hB'ne : B'.Nonempty) (hB' : B' ⊆ bohrSet Γ' ν)
    (hμX : ∀ γ, ‖fourierCoeff μX γ‖ ≤ 1)
    (hSpecΓ : ∀ γ ∈ Spec, γ ∈ Γ')
    (hoff : ∀ γ ∉ Spec, ‖fourierCoeff μX γ‖ ≤ 1 / 2) {x : G} :
    ‖((B'.card : ℂ))⁻¹ * (∑ t ∈ B', convExp (iterConv μX r) F (x + t)) -
      convExp (iterConv μX r) F x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
  classical
  set f : G → ℂ := convExp (iterConv μX r) F with hfdef
  have hcardne : ((B'.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB'ne).ne'
  have hcardR : (0 : ℝ) < (B'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB'ne
  have hfx : f x = ((B'.card : ℂ))⁻¹ * (∑ t ∈ B', f x) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcardne, one_mul]
  have heq : ((B'.card : ℂ))⁻¹ * (∑ t ∈ B', f (x + t)) - f x =
      ((B'.card : ℂ))⁻¹ * (∑ t ∈ B', (f (x + t) - f x)) := by
    conv_lhs => rw [hfx]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ t ∈ B', ‖f (x + t) - f x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
    intro t ht
    exact norm_sub_translate_conv_iter_le_split hν hμX
      (fun γ hγ => mem_bohrSet.mp (hB' ht) γ (hSpecΓ γ hγ)) hoff
  calc ‖((B'.card : ℂ))⁻¹ * (∑ t ∈ B', f (x + t)) - f x‖
      = ‖((B'.card : ℂ))⁻¹ * (∑ t ∈ B', (f (x + t) - f x))‖ := by rw [heq]
    _ ≤ ((B'.card : ℝ))⁻¹ * ((B'.card : ℝ) *
          ((ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖))) := by
        have hnorminv : ‖((B'.card : ℂ))⁻¹‖ = ((B'.card : ℝ))⁻¹ := by simp
        rw [norm_mul, hnorminv]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcardR.le)
        calc ‖∑ t ∈ B', (f (x + t) - f x)‖
            ≤ ∑ t ∈ B', ‖f (x + t) - f x‖ := norm_sum_le _ _
          _ ≤ ∑ _t ∈ B', ((ν + 2 * (1 / 2 : ℝ) ^ r) *
                (∑ γ, ‖fourierCoeff F γ‖)) :=
              Finset.sum_le_sum hterm
          _ = (B'.card : ℝ) * ((ν + 2 * (1 / 2 : ℝ) ^ r) *
                (∑ γ, ‖fourierCoeff F γ‖)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcardR.ne', one_mul]

end Erdos787Analytic
