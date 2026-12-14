import Erdos787Analytic.ChernoffStep
import Erdos787Analytic.BoundedMGF

/-!
# Sub-Gaussian parameters add on product spaces

This module proves the product step of the general exponential moment bound
for independent summands, used in the Bernstein/Hoeffding analysis of the
relative sampler in the internally audited `1/13` synthesis.

* `subGaussianMGF_prod`: for product weights `w₁ a * w₂ b` and the sum
  `Z₁ a + Z₂ b`, sub-Gaussian parameters add: `σ₁ + σ₂`.
* `subGaussianMGFOn_prod_of_bounded`: for centred bounded summands with
  second moments `v₁, v₂`, the two-fold product satisfies the sub-Gaussian
  MGF bound with parameter `2 (v₁ + v₂)` on `|λ| ≤ 1`.

The `m`-fold product and the full empirical Bernstein inequality for the
sampler are not proved here.
-/

namespace Erdos787Analytic

/-- Sub-Gaussian parameters add on a product probability space. -/
theorem subGaussianMGF_prod
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (w₁ : Ω₁ → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a)
    (w₂ : Ω₂ → ℝ) (hw₂ : ∀ b, 0 ≤ w₂ b)
    (Z₁ : Ω₁ → ℝ) (Z₂ : Ω₂ → ℝ) {σ₁ σ₂ : ℝ}
    (h₁ : SubGaussianMGF w₁ Z₁ σ₁) (h₂ : SubGaussianMGF w₂ Z₂ σ₂) :
    SubGaussianMGF (fun p : Ω₁ × Ω₂ => w₁ p.1 * w₂ p.2)
      (fun p => Z₁ p.1 + Z₂ p.2) (σ₁ + σ₂) := by
  intro lam
  rw [Fintype.sum_prod_type]
  have hfac : ∀ a b,
      w₁ a * w₂ b * Real.exp (lam * (Z₁ a + Z₂ b)) =
        (w₁ a * Real.exp (lam * Z₁ a)) *
          (w₂ b * Real.exp (lam * Z₂ b)) := by
    intro a b
    rw [mul_add, Real.exp_add]
    ring
  simp only [hfac]
  have hfactor :
      (∑ a, ∑ b, (w₁ a * Real.exp (lam * Z₁ a)) *
          (w₂ b * Real.exp (lam * Z₂ b))) =
        (∑ a, w₁ a * Real.exp (lam * Z₁ a)) *
          (∑ b, w₂ b * Real.exp (lam * Z₂ b)) :=
    (Finset.sum_mul_sum ..).symm
  rw [hfactor]
  have h₁' := h₁ lam
  have h₂' := h₂ lam
  have hsum₁ : 0 ≤ ∑ a, w₁ a * Real.exp (lam * Z₁ a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw₁ a) (Real.exp_pos _).le
  have hexp₂ : 0 ≤ Real.exp (σ₂ * lam ^ 2 / 2) := (Real.exp_pos _).le
  calc
    (∑ a, w₁ a * Real.exp (lam * Z₁ a)) *
        (∑ b, w₂ b * Real.exp (lam * Z₂ b)) ≤
        Real.exp (σ₁ * lam ^ 2 / 2) * Real.exp (σ₂ * lam ^ 2 / 2) :=
      mul_le_mul h₁' h₂' (Finset.sum_nonneg fun b _ =>
        mul_nonneg (hw₂ b) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((σ₁ + σ₂) * lam ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Two-fold bounded moment bound: for centred bounded summands with second
moments `v₁, v₂`, the sum on the product space is sub-Gaussian with parameter
`2 (v₁ + v₂)` on `|λ| ≤ 1`. -/
theorem subGaussianMGFOn_prod_of_bounded
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (w₁ : Ω₁ → ℝ) (hw₁0 : ∀ a, 0 ≤ w₁ a) (hw₁1 : ∑ a, w₁ a = 1)
    (w₂ : Ω₂ → ℝ) (hw₂0 : ∀ b, 0 ≤ w₂ b) (hw₂1 : ∑ b, w₂ b = 1)
    (Z₁ : Ω₁ → ℝ) (hZ₁ : ∀ a, |Z₁ a| ≤ 1)
    (hm₁ : ∑ a, w₁ a * Z₁ a = 0)
    (v₁ : ℝ) (hv₁ : v₁ = ∑ a, w₁ a * Z₁ a ^ 2)
    (Z₂ : Ω₂ → ℝ) (hZ₂ : ∀ b, |Z₂ b| ≤ 1)
    (hm₂ : ∑ b, w₂ b * Z₂ b = 0)
    (v₂ : ℝ) (hv₂ : v₂ = ∑ b, w₂ b * Z₂ b ^ 2) :
    SubGaussianMGFOn (fun p : Ω₁ × Ω₂ => w₁ p.1 * w₂ p.2)
      (fun p => Z₁ p.1 + Z₂ p.2) (2 * (v₁ + v₂)) 1 := by
  intro lam hlam
  have h₁ := subGaussianMGFOn_of_bounded w₁ hw₁0 hw₁1 Z₁ hZ₁ hm₁ v₁ hv₁ lam hlam
  have h₂ := subGaussianMGFOn_of_bounded w₂ hw₂0 hw₂1 Z₂ hZ₂ hm₂ v₂ hv₂ lam hlam
  rw [Fintype.sum_prod_type]
  have hfac : ∀ a b,
      w₁ a * w₂ b * Real.exp (lam * (Z₁ a + Z₂ b)) =
        (w₁ a * Real.exp (lam * Z₁ a)) *
          (w₂ b * Real.exp (lam * Z₂ b)) := by
    intro a b
    rw [mul_add, Real.exp_add]
    ring
  simp only [hfac]
  have hfactor :
      (∑ a, ∑ b, (w₁ a * Real.exp (lam * Z₁ a)) *
          (w₂ b * Real.exp (lam * Z₂ b))) =
        (∑ a, w₁ a * Real.exp (lam * Z₁ a)) *
          (∑ b, w₂ b * Real.exp (lam * Z₂ b)) :=
    (Finset.sum_mul_sum ..).symm
  rw [hfactor]
  have hexp₂ : 0 ≤ Real.exp ((2 * v₂) * lam ^ 2 / 2) := (Real.exp_pos _).le
  calc
    (∑ a, w₁ a * Real.exp (lam * Z₁ a)) *
        (∑ b, w₂ b * Real.exp (lam * Z₂ b)) ≤
        Real.exp ((2 * v₁) * lam ^ 2 / 2) * Real.exp ((2 * v₂) * lam ^ 2 / 2) :=
      mul_le_mul h₁ h₂ (Finset.sum_nonneg fun b _ =>
        mul_nonneg (hw₂0 b) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((2 * (v₁ + v₂)) * lam ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

end Erdos787Analytic
