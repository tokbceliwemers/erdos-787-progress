import Mathlib

/-!
# Sub-Gaussian moment bound for bounded finite random variables

This module proves the bounded-variable exponential moment bound that is the
core of the Bernstein/Hoeffding step of the relative sampler in the internally
audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, equations (4)-(5)).

The elementary real input `exp_le_one_add_add_sq` is the Taylor bound
`exp x ≤ 1 + x + x²` on `[-1,1]`, proved from Mathlib's `Real.exp_bound'`
for `x ≥ 0` and from `exp x ≤ 1` for `x ≤ 0`.  For a finite probability weight
`w`, a bounded centred variable `|Z| ≤ 1` with second moment `v` therefore
satisfies
`E_w exp(λZ) ≤ exp(λ² v) = exp((2v) λ² / 2)` for `|λ| ≤ 1`,
which is `SubGaussianMGFOn w Z (2v) 1`.

The general sub-Gaussian moment bound for arbitrary `λ` and the empirical
Bernstein inequality for unbounded errors are not proved here.
-/

namespace Erdos787Analytic

/-- `exp x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`, from the cubic Taylor bound. -/
theorem exp_le_one_add_add_sq_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound' h0 h1 (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (↑m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  have hx3 : x ^ 3 * ((3 : ℝ) + 1) / ((3 : ℕ).factorial * 3) ≤ x ^ 2 / 2 := by
    have hx31 : x ^ 3 ≤ x ^ 2 := by
      calc
        x ^ 3 = x ^ 2 * x := by ring
        _ ≤ x ^ 2 * 1 := by gcongr
        _ = x ^ 2 := by ring
    norm_num
    nlinarith
  linarith

/-- `exp x ≤ 1 + x + x²` for `x ≤ 0`. -/
theorem exp_le_one_add_add_sq_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hpos' : 0 < 1 - x := by linarith
  have hge : 1 + (-x) ≤ Real.exp (-x) := by
    simpa [add_comm] using Real.add_one_le_exp (-x)
  have h1 : Real.exp x ≤ (1 - x)⁻¹ := by
    have hz : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hz]
    have h := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 1 + (-x)) hge
    simpa [sub_eq_add_neg] using h
  have hx3 : x ^ 3 ≤ 0 := by
    have h : x ^ 3 = x * x ^ 2 := by ring
    rw [h]
    exact mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg x)
  have h2 : (1 - x)⁻¹ ≤ 1 + x + x ^ 2 := by
    rw [← one_div, div_le_iff₀ hpos']
    have hone : (1 + x + x ^ 2) * (1 - x) = 1 - x ^ 3 := by ring
    rw [hone]
    linarith
  linarith

/-- `exp x ≤ 1 + x + x²` on `[-1,1]`. -/
theorem exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · exact exp_le_one_add_add_sq_of_nonneg h (by linarith [(abs_le.mp hx).2])
  · exact exp_le_one_add_add_sq_of_nonpos h.le

/-- Bounded sub-Gaussian moment bound on the scale `|λ| ≤ L`: the finite
weighted exponential moment is at most `exp (σ² λ² / 2)`. -/
def SubGaussianMGFOn {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Z : Ω → ℝ) (σ2 L : ℝ) : Prop :=
  ∀ lam : ℝ, |lam| ≤ L → ∑ ω, w ω * Real.exp (lam * Z ω) ≤
    Real.exp (σ2 * lam ^ 2 / 2)

/-- Exponential moment bound for a bounded centred finite random variable. -/
theorem exp_moment_le_of_bounded
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0)
    (v : ℝ) (hv : v = ∑ ω, w ω * Z ω ^ 2)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v) := by
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (sq_nonneg _)
  have hterm : ∀ ω, w ω * Real.exp (lam * Z ω) ≤
      w ω * (1 + lam * Z ω + (lam * Z ω) ^ 2) := by
    intro ω
    apply mul_le_mul_of_nonneg_left _ (hw0 ω)
    apply exp_le_one_add_add_sq
    rw [abs_mul]
    calc
      |lam| * |Z ω| ≤ 1 * 1 :=
        mul_le_mul hlam (hZ ω) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  calc
    ∑ ω, w ω * Real.exp (lam * Z ω) ≤
        ∑ ω, w ω * (1 + lam * Z ω + (lam * Z ω) ^ 2) :=
      Finset.sum_le_sum fun ω _ => hterm ω
    _ = 1 + lam ^ 2 * v := by
      have hsplit : ∀ ω, w ω * (1 + lam * Z ω + (lam * Z ω) ^ 2) =
          w ω + lam * (w ω * Z ω) + lam ^ 2 * (w ω * Z ω ^ 2) := by
        intro ω
        ring
      simp only [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hw1, hmean, hv]
      ring
    _ ≤ Real.exp (lam ^ 2 * v) := by
      have := Real.add_one_le_exp (lam ^ 2 * v)
      linarith

/-- Exponential moment bound using only an upper estimate on the second
moment (the empirical-variance form: an exact variance identity is not
needed). -/
theorem exp_moment_le_of_bounded_le
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0)
    (v : ℝ) (hv : ∑ ω, w ω * Z ω ^ 2 ≤ v)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v) := by
  have h := exp_moment_le_of_bounded w hw0 hw1 Z hZ hmean
    (∑ ω, w ω * Z ω ^ 2) rfl hlam
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  calc
    ∑ ω, w ω * Real.exp (lam * Z ω) ≤
        Real.exp (lam ^ 2 * (∑ ω, w ω * Z ω ^ 2)) := h
    _ ≤ Real.exp (lam ^ 2 * v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hlam2)

/-- The bounded sub-Gaussian MGF bound with parameter `2v` from a variance
upper estimate on `|λ| ≤ 1`. -/
theorem subGaussianMGFOn_of_bounded_le
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0)
    (v : ℝ) (hv : ∑ ω, w ω * Z ω ^ 2 ≤ v) :
    SubGaussianMGFOn w Z (2 * v) 1 := by
  intro lam hlam
  have h := exp_moment_le_of_bounded_le w hw0 hw1 Z hZ hmean v hv hlam
  calc
    ∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v) := h
    _ = Real.exp ((2 * v) * lam ^ 2 / 2) := by
      rw [show (2 * v) * lam ^ 2 / 2 = lam ^ 2 * v by ring]

/-- The bounded sub-Gaussian MGF bound with parameter `2v` on `|λ| ≤ 1`. -/
theorem subGaussianMGFOn_of_bounded
    {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Z : Ω → ℝ) (hZ : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∑ ω, w ω * Z ω = 0)
    (v : ℝ) (hv : v = ∑ ω, w ω * Z ω ^ 2) :
    SubGaussianMGFOn w Z (2 * v) 1 := by
  intro lam hlam
  have h := exp_moment_le_of_bounded w hw0 hw1 Z hZ hmean v hv hlam
  calc
    ∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (lam ^ 2 * v) := h
    _ = Real.exp ((2 * v) * lam ^ 2 / 2) := by
      rw [show (2 * v) * lam ^ 2 / 2 = lam ^ 2 * v by ring]

end Erdos787Analytic
