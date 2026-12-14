import Erdos787Analytic.ChernoffStep

/-!
# Hoeffding's lemma for a Bernoulli variable

This module proves the sub-Gaussian moment bound for a Bernoulli random
variable, i.e. Hoeffding's lemma in the two-point case, by instantiating
Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` on the Bernoulli
measure `bernoulliMeasure true false p`.

The result `subGaussianMGF_bool` has exactly the shape of the
`SubGaussianMGF` hypothesis used in `Erdos787Analytic.ChernoffStep`, so for
the Bernoulli weights that hypothesis is no longer an input.
-/

namespace Erdos787Analytic

open ProbabilityTheory MeasureTheory

/-- Hoeffding's lemma for a Bernoulli variable: the centred indicator on
`Bool` with weight `p` at `true` is sub-Gaussian with parameter `1/4`. -/
theorem subGaussianMGF_bool (p : unitInterval) :
    SubGaussianMGF (fun b : Bool => if b then (p : ℝ) else 1 - (p : ℝ))
      (fun b : Bool => (if b then (1 : ℝ) else 0) - (p : ℝ)) (1 / 4) := by
  intro lam
  let X : Bool → ℝ := fun b => if b then 1 else 0
  let μ : Measure Bool := bernoulliMeasure true false p
  have hInt : ∫ b, X b ∂μ = (p : ℝ) := by
    rw [integral_bernoulliMeasure]
    simp [X]
  have hmain : HasSubgaussianMGF (fun b => X b - ∫ b, X b ∂μ)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    apply hasSubgaussianMGF_of_mem_Icc
    · exact (measurable_of_finite X).aemeasurable
    · filter_upwards with b
      cases b <;> simp [X]
  have hmgf := hmain.mgf_le lam
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by norm_num
  have hbridge : (∑ b : Bool,
      (if b then (p : ℝ) else 1 - (p : ℝ)) *
        Real.exp (lam * ((if b then (1 : ℝ) else 0) - (p : ℝ)))) =
      mgf (fun b => X b - ∫ b, X b ∂μ) μ lam := by
    unfold mgf
    rw [integral_bernoulliMeasure]
    rw [Fintype.sum_bool]
    simp [X, hInt]
  rw [hbridge]
  calc
    mgf (fun b => X b - ∫ b, X b ∂μ) μ lam
        ≤ Real.exp (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) * lam ^ 2 / 2) := hmgf
    _ = Real.exp ((1 / 4 : ℝ) * lam ^ 2 / 2) := by rw [hc]

/-- The Bernoulli tail bound obtained by composing Hoeffding's lemma with the
Chernoff step: `Pr[X - p ≥ t] ≤ exp(-2 t²)`. -/
theorem bernoulli_tail (p : unitInterval) {t : ℝ} (ht : 0 < t) :
    ∑ b ∈ Finset.univ.filter
        (fun b : Bool => t ≤ (if b then (1 : ℝ) else 0) - (p : ℝ)),
        (if b then (p : ℝ) else 1 - (p : ℝ)) ≤
      Real.exp (-2 * t ^ 2) := by
  have h := tail_of_subgaussian
    (fun b : Bool => if b then (p : ℝ) else 1 - (p : ℝ))
    (fun b => by
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        linarith [p.2.2]
      · simp only [ite_true]
        exact p.2.1)
    (fun b : Bool => (if b then (1 : ℝ) else 0) - (p : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 4) ht (subGaussianMGF_bool p)
  convert h using 1
  ring_nf

end Erdos787Analytic
