import Mathlib

/-!
# Chernoff step for the sampler tail

This module proves the exponential-Markov (Chernoff) step used to derive the
empirical tail bound of the relative sampler in §1 of the internally audited
`1/13` synthesis (`paper/luna_1_13_integrated_audit_2026-12-05.md`,
equations (4)-(5)).

`SubGaussianMGF w Z σ²` is the sub-Gaussian exponential moment hypothesis
`E_w exp(λ Z) ≤ exp(σ² λ² / 2)` for every `λ`.  The proved theorem
`tail_of_subgaussian` is the standard Chernoff consequence
`Pr_w[Z ≥ t] ≤ exp(-t²/(2σ²))` at `λ = t/σ²`.

The sub-Gaussian moment bound itself (Hoeffding's lemma for the Bernoulli
average) is *not* proved here; it enters as the named hypothesis `hmgf`.
-/

namespace Erdos787Analytic

/-- Sub-Gaussian exponential moment bound for a finite probability weight. -/
def SubGaussianMGF {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Z : Ω → ℝ) (σ2 : ℝ) : Prop :=
  ∀ lam : ℝ, ∑ ω, w ω * Real.exp (lam * Z ω) ≤ Real.exp (σ2 * lam ^ 2 / 2)

/-- Chernoff step: a sub-Gaussian moment bound implies the exponential tail
bound `Pr[Z ≥ t] ≤ exp(-t²/(2σ²))`. -/
theorem tail_of_subgaussian
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (Z : Ω → ℝ) {σ2 t : ℝ} (hσ : 0 < σ2) (ht : 0 < t)
    (hmgf : SubGaussianMGF w Z σ2) :
    ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω ≤
      Real.exp (-(t ^ 2) / (2 * σ2)) := by
  have hlam : 0 < t / σ2 := div_pos ht hσ
  have hmarkov : Real.exp ((t / σ2) * t) *
      (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω) ≤
      Real.exp (σ2 * (t / σ2) ^ 2 / 2) := by
    have h1 : Real.exp ((t / σ2) * t) *
        (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω) =
        ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω),
          w ω * Real.exp ((t / σ2) * t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h1]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω),
            w ω * Real.exp ((t / σ2) * t) ≤
          ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω),
            w ω * Real.exp ((t / σ2) * Z ω) := by
        apply Finset.sum_le_sum
        intro ω hω
        have htZ : t ≤ Z ω := (Finset.mem_filter.mp hω).2
        have hexp : Real.exp ((t / σ2) * t) ≤ Real.exp ((t / σ2) * Z ω) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htZ hlam.le)
        exact mul_le_mul_of_nonneg_left hexp (hw0 ω)
      _ ≤ ∑ ω, w ω * Real.exp ((t / σ2) * Z ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (hw0 ω) (Real.exp_pos _).le)
      _ ≤ Real.exp (σ2 * (t / σ2) ^ 2 / 2) := hmgf (t / σ2)
  have hexp_pos : 0 < Real.exp ((t / σ2) * t) := Real.exp_pos _
  have hmain : (∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω) ≤
      Real.exp (σ2 * (t / σ2) ^ 2 / 2) / Real.exp ((t / σ2) * t) := by
    rw [le_div_iff₀ hexp_pos]
    simpa [mul_comm] using hmarkov
  have hexpdiv : Real.exp (σ2 * (t / σ2) ^ 2 / 2) /
      Real.exp ((t / σ2) * t) = Real.exp (-(t ^ 2) / (2 * σ2)) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp
    ring
  rwa [hexpdiv] at hmain

end Erdos787Analytic
