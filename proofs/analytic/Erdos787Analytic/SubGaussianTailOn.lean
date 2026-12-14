import Erdos787Analytic.ChernoffStep
import Erdos787Analytic.BoundedMGF

/-!
# Chernoff step at a bounded scale

`tail_of_subgaussianOn` is the bounded-scale version of
`Erdos787Analytic.tail_of_subgaussian`: the sub-Gaussian moment bound is
only needed at the single scale `λ = t / σ²`, which is available when
`|t / σ²| ≤ L`.  This is the form used together with `BoundedMGF`, where the
moment bound holds on `|λ| ≤ 1`.

The full general empirical Bernstein inequality for the sampler is not
proved here.
-/

namespace Erdos787Analytic

/-- Chernoff step from a moment bound on `|λ| ≤ L`: if `t / σ² ≤ L`, then
`Pr[Z ≥ t] ≤ exp(-t²/(2σ²))`. -/
theorem tail_of_subgaussianOn
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (Z : Ω → ℝ) {σ2 t L : ℝ} (hσ : 0 < σ2) (ht : 0 < t)
    (hL : |t / σ2| ≤ L)
    (hmgf : SubGaussianMGFOn w Z σ2 L) :
    ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ Z ω), w ω ≤
      Real.exp (-(t ^ 2) / (2 * σ2)) := by
  have hscale : 0 < t / σ2 := div_pos ht hσ
  have hmgf' := hmgf (t / σ2) hL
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
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htZ hscale.le)
        exact mul_le_mul_of_nonneg_left hexp (hw0 ω)
      _ ≤ ∑ ω, w ω * Real.exp ((t / σ2) * Z ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (hw0 ω) (Real.exp_pos _).le)
      _ ≤ Real.exp (σ2 * (t / σ2) ^ 2 / 2) := hmgf'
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
