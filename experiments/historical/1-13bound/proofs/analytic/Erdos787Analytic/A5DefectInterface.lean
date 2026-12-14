import Erdos787Analytic.RelativeSamplerCore

/-!
# Beker A.5 interface and the sampler defect conclusion

This module names Beker A.5's Fourier-bootstrap output as an explicit
hypothesis and derives the sampler defect conclusion (10) of the internally
audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, §1).

`BekerA5Output ε failureMean` is the named interface: after the `r`-fold
smoothing the failure mean is at most `ε/8`.  `SamplerDefectConclusion ε
goodMass` is the audit's conclusion that the smoothing measure gives the good
set mass at least `1 - ε/8`.

The conversion is proved exactly: for a probability weight `w` and a set `S`,
the failure mean `∑ w (1 - 1_S)` equals `1` minus the mass of `S`
(`failure_mean_eq_one_sub_mass`), so the A.5 output implies the defect
conclusion (`sampler_defect_of_a5`).  The A.5 bound on the failure mean
itself can be supplied by the already verified iteration budget
(`a5_output_of_iteration`).

The Fourier-analytic hypotheses of A.5 are not proved here.  The proved
content is the arithmetic interface from those hypotheses: the unsmoothed
pairing lower bound, the split-spectrum variation bound, the product budget,
the smoothed pairing conclusion, and the defect conversion.
-/

namespace Erdos787Analytic

/-- Named A.5 interface: the smoothed failure mean is at most `ε/8`. -/
def BekerA5Output (ε failureMean : ℝ) : Prop := failureMean ≤ ε / 8

/-- The sampler defect conclusion (10): the good set has mass at least
`1 - ε/8`. -/
def SamplerDefectConclusion (ε goodMass : ℝ) : Prop := 1 - ε / 8 ≤ goodMass

/-- The A.5 failure mean is `1` minus the good mass, for a probability weight
and the failure indicator of a finite set. -/
theorem failure_mean_eq_one_sub_mass
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (S : Finset Ω) :
    ∑ ω, w ω * (1 - (if ω ∈ S then (1 : ℝ) else 0)) =
      1 - ∑ ω ∈ S, w ω := by
  have hterm : ∀ ω, w ω * (1 - (if ω ∈ S then (1 : ℝ) else 0)) =
      w ω - (if ω ∈ S then w ω else 0) := by
    intro ω
    split <;> ring
  simp only [hterm]
  rw [Finset.sum_sub_distrib, hw1]
  congr 1
  rw [← Finset.sum_filter]
  simp

/-- Fourier smoothing loss: if every character deviation is at most `ν` and
the total spectral mass is at most `K`, then the smoothed error is at most
`ν K`. This is the elementary estimate behind the A.5 bootstrap's
`ε μ(B)⁻¹/32` loss. -/
theorem smoothing_loss_le
    {ι : Type*} [Fintype ι]
    (Fhat : ι → ℝ) (phi : ι → ℝ) {ν K : ℝ}
    (hν : 0 ≤ ν) (hphi : ∀ i, |phi i| ≤ ν)
    (hF : ∑ i, |Fhat i| ≤ K) :
    |∑ i, Fhat i * phi i| ≤ ν * K := by
  calc
    |∑ i, Fhat i * phi i| ≤ ∑ i, |Fhat i * phi i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |Fhat i| * ν := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hphi i) (abs_nonneg _)
    _ = (∑ i, |Fhat i|) * ν := by rw [Finset.sum_mul]
    _ ≤ K * ν := mul_le_mul_of_nonneg_right hF hν
    _ = ν * K := by ring

/-- From the named A.5 output, the sampler defect conclusion (10). -/
theorem sampler_defect_of_a5
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (S : Finset Ω) {ε : ℝ}
    (ha5 : BekerA5Output ε
      (∑ ω, w ω * (1 - (if ω ∈ S then (1 : ℝ) else 0)))) :
    SamplerDefectConclusion ε (∑ ω ∈ S, w ω) := by
  unfold BekerA5Output at ha5
  unfold SamplerDefectConclusion
  rw [failure_mean_eq_one_sub_mass w hw1 S] at ha5
  linarith

/-- The iteration budget of `RelativeSamplerCore` supplies the A.5 interface
at the final failure mean. -/
theorem a5_output_of_iteration
    {q ε : ℝ} {f e : ℕ → ℝ} {r : ℕ}
    (hq0 : 0 ≤ q) (hf0_nonneg : 0 ≤ f 0)
    (hstep : ∀ s < r, f (s + 1) ≤ q * f s + e s)
    (hqr : q ^ r ≤ 3 / 2)
    (herr : ∑ s ∈ Finset.range r, q ^ (r - 1 - s) * e s ≤ ε / 32)
    (hf0 : f 0 ≤ ε / 16) :
    BekerA5Output ε (f r) :=
  sampler_iterate_budget hq0 hf0_nonneg hstep hqr herr hf0

/-- Unsmoothed A.5 pairing lower bound.  The defect pairing is at least
`1 - ε/8`, the pointwise factor is at least `1 + 3ε/4`, and the resulting
product is at least `1 + 17ε/32` for `0 ≤ ε ≤ 1`. -/
theorem a5_unsmoothed_pairing_lower
    {ε d c pairing : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd : 1 - ε / 8 ≤ d) (hc : 1 + 3 * ε / 4 ≤ c)
    (hpair : d * c ≤ pairing) :
    1 + 17 * ε / 32 ≤ pairing := by
  have hprod : (1 - ε / 8) * (1 + 3 * ε / 4) ≤ d * c :=
    mul_le_mul hd hc (by linarith) (by linarith)
  have hε : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (sub_nonneg.mpr hε1)
  have halg : 1 + 17 * ε / 32 ≤ (1 - ε / 8) * (1 + 3 * ε / 4) := by nlinarith
  exact le_trans halg (le_trans hprod hpair)

/-- Split-spectrum variation bound: on the large spectrum the deviation is at
most `ν`, off it at most `δ`, and the total spectral mass is at most `K`. -/
theorem a5_variation_bound_split
    {ι : Type*} [Fintype ι]
    (Fhat phi : ι → ℝ) (Large : Finset ι) {ν δ K : ℝ}
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ)
    (hlarge : ∀ i ∈ Large, |phi i| ≤ ν)
    (hsmall : ∀ i ∉ Large, |phi i| ≤ δ)
    (hF : ∑ i, |Fhat i| ≤ K) :
    |∑ i, Fhat i * phi i| ≤ (ν + δ) * K := by
  have hphi : ∀ i, |phi i| ≤ ν + δ := by
    intro i
    by_cases hi : i ∈ Large
    · have h := hlarge i hi
      linarith
    · have h := hsmall i hi
      linarith
  exact smoothing_loss_le Fhat phi (add_nonneg hν hδ) hphi hF

/-- Product form of the A.5 smoothing-loss budget: if `ν + δ ≤ ε a / 32` and
`K ≤ 1 / a`, then `(ν + δ) K ≤ ε / 32`. -/
theorem a5_variation_product_bound
    {ε ν δ a K : ℝ}
    (hε : 0 ≤ ε) (ha : 0 < a) (hK0 : 0 ≤ K)
    (hsum : ν + δ ≤ ε * a / 32) (hK : K ≤ 1 / a) :
    (ν + δ) * K ≤ ε / 32 := by
  calc
    (ν + δ) * K ≤ (ε * a / 32) * (1 / a) :=
      mul_le_mul hsum hK hK0 (by
        have h := mul_nonneg hε ha.le
        linarith)
    _ = ε / 32 := by
      field_simp

/-- Smoothing a pairing with loss at most `ε / 32` turns the unsmoothed lower
bound `1 + 17ε / 32` into the A.5 output `1 + ε / 2`. -/
theorem a5_smoothed_pairing_lower
    {ε pairing smoothed loss : ℝ}
    (hpair : 1 + 17 * ε / 32 ≤ pairing)
    (hloss : |smoothed - pairing| ≤ loss) (hlossle : loss ≤ ε / 32) :
    1 + ε / 2 ≤ smoothed := by
  have h := (abs_le.mp hloss).1
  linarith

/-- Fuller A.5 interface: the defect, pointwise, pairing and variation
hypotheses above imply the smoothed defect lower bound `1 + ε / 2`. -/
theorem a5_smoothed_lower_of_fourier
    {ε d c pairing smoothed ν δ a K : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 < a) (hK0 : 0 ≤ K)
    (hd : 1 - ε / 8 ≤ d) (hc : 1 + 3 * ε / 4 ≤ c)
    (hpair : d * c ≤ pairing)
    (hvar : |smoothed - pairing| ≤ (ν + δ) * K)
    (hsum : ν + δ ≤ ε * a / 32) (hK : K ≤ 1 / a) :
    1 + ε / 2 ≤ smoothed :=
  a5_smoothed_pairing_lower
    (a5_unsmoothed_pairing_lower hε0 hε1 hd hc hpair)
    hvar (a5_variation_product_bound hε0 ha hK0 hsum hK)

/-- Composition of the verified iteration budget with the defect conversion:
the `r`-fold sampler error bound yields the defect conclusion (10). -/
theorem sampler_defect_of_iteration
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw1 : ∑ ω, w ω = 1) (S : Finset Ω)
    {q ε : ℝ} {f e : ℕ → ℝ} {r : ℕ}
    (hq0 : 0 ≤ q) (hf0_nonneg : 0 ≤ f 0)
    (hstep : ∀ s < r, f (s + 1) ≤ q * f s + e s)
    (hqr : q ^ r ≤ 3 / 2)
    (herr : ∑ s ∈ Finset.range r, q ^ (r - 1 - s) * e s ≤ ε / 32)
    (hf0 : f 0 ≤ ε / 16)
    (hwf : f r = ∑ ω, w ω * (1 - (if ω ∈ S then (1 : ℝ) else 0))) :
    SamplerDefectConclusion ε (∑ ω ∈ S, w ω) := by
  have ha5 := a5_output_of_iteration hq0 hf0_nonneg hstep hqr herr hf0
  rw [hwf] at ha5
  exact sampler_defect_of_a5 w hw1 S ha5

end Erdos787Analytic
