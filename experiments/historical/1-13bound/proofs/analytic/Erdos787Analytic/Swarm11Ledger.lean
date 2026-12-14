import Erdos787Analytic.DensityGainLedger

/-!
# Density-gain ledger corollaries: step counts

Corollaries of `gain_ledger` in `DensityGainLedger`, packaging §5 of
`paper/luna_1_13_proof_2026-12-10.md`:

* (a) if `0 ≤ g_s ≤ 1` and `(1 + g_s) * α_s ≤ α_{s+1}` for `s < t`, with
  `0 < α_0` and `α_t ≤ 1`, then `∑ s ∈ range t, g_s ≤ 2 * log (1 / α_0)`;
* (b) if moreover every gain satisfies `gmin ≤ g_s` with `0 < gmin`, then
  the number of steps satisfies
  `(t : ℝ) ≤ 2 * log (1 / α_0) / gmin`; in particular, for a real
  `k ≥ 1`, the minimum gain `(k^2)⁻¹` gives
  `(t : ℝ) ≤ 2 * k^2 * log (1 / α_0)`;
* (c) for grid steps, the minimum gain `k⁻¹` (real `k ≥ 1`) gives
  `(tG : ℝ) ≤ 2 * k * log (1 / α_0)`, where `tG` is the number of grid
  steps.

In (b) and its specialisations the hypothesis `0 ≤ g_s` is not needed
separately: it follows from `0 < gmin ≤ g_s`.
-/

namespace Erdos787Analytic

/-- (a) Packaged gain ledger: under `0 ≤ g_s ≤ 1` for `s < t`,
`(1 + g_s) * α_s ≤ α_{s+1}` for `s < t`, `0 < α_0`, and `α_t ≤ 1`,
the total gain satisfies `∑ s ∈ Finset.range t, g_s ≤ 2 * log (1 / α_0)`.
This is `gain_ledger` with `1 / α_0` in place of `(α_0)⁻¹`. -/
theorem gain_sum_le_two_mul_log_one_div {α g : ℕ → ℝ} {t : ℕ}
    (hα0 : 0 < α 0)
    (hg0 : ∀ s < t, 0 ≤ g s) (hg1 : ∀ s < t, g s ≤ 1)
    (hstep : ∀ s < t, (1 + g s) * α s ≤ α (s + 1))
    (hcap : α t ≤ 1) :
    ∑ s ∈ Finset.range t, g s ≤ 2 * Real.log (1 / α 0) := by
  have h := gain_ledger hα0 hg0 hg1 hstep hcap
  simpa only [one_div] using h

/-- (b) Step count from a minimum gain: if every gain `g_s`, `s < t`,
satisfies `gmin ≤ g_s` for some `0 < gmin`, and the hypotheses of
`gain_sum_le_two_mul_log_one_div` hold (with `0 ≤ g_s` derived from
`0 < gmin ≤ g_s`), then `(t : ℝ) ≤ 2 * log (1 / α_0) / gmin`. -/
theorem gain_step_count_le_two_mul_log_div {α g : ℕ → ℝ} {t : ℕ} {gmin : ℝ}
    (hα0 : 0 < α 0)
    (hg1 : ∀ s < t, g s ≤ 1)
    (hstep : ∀ s < t, (1 + g s) * α s ≤ α (s + 1))
    (hcap : α t ≤ 1)
    (hgmin_pos : 0 < gmin)
    (hgmin : ∀ s < t, gmin ≤ g s) :
    (t : ℝ) ≤ 2 * Real.log (1 / α 0) / gmin := by
  have hg0 : ∀ s < t, 0 ≤ g s :=
    fun s hs => hgmin_pos.le.trans (hgmin s hs)
  have hsum := gain_sum_le_two_mul_log_one_div hα0 hg0 hg1 hstep hcap
  have hcount : (t : ℝ) * gmin ≤ ∑ s ∈ Finset.range t, g s := by
    calc
      (t : ℝ) * gmin = ∑ s ∈ Finset.range t, gmin := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range t, g s :=
        Finset.sum_le_sum fun s hs => hgmin s (Finset.mem_range.mp hs)
  rw [le_div_iff₀ hgmin_pos]
  exact le_trans hcount hsum

/-- (b, `gmin = k⁻²`) Step count at minimum gain `(k^2)⁻¹`: for a real
`k ≥ 1`, if every gain satisfies `(k^2)⁻¹ ≤ g_s` for `s < t`, then
`(t : ℝ) ≤ 2 * k^2 * log (1 / α_0)`. -/
theorem gain_step_count_le_two_mul_k_sq_mul_log {α g : ℕ → ℝ} {t : ℕ} {k : ℝ}
    (hk : 1 ≤ k)
    (hα0 : 0 < α 0)
    (hg1 : ∀ s < t, g s ≤ 1)
    (hstep : ∀ s < t, (1 + g s) * α s ≤ α (s + 1))
    (hcap : α t ≤ 1)
    (hgmin : ∀ s < t, (k ^ 2)⁻¹ ≤ g s) :
    (t : ℝ) ≤ 2 * k ^ 2 * Real.log (1 / α 0) := by
  have hkpos : 0 < k := by linarith
  have hgmin_pos : 0 < (k ^ 2)⁻¹ := inv_pos.mpr (pow_pos hkpos 2)
  have h := gain_step_count_le_two_mul_log_div hα0 hg1 hstep hcap hgmin_pos hgmin
  have heq : 2 * Real.log (1 / α 0) / (k ^ 2)⁻¹ =
      2 * k ^ 2 * Real.log (1 / α 0) := by
    calc
      2 * Real.log (1 / α 0) / (k ^ 2)⁻¹ =
          2 * Real.log (1 / α 0) * k ^ 2 := by
        rw [div_eq_mul_inv, inv_inv]
      _ = 2 * k ^ 2 * Real.log (1 / α 0) := by ring
  rwa [heq] at h

/-- (c) Grid step count at minimum gain `k⁻¹`: for a real `k ≥ 1`, if
every grid gain satisfies `k⁻¹ ≤ g_s` for `s < tG`, then the number
`tG` of grid steps satisfies
`(tG : ℝ) ≤ 2 * k * log (1 / α_0)`. -/
theorem grid_gain_step_count_le_two_mul_k_mul_log {α g : ℕ → ℝ} {tG : ℕ} {k : ℝ}
    (hk : 1 ≤ k)
    (hα0 : 0 < α 0)
    (hg1 : ∀ s < tG, g s ≤ 1)
    (hstep : ∀ s < tG, (1 + g s) * α s ≤ α (s + 1))
    (hcap : α tG ≤ 1)
    (hgmin : ∀ s < tG, k⁻¹ ≤ g s) :
    (tG : ℝ) ≤ 2 * k * Real.log (1 / α 0) := by
  have hkpos : 0 < k := by linarith
  have hgmin_pos : 0 < k⁻¹ := inv_pos.mpr hkpos
  have h := gain_step_count_le_two_mul_log_div hα0 hg1 hstep hcap hgmin_pos hgmin
  have heq : 2 * Real.log (1 / α 0) / k⁻¹ =
      2 * k * Real.log (1 / α 0) := by
    calc
      2 * Real.log (1 / α 0) / k⁻¹ = 2 * Real.log (1 / α 0) * k := by
        rw [div_eq_mul_inv, inv_inv]
      _ = 2 * k * Real.log (1 / α 0) := by ring
  rwa [heq] at h

end Erdos787Analytic
