import Mathlib

/-!
# Density-increment gain ledger

This module formalizes the real-valued gain accounting used in the density
iteration of the internally audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, §2): each certified gain
`g_s` is capped at `1`, the density satisfies `α_{s+1} ≥ (1 + g_s) α_s`,
and the density is capped at `1`.  Hence the total certified gain is at most
`2 log (1/α_0)`, which is `O(L_0)` with `L_0 = log(2/α_0)`.

The two elementary inputs are `log_one_add_ge_half`: `log (1+g) ≥ g/2` for
`g ∈ [0,1]`, and `one_add_le_exp`: `1 + g ≤ exp g`.  The former is proved
from `log x ≤ x - 1` at `x = 1/(1+g)`, which keeps the argument free of any
numerical-analytic input.

The analytic density-increment theorem itself is not proved here.
-/

namespace Erdos787Analytic

/-- `1 + g ≤ exp g` for all real `g`. -/
theorem one_add_le_exp (g : ℝ) : 1 + g ≤ Real.exp g := by
  simpa [add_comm] using Real.add_one_le_exp g

/-- `log(1+g) ≥ g/2` for `0 ≤ g ≤ 1`.

Write `log(1+g) = -log((1+g)⁻¹)`; then `log((1+g)⁻¹) ≤ (1+g)⁻¹ - 1`, so
`log(1+g) ≥ 1 - (1+g)⁻¹ = g/(1+g) ≥ g/2`. -/
theorem log_one_add_ge_half {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g / 2 ≤ Real.log (1 + g) := by
  have hpos : 0 < 1 + g := by linarith
  have hinv : (0 : ℝ) < (1 + g)⁻¹ := inv_pos.mpr hpos
  have hlog : Real.log (1 + g) = -Real.log ((1 + g)⁻¹) := by
    rw [Real.log_inv]
    ring
  have hsub : Real.log ((1 + g)⁻¹) ≤ (1 + g)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hinv
  have hle : (1 : ℝ) / 2 ≤ 1 / (1 + g) := by
    have hden : 1 + g ≤ 2 := by linarith
    exact one_div_le_one_div_of_le hpos hden
  have hgeom : g / 2 ≤ g / (1 + g) := by
    calc
      g / 2 = g * (1 / 2) := by ring
      _ ≤ g * (1 / (1 + g)) := mul_le_mul_of_nonneg_left hle hg0
      _ = g / (1 + g) := by ring
  have hfrac : g / (1 + g) = 1 - (1 + g)⁻¹ := by
    field_simp
    ring
  linarith

/-- The gain ledger: if the density `α` is positive, each gain `g_s` lies in
`[0,1]`, the density multiplies by at least `1+g_s` at every step, and the
final density is at most `1`, then the total gain is at most
`2 log (1/α_0)`. -/
theorem gain_ledger {α g : ℕ → ℝ} {t : ℕ}
    (hα0 : 0 < α 0)
    (hg0 : ∀ s < t, 0 ≤ g s) (hg1 : ∀ s < t, g s ≤ 1)
    (hstep : ∀ s < t, (1 + g s) * α s ≤ α (s + 1))
    (hcap : α t ≤ 1) :
    ∑ s ∈ Finset.range t, g s ≤ 2 * Real.log ((α 0)⁻¹) := by
  have hprod : ∀ t' ≤ t, (∏ s ∈ Finset.range t', (1 + g s)) * α 0 ≤ α t' := by
    intro t' ht'
    induction t' with
    | zero => simp
    | succ r ih =>
        have hr : r < t := by omega
        have hrec := ih (by omega)
        have hfac : 0 ≤ 1 + g r := by
          have := hg0 r hr
          linarith
        calc
          (∏ s ∈ Finset.range (r + 1), (1 + g s)) * α 0 =
              ((∏ s ∈ Finset.range r, (1 + g s)) * α 0) * (1 + g r) := by
            rw [Finset.prod_range_succ]
            ring
          _ ≤ α r * (1 + g r) := mul_le_mul_of_nonneg_right hrec hfac
          _ = (1 + g r) * α r := by ring
          _ ≤ α (r + 1) := hstep r hr
  have hprod_le : (∏ s ∈ Finset.range t, (1 + g s)) ≤ (α 0)⁻¹ := by
    have h1 : (∏ s ∈ Finset.range t, (1 + g s)) * α 0 ≤ 1 :=
      le_trans (hprod t le_rfl) hcap
    have h2 : (∏ s ∈ Finset.range t, (1 + g s)) ≤ 1 / α 0 :=
      (le_div_iff₀ hα0).mpr h1
    simpa [one_div] using h2
  have hsum : ∑ s ∈ Finset.range t, g s / 2 ≤
      ∑ s ∈ Finset.range t, Real.log (1 + g s) :=
    Finset.sum_le_sum fun s hs =>
      log_one_add_ge_half (hg0 s (Finset.mem_range.mp hs))
        (hg1 s (Finset.mem_range.mp hs))
  have hlogprod : ∑ s ∈ Finset.range t, Real.log (1 + g s) =
      Real.log (∏ s ∈ Finset.range t, (1 + g s)) := by
    rw [Real.log_prod]
    intro s _
    have := hg0 s (Finset.mem_range.mp ‹s ∈ Finset.range t›)
    linarith
  have hlogle : Real.log (∏ s ∈ Finset.range t, (1 + g s)) ≤
      Real.log ((α 0)⁻¹) :=
    Real.log_le_log (Finset.prod_pos fun s _ => by
      have := hg0 s (Finset.mem_range.mp ‹s ∈ Finset.range t›)
      linarith) hprod_le
  have hsum2 : (∑ s ∈ Finset.range t, g s) / 2 =
      ∑ s ∈ Finset.range t, g s / 2 := by
    rw [Finset.sum_div]
  have hfinal : (∑ s ∈ Finset.range t, g s) / 2 ≤ Real.log ((α 0)⁻¹) := by
    rw [hsum2]
    calc
      ∑ s ∈ Finset.range t, g s / 2 ≤ ∑ s ∈ Finset.range t, Real.log (1 + g s) :=
        hsum
      _ = Real.log (∏ s ∈ Finset.range t, (1 + g s)) := hlogprod
      _ ≤ Real.log ((α 0)⁻¹) := hlogle
  linarith

end Erdos787Analytic
