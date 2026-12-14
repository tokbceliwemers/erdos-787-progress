import Erdos787Analytic.A5DefectInterface

/-!
# Clean unconditional A.5 arithmetic (§2.3 of the `1/13` proof)

This module isolates the purely arithmetic content of the A.5 bootstrap
in `paper/luna_1_13_proof_2026-12-10.md` §2.3, as unconditional real
lemmas (no Fourier hypotheses):

* (a) for `0 ≤ ε ≤ 1`,
  `(1 - ε / 8) * (1 + 3 * ε / 4) ≥ 1 + 17 * ε / 32`, since the difference
  is `3 * ε * (1 - ε) / 32 ≥ 0`;
* (b) if the (unsmoothed) pairing is at least `1 + 17 * ε / 32` and the
  variation loss is at most `ε / 32`, then the smoothed pairing is at
  least `1 + ε / 2`;
* (c) if `log₂ (2 / ν) ≤ r` (in particular if
  `r = ⌈log₂ (2 / ν)⌉₊`), then `2 * (1 / 2) ^ r ≤ ν`, i.e.
  `2 ^ (1 - r) ≤ ν` — the off-spectrum factor `2^{1-r}` in §2.3.  Hence
  also `ν + 2 * (1 / 2) ^ r ≤ 2 * ν`.

Parts (a) and (b) are the existing `a5_unsmoothed_pairing_lower` and
`a5_smoothed_pairing_lower` of `A5DefectInterface` specialised to the
clean unconditional statements; part (c) is `Real.rpow_logb` plus
`Nat.le_ceil`.
-/

namespace Erdos787Analytic

/-- (a) The §2.3 product computation: for `0 ≤ ε ≤ 1`,
`(1 - ε / 8) * (1 + 3 * ε / 4) ≥ 1 + 17 * ε / 32`. -/
theorem swarm05_a5_product_lower {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 + 17 * ε / 32 ≤ (1 - ε / 8) * (1 + 3 * ε / 4) := by
  have hε : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (sub_nonneg.mpr hε1)
  have heq : (1 - ε / 8) * (1 + 3 * ε / 4) =
      1 + 17 * ε / 32 + 3 * (ε * (1 - ε)) / 32 := by ring
  rw [heq]
  linarith

/-- (a′) The same product bound as a corollary of the existing
`a5_unsmoothed_pairing_lower`, with the defect and pointwise factors
left abstract. -/
theorem swarm05_a5_product_lower_of_factors {ε d c pairing : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd : 1 - ε / 8 ≤ d) (hc : 1 + 3 * ε / 4 ≤ c)
    (hpair : d * c ≤ pairing) :
    1 + 17 * ε / 32 ≤ pairing :=
  a5_unsmoothed_pairing_lower hε0 hε1 hd hc hpair

/-- (b) Smoothing step: if the pairing is at least `1 + 17 * ε / 32`
and the variation loss `|smoothed - pairing|` is at most `ε / 32`
(here via an abstract loss bound), then the smoothed pairing is at
least `1 + ε / 2` — the A.5 output of §2.3. -/
theorem swarm05_a5_smoothed_lower_of_loss_le {ε pairing smoothed loss : ℝ}
    (hpair : 1 + 17 * ε / 32 ≤ pairing)
    (hloss : |smoothed - pairing| ≤ loss) (hlossle : loss ≤ ε / 32) :
    1 + ε / 2 ≤ smoothed :=
  a5_smoothed_pairing_lower hpair hloss hlossle

/-- (b′) Smoothing step with the loss bound already specialised to
`ε / 32`. -/
theorem swarm05_a5_smoothed_lower {ε pairing smoothed : ℝ}
    (hpair : 1 + 17 * ε / 32 ≤ pairing)
    (hloss : |smoothed - pairing| ≤ ε / 32) :
    1 + ε / 2 ≤ smoothed :=
  swarm05_a5_smoothed_lower_of_loss_le hpair hloss le_rfl

/-- (a)+(b) chained: from the defect factor `1 - ε / 8 ≤ d`, the
pointwise factor `1 + 3 * ε / 4 ≤ c`, `d * c ≤ pairing`, and variation
loss at most `ε / 32`, the smoothed pairing is at least `1 + ε / 2`. -/
theorem swarm05_a5_smoothed_lower_clean {ε d c pairing smoothed loss : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd : 1 - ε / 8 ≤ d) (hc : 1 + 3 * ε / 4 ≤ c)
    (hpair : d * c ≤ pairing)
    (hloss : |smoothed - pairing| ≤ loss) (hlossle : loss ≤ ε / 32) :
    1 + ε / 2 ≤ smoothed :=
  swarm05_a5_smoothed_lower_of_loss_le
    (swarm05_a5_product_lower_of_factors hε0 hε1 hd hc hpair) hloss hlossle

/-- (c), usable form: if `log₂ (2 / ν) ≤ r` and `0 < ν`, then
`2 * (1 / 2) ^ r ≤ ν`.  This is the estimate `2^{1-r} ≤ ν` used for the
off-spectrum deviation in §2.3, for an arbitrary admissible depth `r`. -/
theorem swarm05_two_mul_half_pow_le_of_logb_le {ν : ℝ} {r : ℕ} (hν : 0 < ν)
    (hr : Real.logb 2 (2 / ν) ≤ (r : ℝ)) :
    2 * (1 / 2 : ℝ) ^ r ≤ ν := by
  have h2r : (2 : ℝ) / ν ≤ (2 : ℝ) ^ r := by
    calc (2 : ℝ) / ν = (2 : ℝ) ^ (Real.logb 2 (2 / ν)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ (r : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      _ = (2 : ℝ) ^ r := by rw [Real.rpow_natCast]
  have h2 : (2 : ℝ) ≤ ν * (2 : ℝ) ^ r := by
    have h := mul_le_mul_of_nonneg_left h2r hν.le
    rwa [mul_div_cancel₀ _ hν.ne'] at h
  calc 2 * (1 / 2 : ℝ) ^ r = 2 / (2 : ℝ) ^ r := by
        rw [div_pow, one_pow, mul_one_div]
    _ ≤ ν := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
        exact h2

/-- (c) Ceiling form: for `0 < ν ≤ 2` and
`r = ⌈log₂ (2 / ν)⌉₊`, `2 * (1 / 2) ^ r ≤ ν`, i.e. `2 ^ (1 - r) ≤ ν`.
(The hypothesis `ν ≤ 2` is the regime of §2.3; the inequality itself
needs only `0 < ν`, via `Nat.le_ceil`.) -/
theorem swarm05_two_mul_half_pow_le_of_ceil_logb {ν : ℝ} (hν : 0 < ν)
    (hνle : ν ≤ 2) :
    2 * (1 / 2 : ℝ) ^ (⌈Real.logb 2 (2 / ν)⌉₊) ≤ ν :=
  swarm05_two_mul_half_pow_le_of_logb_le hν (Nat.le_ceil _)

/-- (c), `rpow` form of `2 ^ (1 - r) ≤ ν` at
`r = ⌈log₂ (2 / ν)⌉₊`, for `0 < ν ≤ 2`. -/
theorem swarm05_two_rpow_one_sub_le_of_ceil_logb {ν : ℝ} (hν : 0 < ν)
    (hνle : ν ≤ 2) :
    (2 : ℝ) ^ (1 - (⌈Real.logb 2 (2 / ν)⌉₊ : ℝ)) ≤ ν := by
  have h := swarm05_two_mul_half_pow_le_of_ceil_logb hν hνle
  have heq : (2 : ℝ) ^ (1 - (⌈Real.logb 2 (2 / ν)⌉₊ : ℝ)) =
      2 * (1 / 2 : ℝ) ^ (⌈Real.logb 2 (2 / ν)⌉₊) := by
    calc (2 : ℝ) ^ (1 - (⌈Real.logb 2 (2 / ν)⌉₊ : ℝ)) =
          2 / (2 : ℝ) ^ (⌈Real.logb 2 (2 / ν)⌉₊) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
            Real.rpow_natCast]
      _ = 2 * (1 / 2 : ℝ) ^ (⌈Real.logb 2 (2 / ν)⌉₊) := by
          rw [div_pow, one_pow, mul_one_div]
  rw [heq]
  exact h

/-- (c), `zpow` form of `2 ^ (1 - r) ≤ ν` at
`r = ⌈log₂ (2 / ν)⌉₊`, for `0 < ν ≤ 2`. -/
theorem swarm05_two_zpow_one_sub_le_of_ceil_logb {ν : ℝ} (hν : 0 < ν)
    (hνle : ν ≤ 2) :
    (2 : ℝ) ^ ((1 : ℤ) - (⌈Real.logb 2 (2 / ν)⌉₊ : ℤ)) ≤ ν := by
  have h := swarm05_two_mul_half_pow_le_of_ceil_logb hν hνle
  have heq : (2 : ℝ) ^ ((1 : ℤ) - (⌈Real.logb 2 (2 / ν)⌉₊ : ℤ)) =
      2 * (1 / 2 : ℝ) ^ (⌈Real.logb 2 (2 / ν)⌉₊) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast,
      div_pow, one_pow, mul_one_div]
  rw [heq]
  exact h

/-- (c) consequence used in §2.3: at `r = ⌈log₂ (2 / ν)⌉₊` with
`0 < ν ≤ 2`, `ν + 2 * (1 / 2) ^ r ≤ 2 * ν`, so the split-spectrum
deviation `ν + 2^{1-r}` is at most `2ν`. -/
theorem swarm05_add_two_mul_half_pow_le_of_ceil_logb {ν : ℝ} (hν : 0 < ν)
    (hνle : ν ≤ 2) :
    ν + 2 * (1 / 2 : ℝ) ^ (⌈Real.logb 2 (2 / ν)⌉₊) ≤ 2 * ν := by
  have h := swarm05_two_mul_half_pow_le_of_ceil_logb hν hνle
  linarith

end Erdos787Analytic
