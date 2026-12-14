import Mathlib

/-!
# Sub256 scratch: KM / hp1 budget arithmetic for FibreUniform fibres

Scratch only: `C:\Temp\opencode\sub256_fibreuniform_budget.lean`
(report `sub256_fibreuniform_km_budget.md`). No edits to `proofs/`.
Verify with `lake env lean C:\Temp\opencode\sub256_fibreuniform_budget.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic`.

This file proves only the elementary real-arithmetic core of the budget
comparison in the report (no KMInput, no E162/E161 import needed):

* `log_two_mul_K256`: `log (2 * (8 * exp (363 * k))) = 363 * k + log 16`;
  hence one greedy/fibre step costs `log (2K) = 363 * kf + log 16` in `ℓ`.
* `km_budget_fail_rge1_256`: with the normalisation `C ≥ 1` of the
  Kelley--Meka constant in `KMInput230` (Sub230KMHp1:85-89), if
  `L ≥ 363 * kf` (as holds for the *upper* bound on
  `log (2 / α_{B'})` at fibre depth `r ≥ 1`, where that upper bound is
  `≥ r * log (2K) ≥ log (2K) > 363 * kf`), then
  `C * L^12 + log 8 > 363 * kf`: the KM loss `exp (C * L^12)` does not
  fit in `K = 8 * exp (363 * kf)`.  Holds for every `kf ≥ 2`.
* `e162_budget_fail_256`: the in-tree terminal exponent
  `E162 ℓ = 4 * Loss161 ℓ + ℓ + 5 = 8400000 * (ℓ + 1)^4 + ℓ + 5`
  (Sub168Iteration162:320-322, Sub161HstepDischarge:373) exceeds
  `363 * kf` whenever `ℓ ≥ 363 * kf` (again the `r ≥ 1` regime), for
  every `kf ≥ 1`, with the tree's exact constants (no unknown `C`).
* `e162_at_two_pow88_256`: at `kf = 2^88` and the `r = 0` bound
  `ℓ ≤ 64100` (from `ℓ ≤ 1000 * log kf + 3000`, Sub230), `E162 ℓ < 363 * kf`:
  the hp1/iteration162 budget *does* fit at `r = 0` at produced scale
  (cf. tree `budget149_ineq` / `budget162_209`).
-/

open Real

namespace Erdos787Analytic.Sub257FibreBudget

/-- One step costs `log (2K) = 363 * kf + log 16` for `K = 8 * exp (363 * kf)`. -/
theorem log_two_mul_K256 (k : ℝ) :
    Real.log (2 * (8 * Real.exp (363 * k))) = 363 * k + Real.log 16 := by
  have heq : (2 : ℝ) * (8 * Real.exp (363 * k)) = 16 * Real.exp (363 * k) := by ring
  rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **KM budget failure at `r ≥ 1` (normalised `C ≥ 1`).** If the KM
log-parameter upper bound `L` is at least `363 * kf`, then
`C * L^12 + log 8 > 363 * kf` for every `kf ≥ 2`: `exp (C * L^12)` does
not fit inside `8 * exp (363 * kf)`. -/
theorem km_budget_fail_rge1_256 {C k L : ℝ} (hC : 1 ≤ C) (hk : 2 ≤ k)
    (hL : 363 * k ≤ L) :
    363 * k < C * L ^ 12 + Real.log 8 := by
  have hkpos : (0 : ℝ) < 363 * k := by linarith
  have hbase : (726 : ℝ) ≤ 363 * k := by linarith
  have hpowL : (363 * k) ^ 12 ≤ L ^ 12 :=
    pow_le_pow_left₀ hkpos.le hL 12
  have hpow11 : (1 : ℝ) < (363 * k) ^ 11 :=
    one_lt_pow₀ (by linarith : (1 : ℝ) < 363 * k) (by norm_num)
  have hsplit : (363 * k) ^ 12 = (363 * k) * (363 * k) ^ 11 := by ring
  have hgt : 363 * k < (363 * k) ^ 12 := by
    rw [hsplit]
    calc 363 * k = (363 * k) * 1 := by ring
      _ < (363 * k) * (363 * k) ^ 11 :=
          mul_lt_mul_of_pos_left hpow11 hkpos
  have hCmul : (363 * k) ^ 12 ≤ C * L ^ 12 := by
    calc (363 * k) ^ 12 ≤ L ^ 12 := hpowL
      _ = 1 * L ^ 12 := by ring
      _ ≤ C * L ^ 12 :=
          mul_le_mul_of_nonneg_right hC (pow_nonneg (le_trans hkpos.le hL) 12)
  have hlog8 : (0 : ℝ) < Real.log 8 := Real.log_pos (by norm_num)
  linarith

/-- **hp1/E162 budget failure at `r ≥ 1` (exact tree constants).**
`E162 ℓ = 8400000 * (ℓ + 1)^4 + ℓ + 5` exceeds `363 * kf` whenever
`ℓ ≥ 363 * kf`, for every `kf ≥ 1`. -/
theorem e162_budget_fail_256 {k ℓ : ℝ} (hk : 1 ≤ k) (hℓ : 363 * k ≤ ℓ) :
    363 * k < 8400000 * (ℓ + 1) ^ 4 + ℓ + 5 := by
  have hkpos : (0 : ℝ) < 363 * k := by linarith
  have hℓnn : (0 : ℝ) ≤ ℓ := le_trans hkpos.le hℓ
  have hpow : (363 * k) ^ 4 ≤ (ℓ + 1) ^ 4 :=
    pow_le_pow_left₀ hkpos.le
      (le_trans hℓ (by linarith : ℓ ≤ ℓ + 1)) 4
  have h4gt : 363 * k < (363 * k) ^ 4 := by
    have h3 : (1 : ℝ) < (363 * k) ^ 3 :=
      one_lt_pow₀ (by linarith : (1 : ℝ) < 363 * k) (by norm_num)
    have hsplit : (363 * k) ^ 4 = (363 * k) * (363 * k) ^ 3 := by ring
    rw [hsplit]
    calc 363 * k = (363 * k) * 1 := by ring
      _ < (363 * k) * (363 * k) ^ 3 := mul_lt_mul_of_pos_left h3 hkpos
  have h8400 : (363 * k) ^ 4 ≤ 8400000 * (ℓ + 1) ^ 4 := by
    calc (363 * k) ^ 4 ≤ (ℓ + 1) ^ 4 := hpow
      _ = 1 * (ℓ + 1) ^ 4 := by ring
      _ ≤ 8400000 * (ℓ + 1) ^ 4 :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (pow_nonneg (by linarith) 4)
  linarith

/-- **`r = 0` budget fits at `kf = 2^88` for the E162 (hp1) loss.**
With `ℓ ≤ 64100` (the Sub230 bound `1000 * log kf + 3000` at
`kf = 2^88` is `≤ 63997`; `64100` is a safe round bound),
`E162 ℓ < 363 * kf`. Pure integer arithmetic, `norm_num`. -/
theorem e162_at_two_pow88_256 :
    8400000 * (64100 + 1) ^ 4 + 64100 + 5 < 363 * (2 : ℝ) ^ 88 := by
  norm_num

/-- The `r = 0` log bound at `kf = 2^88`: `1000 * log (2^88) + 3000 ≤ 64100`.
Uses `log 2 < 0.6931471808` (`Real.log_two_lt_d9`). -/
theorem ell0_le_64100_256 :
    1000 * Real.log ((2 : ℝ) ^ 88) + 3000 ≤ 64100 := by
  rw [Real.log_pow]
  push_cast
  have h := Real.log_two_lt_d9
  linarith

end Erdos787Analytic.Sub257FibreBudget

#print axioms Erdos787Analytic.Sub257FibreBudget.log_two_mul_K256
#print axioms Erdos787Analytic.Sub257FibreBudget.km_budget_fail_rge1_256
#print axioms Erdos787Analytic.Sub257FibreBudget.e162_budget_fail_256
#print axioms Erdos787Analytic.Sub257FibreBudget.e162_at_two_pow88_256
#print axioms Erdos787Analytic.Sub257FibreBudget.ell0_le_64100_256
