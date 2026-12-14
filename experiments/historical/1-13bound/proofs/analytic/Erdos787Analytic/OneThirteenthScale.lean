import Mathlib

/-!
# Real-analytic scale assembly for the 1/13 lower bound

This module formalizes the final scale-conversion step of the internally
audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, equations (24)-(25)).

The synthesis proves, for a host of size `n = exp x` and a scale `k`, that

* the orbit/volume ledger needs `log n >= C k^13 h^9` (`h = log(2k) + O(1)`),
* and the near-ambient transfer then yields `M(A) >= k * x / log x`.

This file proves the two elementary implications that turn those inputs into
the final exponent:

* `oneThirteenthThreshold_le_sqrt`: if `k^13 (log(2k)+1)^9 <= x / (2C)`, then
  the configuration threshold `D_13(k) = exp(C k^13 (log(2k)+1)^9)` is at most
  `sqrt n = exp (x/2)`;
* `one_thirteenth_lower_bound`: if the transfer output holds at such a scale
  `k = floor ((1/2) x^(1/13) (log x)^(-9/13))`, then
  `M(A) >> x^(14/13) (log x)^(-22/13)`, i.e.
  `M(A) >> (log n)^(14/13) / (log log n)^(22/13)`.

The analytic inputs (the density-increment iteration, the trichotomy, and the
near-ambient transfer) are *not* proved here: they enter as the explicit
hypothesis `HasOneThirteenthTransfer`.  Thus this file is a fully checked
reduction, not a proof of the 1/13 theorem from first principles.
-/

namespace Erdos787Analytic

open Real

/-- The configuration threshold `D_13(k)` of the 1/13 synthesis, in the
non-rounded real form `exp (C * k^13 * (log (2k) + 1)^9)`.  The paper uses
`ceil` of this quantity; rounding is irrelevant for the final exponent and is
not modelled here. -/
noncomputable def oneThirteenthThreshold (C : ℝ) (k : ℕ) : ℝ :=
  Real.exp (C * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9)

/-- The real scale `z = (1/2) x^(1/13) (log x)^(-9/13)` whose floor is the
chosen configuration scale `k`.  The factor `1/2` is the ambient half-space
reserve `D_13(k) <= n^(1/2)`. -/
noncomputable def oneThirteenthScale (x : ℝ) : ℝ :=
  (1 / 2) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)

theorem oneThirteenthScale_nonneg {x : ℝ} (hx : 0 < x)
    (hy : 0 ≤ Real.log x) : 0 ≤ oneThirteenthScale x := by
  unfold oneThirteenthScale
  have h1 : 0 ≤ x ^ (1 / 13 : ℝ) := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ (Real.log x) ^ (-(9 / 13) : ℝ) := Real.rpow_nonneg hy _
  positivity

/-- `(x^(1/13))^13 = x` for `x > 0`. -/
theorem scale_pow_thirteen {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 13 : ℝ)) ^ 13 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 13 : ℝ)) 13, ← Real.rpow_mul hx.le]
  rw [show (1 / 13 : ℝ) * ((13 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- `(y^(-9/13))^13 = (y^9)⁻¹` for `y > 0`. -/
theorem log_pow_thirteen {y : ℝ} (hy : 0 < y) :
    (y ^ (-(9 / 13) : ℝ)) ^ 13 = (y ^ 9)⁻¹ := by
  have h1 : (y ^ (-(9 / 13) : ℝ)) ^ (13 : ℝ) = y ^ (-9 : ℝ) := by
    rw [← Real.rpow_mul hy.le]
    congr 1
    norm_num
  have h2 : y ^ (-9 : ℝ) = (y ^ 9)⁻¹ := by
    rw [Real.rpow_neg hy.le]
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    (y ^ (-(9 / 13) : ℝ)) ^ 13 = (y ^ (-(9 / 13) : ℝ)) ^ (13 : ℝ) :=
      (Real.rpow_natCast _ 13).symm
    _ = y ^ (-9 : ℝ) := h1
    _ = (y ^ 9)⁻¹ := h2

/-- The pure scale inequality: a scale `k` below
`(1/2) x^(1/13) (log x)^(-9/13)` satisfies `k^13 (log x)^9 <= x`. -/
theorem thirteen_power_mul_le {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : (k : ℝ) ≤ oneThirteenthScale x)
    (hy : 0 < Real.log x) :
    (k : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ x := by
  have hk13 : (k : ℝ) ^ 13 ≤ (oneThirteenthScale x) ^ 13 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hk 13
  have hscale : (oneThirteenthScale x) ^ 13 =
      (1 / 2 : ℝ) ^ 13 * x * ((Real.log x) ^ 9)⁻¹ := by
    unfold oneThirteenthScale
    rw [mul_pow, mul_pow, scale_pow_thirteen hx, log_pow_thirteen hy]
  have hy9 : (Real.log x) ^ 9 ≠ 0 := pow_ne_zero 9 hy.ne'
  have hmul : (k : ℝ) ^ 13 * (Real.log x) ^ 9 ≤
      ((1 / 2 : ℝ) ^ 13 * x * ((Real.log x) ^ 9)⁻¹) * (Real.log x) ^ 9 := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_right hk13 (pow_pos hy 9).le
  have hsimp : ((1 / 2 : ℝ) ^ 13 * x * ((Real.log x) ^ 9)⁻¹) *
      (Real.log x) ^ 9 = (1 / 2 : ℝ) ^ 13 * x := by
    field_simp
  rw [hsimp] at hmul
  have hhalf : (1 / 2 : ℝ) ^ 13 ≤ 1 := by norm_num
  have hhalfle : (1 / 2 : ℝ) ^ 13 * x ≤ x := by
    simpa using mul_le_mul_of_nonneg_right hhalf hx.le
  linarith [hmul, hhalfle]

/-- A floor of a nonnegative real is at most that real. -/
theorem floor_oneThirteenthScale_le {x : ℝ} (hx : 0 < x)
    (hy : 0 ≤ Real.log x) :
    (Nat.floor (oneThirteenthScale x) : ℝ) ≤ oneThirteenthScale x :=
  Nat.floor_le (oneThirteenthScale_nonneg hx hy)

/-- If the scale is at least `2`, its floor is at least half the scale. -/
theorem half_scale_le_floor {x : ℝ} (h2 : 2 ≤ oneThirteenthScale x) :
    oneThirteenthScale x / 2 ≤ (Nat.floor (oneThirteenthScale x) : ℝ) := by
  have hlt : oneThirteenthScale x < (Nat.floor (oneThirteenthScale x) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

/-- For `x >= 1` and `log x >= 1` the scale is at most `x`. -/
theorem oneThirteenthScale_le_x {x : ℝ} (hx1 : 1 ≤ x)
    (hy : 1 ≤ Real.log x) : oneThirteenthScale x ≤ x := by
  have hx : 0 < x := by linarith
  have hy0 : 0 < Real.log x := by linarith
  have hA : x ^ (1 / 13 : ℝ) ≤ x := by
    calc
      x ^ (1 / 13 : ℝ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hB : (Real.log x) ^ (-(9 / 13) : ℝ) ≤ 1 := by
    calc
      (Real.log x) ^ (-(9 / 13) : ℝ) ≤ (Real.log x) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hB0 : 0 ≤ (Real.log x) ^ (-(9 / 13) : ℝ) := Real.rpow_nonneg hy0.le _
  have hA0 : 0 ≤ x ^ (1 / 13 : ℝ) := Real.rpow_nonneg hx.le _
  unfold oneThirteenthScale
  nlinarith [mul_le_mul hA hB hB0 hx.le, mul_nonneg hA0 hB0]

/-- `log (2k) + 1 <= log x + 2` when `1 <= k <= x`. -/
theorem log_two_mul_add_one_le {x : ℝ} (hx : 0 < x) {k : ℕ} (hk1 : 1 ≤ k)
    (hkx : (k : ℝ) ≤ x) :
    Real.log (2 * (k : ℝ)) + 1 ≤ Real.log x + 2 := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk1
  have h2kpos : 0 < 2 * (k : ℝ) := by positivity
  have h2k : 2 * (k : ℝ) ≤ 2 * x := by linarith
  have hlog : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * x) :=
    Real.log_le_log h2kpos h2k
  have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hx.ne']
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

/-- `(y+2)^9 <= 512 y^9` for `y >= 2`. -/
theorem log_add_two_pow_nine {y : ℝ} (hy : 2 ≤ y) :
    (y + 2) ^ 9 ≤ 512 * y ^ 9 := by
  have h : y + 2 ≤ 2 * y := by linarith
  have h0 : 0 ≤ y + 2 := by linarith
  have hpow : (y + 2) ^ 9 ≤ (2 * y) ^ 9 := pow_le_pow_left₀ h0 h 9
  calc
    (y + 2) ^ 9 ≤ (2 * y) ^ 9 := hpow
    _ = 512 * y ^ 9 := by
      rw [mul_pow]
      norm_num

/-- The threshold is within the ambient square root once the rank/width
ledger has produced `k^13 (log(2k)+1)^9 <= 512 x` and `C <= 1/1024`. -/
theorem oneThirteenthThreshold_le_sqrt {C x : ℝ} (_hC0 : 0 ≤ C)
    (hC : C ≤ 1 / 1024) (hx : 0 < x) (hy : 2 ≤ Real.log x) {k : ℕ}
    (hk1 : 1 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hk : (k : ℝ) ≤ oneThirteenthScale x) :
    oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) := by
  have hy0 : 0 < Real.log x := by linarith
  have hkpow : (k : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ x :=
    thirteen_power_mul_le hx hk hy0
  have hlog2k := log_two_mul_add_one_le hx hk1 hkx
  have hbase : 0 ≤ Real.log (2 * (k : ℝ)) + 1 := by
    have h2k : 1 ≤ 2 * (k : ℝ) := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    linarith [Real.log_nonneg h2k]
  have h9 : (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ 512 * (Real.log x) ^ 9 := by
    calc
      (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ (Real.log x + 2) ^ 9 :=
        pow_le_pow_left₀ hbase hlog2k 9
      _ ≤ 512 * (Real.log x) ^ 9 := log_add_two_pow_nine hy
  have hkh : (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ 512 * x := by
    have hk13 : 0 ≤ (k : ℝ) ^ 13 := pow_nonneg (Nat.cast_nonneg k) 13
    calc
      (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤
          (k : ℝ) ^ 13 * (512 * (Real.log x) ^ 9) :=
        mul_le_mul_of_nonneg_left h9 hk13
      _ = 512 * ((k : ℝ) ^ 13 * (Real.log x) ^ 9) := by ring
      _ ≤ 512 * x := by nlinarith [hkpow]
  have hmain : C * ((k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9) ≤ x / 2 := by
    have hK0 : 0 ≤ (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 13) (pow_nonneg hbase 9)
    have hmul := mul_le_mul hC hkh hK0 (by norm_num : (0 : ℝ) ≤ 1 / 1024)
    have hval : (1 / 1024 : ℝ) * (512 * x) = x / 2 := by ring
    linarith [hmul, hval]
  unfold oneThirteenthThreshold
  rw [← Real.exp_half]
  apply Real.exp_le_exp.mpr
  linarith

/-- The transfer output of the 1/13 synthesis, kept as an explicit predicate
rather than an axiom: at every admissible scale `k` (one whose configuration
threshold fits under `sqrt n = exp (x/2)`), the maximum sum-avoiding size `M`
is at least `k * x / log x`. -/
def HasOneThirteenthTransfer (C x M : ℝ) : Prop :=
  ∀ k : ℕ, oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) →
    (k : ℝ) * (x / Real.log x) ≤ M

theorem hasOneThirteenthTransfer_mono {C x M M' : ℝ}
    (h : HasOneThirteenthTransfer C x M) (hMM' : M ≤ M') :
    HasOneThirteenthTransfer C x M' :=
  fun k hk => le_trans (h k hk) hMM'

/-- Main assembly: combining the scale choice with the transfer output gives
the `1/13` exponent in the form
`M >= (1/4) (log n)^(14/13) (log log n)^(-22/13)` for `n = exp x`. -/
theorem one_thirteenth_lower_bound {x M C : ℝ} (hx : 0 < x)
    (hy : 2 ≤ Real.log x)
    (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (htransfer : HasOneThirteenthTransfer C x M) :
    (1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hy0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have hx2 : Real.exp 2 ≤ x := (Real.le_log_iff_exp_le hx).mp hy
    have h1 : (1 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2
      linarith
    linarith
  let z := oneThirteenthScale x
  let k := Nat.floor z
  have hz0 : 0 ≤ z := oneThirteenthScale_nonneg hx hy0.le
  have hz2 : 2 ≤ z := by simpa [z] using hxbig
  have hkz : (k : ℝ) ≤ z := by
    simpa [k, z] using Nat.floor_le hz0
  have hk2 : 2 ≤ k := by
    have hmono : Nat.floor (2 : ℝ) ≤ Nat.floor z := Nat.floor_mono hz2
    have h2 : Nat.floor (2 : ℝ) = 2 := by norm_num
    have : 2 ≤ Nat.floor z := by omega
    simpa [k] using this
  have hk1 : 1 ≤ k := by omega
  have hkx : (k : ℝ) ≤ x := by
    have hzle : z ≤ x := by
      simpa [z] using oneThirteenthScale_le_x hx1 (by linarith : 1 ≤ Real.log x)
    exact le_trans hkz hzle
  have hthr : oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) :=
    oneThirteenthThreshold_le_sqrt hC0 hC hx hy hk1 hkx (by simpa [z] using hkz)
  have hM : (k : ℝ) * (x / Real.log x) ≤ M := htransfer k hthr
  have hkge : z / 2 ≤ (k : ℝ) := by
    have := half_scale_le_floor hz2
    simpa [k] using this
  have hquarter : (1 / 4) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) ≤ (k : ℝ) := by
    have hzform : z / 2 = (1 / 4) * x ^ (1 / 13 : ℝ) *
        (Real.log x) ^ (-(9 / 13) : ℝ) := by
      unfold z
      unfold oneThirteenthScale
      ring
    rw [← hzform]
    exact hkge
  have hxy : 0 ≤ x / Real.log x := div_nonneg hx.le hy0.le
  have hstep : (1 / 4) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) * (x / Real.log x) ≤ M := by
    calc
      (1 / 4) * x ^ (1 / 13 : ℝ) *
          (Real.log x) ^ (-(9 / 13) : ℝ) * (x / Real.log x) ≤
          (k : ℝ) * (x / Real.log x) := by
        exact mul_le_mul_of_nonneg_right hquarter hxy
      _ ≤ M := hM
  have hid : (1 / 4) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) * (x / Real.log x) =
      (1 / 4) * x ^ (14 / 13 : ℝ) *
        (Real.log x) ^ (-(22 / 13) : ℝ) := by
    have hx13 : x ^ (1 / 13 : ℝ) * x = x ^ (14 / 13 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      norm_num
    have hy9 : (Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ) =
        (Real.log x) ^ (-(22 / 13) : ℝ) := by
      rw [← Real.rpow_add hy0]
      norm_num
    have hxdiv : x / Real.log x = x * (Real.log x) ^ (-1 : ℝ) := by
      rw [div_eq_mul_inv, Real.rpow_neg_one]
    rw [hxdiv]
    calc
      (1 / 4) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ) *
          (x * (Real.log x) ^ (-1 : ℝ)) =
          (1 / 4) * (x ^ (1 / 13 : ℝ) * x) *
            ((Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)) := by
        ring
      _ = (1 / 4) * x ^ (14 / 13 : ℝ) *
            (Real.log x) ^ (-(22 / 13) : ℝ) := by
        rw [hx13, hy9]
  rw [hid] at hstep
  exact hstep

/-- Single-scale restriction of `HasOneThirteenthTransfer` at a fixed `k`:
the exact statement consumed at `OneThirteenthScale.lean:252`. -/
def HasOneThirteenthTransferAt (C x M : ℝ) (k : ℕ) : Prop :=
  oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) →
    (k : ℝ) * (x / Real.log x) ≤ M

/-- Constant-scaled transfer: coefficient `c` in front of `k * x / log x`.
This is the shape delivered by the audit's `M(A) ≫ k * log n / log log n`
(`paper/luna_1_13_integrated_audit_2026-12-05.md:492-497`), as opposed to
the coefficient-`1` form of `HasOneThirteenthTransfer`. -/
def HasOneThirteenthTransferScaled (c C x M : ℝ) : Prop :=
  ∀ k : ℕ, oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) →
    c * ((k : ℝ) * (x / Real.log x)) ≤ M

/-- The threshold at `k = 0` is `exp 0 = 1` (the factor `(0:ℝ)^13` kills
everything, regardless of `log 0`). -/
theorem sub3_threshold_zero (C : ℝ) : oneThirteenthThreshold C 0 = 1 := by
  unfold oneThirteenthThreshold
  simp

/-- One-level unfolding of the transfer antecedent:
`oneThirteenthThreshold C k ≤ sqrt (exp x)` iff the exponent
`C * k^13 * (log (2k) + 1)^9 ≤ x / 2`. -/
theorem sub3_threshold_le_sqrt_exp_iff {C x : ℝ} (k : ℕ) :
    oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) ↔
      C * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤ x / 2 := by
  unfold oneThirteenthThreshold
  rw [← Real.exp_half]
  exact Real.exp_le_exp

/-- `HasOneThirteenthTransfer` restricts to every single scale. -/
theorem sub3_has_at_of_has {C x M : ℝ} (h : HasOneThirteenthTransfer C x M)
    (k : ℕ) : HasOneThirteenthTransferAt C x M k :=
  fun hk => h k hk

/-- Conversely, the single-scale statements for all `k` reassemble to
`HasOneThirteenthTransfer` (by definition). -/
theorem sub3_has_of_forall_at {C x M : ℝ}
    (h : ∀ k : ℕ, HasOneThirteenthTransferAt C x M k) :
    HasOneThirteenthTransfer C x M :=
  fun k hk => h k hk

/-- Necessary condition at `k = 0`: if `0 ≤ x` then the antecedent holds
at `k = 0` (`1 ≤ exp (x/2)`), so `HasOneThirteenthTransfer C x M`
forces `0 ≤ M`. -/
theorem sub3_zero_le_of_has {C x M : ℝ}
    (h : HasOneThirteenthTransfer C x M) (hx : 0 ≤ x) : 0 ≤ M := by
  have hant : oneThirteenthThreshold C 0 ≤ Real.sqrt (Real.exp x) := by
    rw [sub3_threshold_zero, ← Real.exp_half]
    have h1 : (1 : ℝ) ≤ Real.exp (x / 2) := by
      calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
        _ ≤ Real.exp (x / 2) :=
          Real.exp_le_exp.mpr (div_nonneg hx (by norm_num))
    exact h1
  have h0 := h 0 hant
  simpa using h0

/-- Monotonicity in `C`: a smaller `C` gives a smaller threshold, hence a
weaker antecedent and a stronger transfer statement. -/
theorem sub3_has_mono_C {C C' x M : ℝ} (hCC' : C ≤ C')
    (h : HasOneThirteenthTransfer C x M) :
    HasOneThirteenthTransfer C' x M := by
  intro k hk
  apply h k
  have hbase : 0 ≤ Real.log (2 * (k : ℝ)) + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hlog : 0 ≤ Real.log (2 * (k : ℝ)) :=
        Real.log_nonneg (by linarith)
      linarith
  have hKnn : 0 ≤ (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 13) (pow_nonneg hbase 9)
  have hthr : oneThirteenthThreshold C k ≤ oneThirteenthThreshold C' k := by
    unfold oneThirteenthThreshold
    apply Real.exp_le_exp.mpr
    calc C * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9
        = C * ((k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9) := by ring
      _ ≤ C' * ((k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9) :=
          mul_le_mul_of_nonneg_right hCC' hKnn
      _ = C' * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 := by ring
  exact le_trans hthr hk

/-- The transfer at a scale `k` sitting below the chosen real scale:
the threshold fits under `sqrt (exp x)` by the already proved
`oneThirteenthThreshold_le_sqrt`
(`OneThirteenthScale.lean:167-203`), so the transfer bound holds at `k`.
This is the assembly performed inline at `OneThirteenthScale.lean:250-252`. -/
theorem sub3_le_of_has_of_le_scale {x M C : ℝ} (hx : 0 < x)
    (hy : 2 ≤ Real.log x) (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024) {k : ℕ}
    (hk1 : 1 ≤ k) (hkx : (k : ℝ) ≤ x) (hk : (k : ℝ) ≤ oneThirteenthScale x)
    (h : HasOneThirteenthTransfer C x M) :
    (k : ℝ) * (x / Real.log x) ≤ M :=
  h k (oneThirteenthThreshold_le_sqrt hC0 hC hx hy hk1 hkx hk)

/-- `HasOneThirteenthTransfer` implies its constant-scaled version for
`0 ≤ c ≤ 1` when the transferred term `k * x / log x` is nonnegative. -/
theorem sub3_scaled_of_has {c C x M : ℝ} (hc1 : c ≤ 1)
    (hx : 0 < x) (hy : 0 < Real.log x)
    (h : HasOneThirteenthTransfer C x M) :
    HasOneThirteenthTransferScaled c C x M := by
  intro k hk
  have htermnn : 0 ≤ (k : ℝ) * (x / Real.log x) :=
    mul_nonneg (Nat.cast_nonneg k) (div_nonneg hx.le hy.le)
  have hle : c * ((k : ℝ) * (x / Real.log x)) ≤ (k : ℝ) * (x / Real.log x) := by
    calc c * ((k : ℝ) * (x / Real.log x))
        ≤ 1 * ((k : ℝ) * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_right hc1 htermnn
      _ = (k : ℝ) * (x / Real.log x) := one_mul _
  exact le_trans hle (h k hk)

/-- A scaled transfer with constant `c > 0` reassembles to the unscaled
transfer for the rescaled bound `M / c`. -/
theorem sub3_has_of_scaled {c C x M : ℝ} (hc : 0 < c)
    (h : HasOneThirteenthTransferScaled c C x M) :
    HasOneThirteenthTransfer C x (M / c) := by
  intro k hk
  have hkM := h k hk
  rw [le_div_iff₀ hc]
  calc ((k : ℝ) * (x / Real.log x)) * c
      = c * ((k : ℝ) * (x / Real.log x)) := by ring
    _ ≤ M := hkM

/-- Constant-scaled transfer suffices for the `1/13` exponent, at the
cost of the constant: the conclusion is `(c/4) * x^(14/13) * (log x)^(-22/13)
≤ M` instead of `(1/4) * ... ≤ M`.  Proof: apply the already proved
`one_thirteenth_lower_bound` (`OneThirteenthScale.lean:221-299`) to the
rescaled bound `M / c` and multiply through by `c`. -/
theorem sub3_one_thirteenth_lower_bound_of_scaled {c x M C : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hy : 2 ≤ Real.log x) (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (hscaled : HasOneThirteenthTransferScaled c C x M) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hy0 : 0 < Real.log x := by linarith
  have hmain := one_thirteenth_lower_bound hx hy hxbig hC0 hC
    (sub3_has_of_scaled hc hscaled)
  have hTnn : 0 ≤ (1 / 4 : ℝ) * x ^ (14 / 13 : ℝ) *
      (Real.log x) ^ (-(22 / 13) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
      (Real.rpow_nonneg hy0.le _)
  calc (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
      = c * ((1 / 4) * x ^ (14 / 13 : ℝ) *
          (Real.log x) ^ (-(22 / 13) : ℝ)) := by ring
    _ ≤ c * (M / c) := mul_le_mul_of_nonneg_left hmain hc.le
    _ = M := by field_simp

/-- Exponent algebra from a single-scale bound: if `k` is at least a
quarter of the real scale and `k * (x / log x) ≤ M`, then the `1/13`
exponent bound holds.  This is the calculation at
`OneThirteenthScale.lean:265-299`, isolated from the choice of `k`. -/
theorem sub3_lower_bound_of_single {x M : ℝ} {k : ℕ} (hx : 0 < x)
    (hy : 2 ≤ Real.log x)
    (hkge : (1 / 4) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ) ≤
      (k : ℝ))
    (hM : (k : ℝ) * (x / Real.log x) ≤ M) :
    (1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hy0 : 0 < Real.log x := by linarith
  have hxy : 0 ≤ x / Real.log x := div_nonneg hx.le hy0.le
  have hstep : (1 / 4) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) * (x / Real.log x) ≤ M := by
    calc (1 / 4) * x ^ (1 / 13 : ℝ) *
          (Real.log x) ^ (-(9 / 13) : ℝ) * (x / Real.log x) ≤
          (k : ℝ) * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right hkge hxy
      _ ≤ M := hM
  have hid : (1 / 4) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) * (x / Real.log x) =
      (1 / 4) * x ^ (14 / 13 : ℝ) *
        (Real.log x) ^ (-(22 / 13) : ℝ) := by
    have hx13 : x ^ (1 / 13 : ℝ) * x = x ^ (14 / 13 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      norm_num
    have hy9 : (Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ) =
        (Real.log x) ^ (-(22 / 13) : ℝ) := by
      rw [← Real.rpow_add hy0]
      norm_num
    have hxdiv : x / Real.log x = x * (Real.log x) ^ (-1 : ℝ) := by
      rw [div_eq_mul_inv, Real.rpow_neg_one]
    rw [hxdiv]
    calc (1 / 4) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ) *
          (x * (Real.log x) ^ (-1 : ℝ)) =
          (1 / 4) * (x ^ (1 / 13 : ℝ) * x) *
            ((Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)) := by
          ring
      _ = (1 / 4) * x ^ (14 / 13 : ℝ) *
            (Real.log x) ^ (-(22 / 13) : ℝ) := by
          rw [hx13, hy9]
  rwa [hid] at hstep

/-- Single-scale sufficiency at the floor scale: the conclusion of
`one_thirteenth_lower_bound` already follows from
`HasOneThirteenthTransferAt` at `k = Nat.floor (oneThirteenthScale x)`
alone, because the proof at `OneThirteenthScale.lean:250-252` only ever
applies the transfer hypothesis at that one `k` (whose threshold fits by
`oneThirteenthThreshold_le_sqrt`).  Hence the `∀ k` in
`HasOneThirteenthTransfer` is strictly stronger than what the consumer
needs. -/
theorem sub3_one_thirteenth_lower_bound_of_at_floor {x M C : ℝ} (hx : 0 < x)
    (hy : 2 ≤ Real.log x) (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (hat : HasOneThirteenthTransferAt C x M (Nat.floor (oneThirteenthScale x))) :
    (1 / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hy0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have hx2 : Real.exp 2 ≤ x := (Real.le_log_iff_exp_le hx).mp hy
    have h1 : (1 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2
      linarith
    linarith
  set z := oneThirteenthScale x with hzdef
  set k := Nat.floor z with hkdef
  have hz0 : 0 ≤ z := oneThirteenthScale_nonneg hx hy0.le
  have hz2 : 2 ≤ z := by simpa [hzdef] using hxbig
  have hkz : (k : ℝ) ≤ z := by simpa [hkdef] using Nat.floor_le hz0
  have hk2 : 2 ≤ k := by
    have hmono : Nat.floor (2 : ℝ) ≤ Nat.floor z := Nat.floor_mono hz2
    have h2 : Nat.floor (2 : ℝ) = 2 := by norm_num
    have h2k : 2 ≤ Nat.floor z := by omega
    simpa [hkdef] using h2k
  have hk1 : 1 ≤ k := by omega
  have hkx : (k : ℝ) ≤ x := by
    have hzle : z ≤ x := by
      simpa [hzdef] using oneThirteenthScale_le_x hx1 (by linarith : 1 ≤ Real.log x)
    exact le_trans hkz hzle
  have hthr : oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) :=
    oneThirteenthThreshold_le_sqrt hC0 hC hx hy hk1 hkx (by simpa [hzdef] using hkz)
  have hM : (k : ℝ) * (x / Real.log x) ≤ M := hat (by simpa [hkdef, hzdef] using hthr)
  have hkge : z / 2 ≤ (k : ℝ) := by
    have hhalf := half_scale_le_floor hz2
    simpa [hkdef] using hhalf
  have hquarter : (1 / 4) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) ≤ (k : ℝ) := by
    have hzform : z / 2 = (1 / 4) * x ^ (1 / 13 : ℝ) *
        (Real.log x) ^ (-(9 / 13) : ℝ) := by
      unfold oneThirteenthScale at hzdef
      rw [hzdef]
      ring
    rw [← hzform]
    exact hkge
  exact sub3_lower_bound_of_single hx hy hquarter hM

/-- Corner case: at `C = 0` the threshold is identically `1`, so for
`x / log x > 0` the antecedent holds for every `k` and no finite `M` can
satisfy `HasOneThirteenthTransfer 0 x M`.  Hence the hypothesis of
`one_thirteenth_lower_bound` is (expectedly) unsatisfiable at `C = 0`;
a discharge must exhibit a specific `C > 0`. -/
theorem sub3_not_has_of_C_eq_zero {x M : ℝ} (hx : 0 < x)
    (hy : 0 < Real.log x) : ¬ HasOneThirteenthTransfer 0 x M := by
  intro h
  have hpos : 0 < x / Real.log x := div_pos hx hy
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (x / Real.log x))
  have hant : oneThirteenthThreshold 0 k ≤ Real.sqrt (Real.exp x) := by
    have hthr : oneThirteenthThreshold 0 k = 1 := by
      unfold oneThirteenthThreshold
      simp
    rw [hthr, ← Real.exp_half]
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr (div_nonneg hx.le (by norm_num))
  have hkle := h k hant
  have hgt : M < (k : ℝ) * (x / Real.log x) := (div_lt_iff₀ hpos).mp hk
  linarith

/-- Scaled single-scale sufficiency: a constant-scaled transfer
bound at the single floor scale `k = Nat.floor (oneThirteenthScale x)`
already yields the `1/13` exponent with constant `c/4`.  This is
the weakest form of the transfer hypothesis consumed downstream:
the SSV core need only deliver, for some `c > 0` and `C > 0`,
`c * (k * x / log x) ≤ M` at that one scale. -/
theorem sub3_scaled_lower_bound_of_at_floor {c x M C : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hy : 2 ≤ Real.log x) (hxbig : 2 ≤ oneThirteenthScale x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (hk : c * ((Nat.floor (oneThirteenthScale x) : ℝ) * (x / Real.log x)) ≤ M) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hM : (Nat.floor (oneThirteenthScale x) : ℝ) * (x / Real.log x) ≤ M / c := by
    rw [le_div_iff₀ hc]
    calc ((Nat.floor (oneThirteenthScale x) : ℝ) * (x / Real.log x)) * c
        = c * ((Nat.floor (oneThirteenthScale x) : ℝ) * (x / Real.log x)) := by
          ring
      _ ≤ M := hk
  have hmain := sub3_one_thirteenth_lower_bound_of_at_floor hx hy hxbig hC0 hC
    (M := M / c) (fun _ => hM)
  have hy0 : 0 < Real.log x := by linarith
  have hTnn : 0 ≤ (1 / 4 : ℝ) * x ^ (14 / 13 : ℝ) *
      (Real.log x) ^ (-(22 / 13) : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _))
      (Real.rpow_nonneg hy0.le _)
  calc (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ)
      = c * ((1 / 4) * x ^ (14 / 13 : ℝ) *
          (Real.log x) ^ (-(22 / 13) : ℝ)) := by ring
    _ ≤ c * (M / c) := mul_le_mul_of_nonneg_left hmain hc.le
    _ = M := by field_simp
end Erdos787Analytic
