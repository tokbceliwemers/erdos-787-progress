import Erdos787Analytic.OneThirteenthScale

/-!
# Scaled transfer and scale choice for the 1/13 bound (§7)

This file formalizes the scaled form of §7 of
`paper/luna_1_13_proof_2026-12-10.md` (equations (24') and (25')) on top of
`OneThirteenthScale.lean` (scaled variants, lines 300-500).

* `swarmScale c0 x = c0 * x^(1/13) * (log x)^(-9/13)` is the real scale
  whose floor is the configuration scale `k` in §7.  At `c0 = 1/2` it is
  definitionally the `oneThirteenthScale x` of `OneThirteenthScale.lean`.
* `swarm15ScaleCoeff C = min (1/2) (1 / (1024 * (|C| + 1)))` is an explicit
  scale coefficient depending on the ledger constant `C` of (24').
  It satisfies `0 < c0(C) ≤ 1/2` and `C * c0(C)^13 ≤ 1/1024` for `C ≥ 0`
  (proved from `c0 ≤ 1`, hence `c0^13 ≤ c0`, and `C / (C + 1) ≤ 1`).
* Threshold fit (part (b)): if `C * c0^13 ≤ 1/1024` and
  `k ≤ swarmScale c0 x`, then
  `oneThirteenthThreshold C k ≤ sqrt (exp x)`, i.e. in the paper's form
  `exp (C * k^13 * (log (2k) + 1)^9) ≤ exp (x/2)`.
  This is proved directly for general `C ≥ 0`, generalizing
  `oneThirteenthThreshold_le_sqrt`, which is the case `c0 = 1/2` under the
  normalization `C ≤ 1/1024` (since then `C * (1/2)^13 ≤ 1/1024`); that
  case is also recorded as `swarm15_threshold_le_sqrt_half_scale`.
  The general-`C` scale-choice statement is named
  `swarm15GeneralCScaleChoice` and is *proved*
  (`swarm15_generalC_scale_choice`), not assumed.
* Transfer conclusion (part (a)): if the scaled transfer
  `HasOneThirteenthTransferScaled c C x M` holds and the threshold fits
  at `k = Nat.floor (swarmScale c0 x)` (the explicit hypothesis `hthr`),
  then `(c * c0 / 2) * x^(14/13) * (log x)^(-22/13) ≤ M`.
  At `c0 = 1/2` the coefficient is `c / 4`, recovering
  `sub3_one_thirteenth_lower_bound_of_scaled`.  Combining the two parts
  gives the general-`C` conclusion with `c0 = swarm15ScaleCoeff C`,
  with no `C ≤ 1/1024` assumption.

Conditionality: the only analytic input is the named hypothesis
`HasOneThirteenthTransferScaled c C x M` (the SSV near-ambient transfer
output with coefficient `c`), together with the explicit regime hypotheses
`2 ≤ log x` and `2 ≤ swarmScale c0 x`.  The threshold-fit hypothesis
`hthr` in the single-scale theorem is discharged in the general-`C`
theorem by the choice `c0 = swarm15ScaleCoeff C`.
-/

namespace Erdos787Analytic

/-- The real scale `c0 * x^(1/13) * (log x)^(-9/13)` of §7, with general
scale coefficient `c0` (the paper chooses `c0` small depending on `C`). -/
noncomputable def swarmScale (c0 x : ℝ) : ℝ :=
  c0 * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)

/-- Explicit scale coefficient depending on the ledger constant `C`:
`c0(C) = min (1/2) (1 / (1024 * (|C| + 1)))`.  It is positive, at most
`1/2`, and (for `C ≥ 0`) satisfies `C * c0(C)^13 ≤ 1/1024`; see
`swarm15ScaleCoeff_mul_pow_le`.  The bound is not optimal (a 13th-root
choice would also work) but is elementary and sufficient. -/
noncomputable def swarm15ScaleCoeff (C : ℝ) : ℝ :=
  min (1 / 2) (1 / (1024 * (|C| + 1)))

/-- The general-`C` scale-choice statement of §7: there is a coefficient
`c0` (depending on `C`) with `0 < c0 ≤ 1/2` and `C * c0^13 ≤ 1/1024`
such that every `k` below the `c0`-scale and below `x` has configuration
threshold at most `sqrt (exp x)`.  Proved in
`swarm15_generalC_scale_choice`. -/
def swarm15GeneralCScaleChoice (C x : ℝ) : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ C * c0 ^ 13 ≤ 1 / 1024 ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x → (k : ℝ) ≤ swarmScale c0 x →
      oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x)

theorem swarmScale_nonneg {c0 x : ℝ} (hc0 : 0 ≤ c0) (hx : 0 ≤ x)
    (hy : 0 ≤ Real.log x) : 0 ≤ swarmScale c0 x := by
  unfold swarmScale
  exact mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg hx _))
    (Real.rpow_nonneg hy _)

/-- At `c0 = 1/2` the general scale is `oneThirteenthScale`. -/
theorem swarmScale_half_eq_oneThirteenthScale (x : ℝ) :
    swarmScale (1 / 2) x = oneThirteenthScale x := by
  unfold swarmScale oneThirteenthScale
  ring

theorem swarmScale_le_oneThirteenthScale {c0 x : ℝ} (hc0 : 0 ≤ c0)
    (hc0half : c0 ≤ 1 / 2) (hx : 0 ≤ x) (hy : 0 ≤ Real.log x) :
    swarmScale c0 x ≤ oneThirteenthScale x := by
  rw [← swarmScale_half_eq_oneThirteenthScale]
  unfold swarmScale
  have hA : 0 ≤ x ^ (1 / 13 : ℝ) := Real.rpow_nonneg hx _
  have hB : 0 ≤ (Real.log x) ^ (-(9 / 13) : ℝ) := Real.rpow_nonneg hy _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc0half hA) hB

theorem swarmScale_le_x_of_le_half {c0 x : ℝ} (hc0 : 0 ≤ c0)
    (hc0half : c0 ≤ 1 / 2) (hx1 : 1 ≤ x) (hy1 : 1 ≤ Real.log x) :
    swarmScale c0 x ≤ x :=
  le_trans (swarmScale_le_oneThirteenthScale hc0 hc0half (by linarith) (by linarith))
    (oneThirteenthScale_le_x hx1 hy1)

/-- Exponent identity: `x^(1/13) * x = x^(14/13)`. -/
theorem swarm15_x_rpow_mul {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 13 : ℝ) * x = x ^ (14 / 13 : ℝ) := by
  nth_rewrite 2 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  norm_num

/-- Exponent identity: `(log x)^(-9/13) * (log x)^(-1) = (log x)^(-22/13)`. -/
theorem swarm15_log_rpow_mul {x : ℝ} (hx : 0 < x) (hy : 0 < Real.log x) :
    (Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ) =
      (Real.log x) ^ (-(22 / 13) : ℝ) := by
  rw [← Real.rpow_add hy]
  norm_num

/-- The transfer-term identity behind `1/13 + 1 = 14/13` and
`9/13 + 1 = 22/13`: the scale factor times `x / log x` is the final
exponent form. -/
theorem swarm15_scale_mul_div_log {a x : ℝ} (hx : 0 < x)
    (hy : 0 < Real.log x) :
    (a * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)) *
        (x / Real.log x) =
      a * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) := by
  have hx13 := swarm15_x_rpow_mul hx
  have hy9 := swarm15_log_rpow_mul hx hy
  have hxdiv : x / Real.log x = x * (Real.log x) ^ (-1 : ℝ) := by
    rw [div_eq_mul_inv, Real.rpow_neg_one]
  rw [hxdiv]
  calc (a * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)) *
          (x * (Real.log x) ^ (-1 : ℝ)) =
        a * (x ^ (1 / 13 : ℝ) * x) *
          ((Real.log x) ^ (-(9 / 13) : ℝ) * (Real.log x) ^ (-1 : ℝ)) := by
        ring
    _ = a * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) := by
        rw [hx13, hy9]

/-- Corollary of the identity for the named scale `swarmScale c0 x`. -/
theorem swarm15_swarmScale_mul_div_log {c0 x : ℝ} (hx : 0 < x)
    (hy : 0 < Real.log x) :
    swarmScale c0 x * (x / Real.log x) =
      c0 * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) := by
  unfold swarmScale
  exact swarm15_scale_mul_div_log hx hy

/-- The `13`th power of the scale: `(swarmScale c0 x)^13 * (log x)^9 =
c0^13 * x`, generalizing `thirteen_power_mul_le` at `c0 = 1/2`. -/
theorem swarmScale_pow_thirteen_mul {c0 x : ℝ} (hx : 0 < x)
    (hy : 0 < Real.log x) :
    (swarmScale c0 x) ^ 13 * (Real.log x) ^ 9 = c0 ^ 13 * x := by
  have hscale : (swarmScale c0 x) ^ 13 =
      c0 ^ 13 * x * ((Real.log x) ^ 9)⁻¹ := by
    unfold swarmScale
    rw [mul_pow, mul_pow, scale_pow_thirteen hx, log_pow_thirteen hy]
    ring
  have hy9ne : (Real.log x) ^ 9 ≠ 0 := pow_ne_zero 9 hy.ne'
  rw [hscale]
  field_simp

/-- A scale `k` below `swarmScale c0 x` satisfies
`k^13 * (log x)^9 ≤ c0^13 * x` (the identity `z^13 * (log x)^9 = c0^13 x`
of §7, with `z = c0 * x^(1/13) * (log x)^(-9/13)`). -/
theorem swarm15_pow_mul_log_le_of_le_swarmScale {c0 x : ℝ} (hx : 0 < x)
    (hy : 0 < Real.log x) {k : ℕ} (hk : (k : ℝ) ≤ swarmScale c0 x) :
    (k : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ c0 ^ 13 * x := by
  have hk13 : (k : ℝ) ^ 13 ≤ (swarmScale c0 x) ^ 13 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hk 13
  calc (k : ℝ) ^ 13 * (Real.log x) ^ 9
      ≤ (swarmScale c0 x) ^ 13 * (Real.log x) ^ 9 :=
        mul_le_mul_of_nonneg_right hk13 (pow_pos hy 9).le
    _ = c0 ^ 13 * x := swarmScale_pow_thirteen_mul hx hy

theorem swarm15_floor_swarmScale_le {c0 x : ℝ} (hc0 : 0 ≤ c0) (hx : 0 ≤ x)
    (hy : 0 ≤ Real.log x) :
    (Nat.floor (swarmScale c0 x) : ℝ) ≤ swarmScale c0 x :=
  Nat.floor_le (swarmScale_nonneg hc0 hx hy)

/-- If the general scale is at least `2`, its floor is at least half the
scale (the `⌊z⌋ ≥ z/2` step of §7). -/
theorem swarm15_half_swarmScale_le_floor {c0 x : ℝ}
    (h2 : 2 ≤ swarmScale c0 x) :
    swarmScale c0 x / 2 ≤ (Nat.floor (swarmScale c0 x) : ℝ) := by
  have hlt : swarmScale c0 x < (Nat.floor (swarmScale c0 x) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

theorem swarm15_two_le_floor_swarmScale {c0 x : ℝ}
    (h2 : 2 ≤ swarmScale c0 x) : 2 ≤ Nat.floor (swarmScale c0 x) := by
  have hmono : Nat.floor (2 : ℝ) ≤ Nat.floor (swarmScale c0 x) :=
    Nat.floor_mono h2
  have h2f : Nat.floor (2 : ℝ) = 2 := by norm_num
  omega

theorem swarm15ScaleCoeff_pos (C : ℝ) : 0 < swarm15ScaleCoeff C := by
  unfold swarm15ScaleCoeff
  exact lt_min (by norm_num) (by positivity)

theorem swarm15ScaleCoeff_le_half (C : ℝ) :
    swarm15ScaleCoeff C ≤ 1 / 2 :=
  min_le_left _ _

theorem swarm15ScaleCoeff_le_one (C : ℝ) : swarm15ScaleCoeff C ≤ 1 :=
  le_trans (swarm15ScaleCoeff_le_half C) (by norm_num)

/-- The explicit coefficient works: for `C ≥ 0`,
`C * swarm15ScaleCoeff C ^ 13 ≤ 1/1024`.  Proof uses
`c0 ≤ 1 ⇒ c0^13 ≤ c0` and `C * (1 / (1024 * (C + 1))) ≤ 1/1024`. -/
theorem swarm15ScaleCoeff_mul_pow_le {C : ℝ} (hC0 : 0 ≤ C) :
    C * (swarm15ScaleCoeff C) ^ 13 ≤ 1 / 1024 := by
  have ha0 : 0 ≤ swarm15ScaleCoeff C := (swarm15ScaleCoeff_pos C).le
  have ha1 : swarm15ScaleCoeff C ≤ 1 := swarm15ScaleCoeff_le_one C
  have ha_le : swarm15ScaleCoeff C ≤ 1 / (1024 * (C + 1)) := by
    have h := min_le_right (1 / 2 : ℝ) (1 / (1024 * (|C| + 1)))
    rwa [abs_of_nonneg hC0] at h
  have hpow_le : (swarm15ScaleCoeff C) ^ 13 ≤ swarm15ScaleCoeff C := by
    calc (swarm15ScaleCoeff C) ^ 13
        = swarm15ScaleCoeff C * (swarm15ScaleCoeff C) ^ 12 := by ring
      _ ≤ swarm15ScaleCoeff C * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) ha0
      _ = swarm15ScaleCoeff C := mul_one _
  have hden : (0 : ℝ) < 1024 * (C + 1) := by positivity
  have hle : C / (1024 * (C + 1)) ≤ 1 / 1024 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 1024)]
    nlinarith [hC0]
  have hCa : C * swarm15ScaleCoeff C ≤ 1 / 1024 := by
    calc C * swarm15ScaleCoeff C ≤ C * (1 / (1024 * (C + 1))) :=
          mul_le_mul_of_nonneg_left ha_le hC0
      _ = C / (1024 * (C + 1)) := by rw [mul_one_div]
      _ ≤ 1 / 1024 := hle
  exact le_trans (mul_le_mul_of_nonneg_left hpow_le hC0) hCa

/-- Generalized threshold fit: if `C * c0^13 ≤ 1/1024` and
`k ≤ swarmScale c0 x`, then
`oneThirteenthThreshold C k = exp (C * k^13 * (log (2k) + 1)^9) ≤
sqrt (exp x)`.  This generalizes `oneThirteenthThreshold_le_sqrt`
(the case `c0 = 1/2`, `C ≤ 1/1024`) to a general ledger constant `C`
with the scale coefficient `c0` chosen small depending on `C`. -/
theorem swarm15_threshold_le_sqrt_of_coeff_le {C c0 x : ℝ} (hC0 : 0 ≤ C)
    (hsmall : C * c0 ^ 13 ≤ 1 / 1024) (hx : 0 < x) (hy : 2 ≤ Real.log x)
    {k : ℕ} (hk1 : 1 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hk : (k : ℝ) ≤ swarmScale c0 x) :
    oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) := by
  have hy0 : 0 < Real.log x := by linarith
  have hkpow : (k : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ c0 ^ 13 * x :=
    swarm15_pow_mul_log_le_of_le_swarmScale hx hy0 hk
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
  have hkh : (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤
      512 * (c0 ^ 13 * x) := by
    have hk13 : 0 ≤ (k : ℝ) ^ 13 := pow_nonneg (Nat.cast_nonneg k) 13
    calc
      (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 ≤
          (k : ℝ) ^ 13 * (512 * (Real.log x) ^ 9) :=
        mul_le_mul_of_nonneg_left h9 hk13
      _ = 512 * ((k : ℝ) ^ 13 * (Real.log x) ^ 9) := by ring
      _ ≤ 512 * (c0 ^ 13 * x) :=
        mul_le_mul_of_nonneg_left hkpow (by norm_num)
  have hmain : C * ((k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9) ≤
      x / 2 := by
    calc
      C * ((k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9) ≤
          C * (512 * (c0 ^ 13 * x)) :=
        mul_le_mul_of_nonneg_left hkh hC0
      _ = 512 * ((C * c0 ^ 13) * x) := by ring
      _ ≤ 512 * ((1 / 1024) * x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsmall hx.le) (by norm_num)
      _ = x / 2 := by ring
  unfold oneThirteenthThreshold
  rw [← Real.exp_half]
  apply Real.exp_le_exp.mpr
  linarith

/-- The threshold fit at `c0 = 1/2` under the normalization `C ≤ 1/1024`,
via the existing `oneThirteenthThreshold_le_sqrt`. -/
theorem swarm15_threshold_le_sqrt_half_scale {C x : ℝ} (hC0 : 0 ≤ C)
    (hC : C ≤ 1 / 1024) (hx : 0 < x) (hy : 2 ≤ Real.log x) {k : ℕ}
    (hk1 : 1 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hk : (k : ℝ) ≤ swarmScale (1 / 2) x) :
    oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) := by
  have hk' : (k : ℝ) ≤ oneThirteenthScale x := by
    rwa [swarmScale_half_eq_oneThirteenthScale] at hk
  exact oneThirteenthThreshold_le_sqrt hC0 hC hx hy hk1 hkx hk'

/-- Part (b), general `C`: the scale-choice statement
`swarm15GeneralCScaleChoice C x` holds for every `C ≥ 0`, with the
explicit coefficient `c0 = swarm15ScaleCoeff C =
min (1/2) (1 / (1024 * (|C| + 1)))`.  No hypothesis on the threshold
is needed: shrinking `c0` depending on `C` gives
`C * c0^13 ≤ 1/1024`, and then the generalized threshold lemma applies. -/
theorem swarm15_generalC_scale_choice {C x : ℝ} (hC0 : 0 ≤ C) (hx : 0 < x)
    (hy : 2 ≤ Real.log x) : swarm15GeneralCScaleChoice C x :=
  ⟨swarm15ScaleCoeff C, swarm15ScaleCoeff_pos C,
    swarm15ScaleCoeff_le_half C, swarm15ScaleCoeff_mul_pow_le hC0,
    fun k hk1 hkx hk =>
      swarm15_threshold_le_sqrt_of_coeff_le hC0
        (swarm15ScaleCoeff_mul_pow_le hC0) hx hy hk1 hkx hk⟩

/-- Part (b) in existential form, without the named predicate wrapper. -/
theorem swarm15_exists_coeff_threshold_le_sqrt {C x : ℝ} (hC0 : 0 ≤ C)
    (hx : 0 < x) (hy : 2 ≤ Real.log x) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ C * c0 ^ 13 ≤ 1 / 1024 ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x → (k : ℝ) ≤ swarmScale c0 x →
        oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) :=
  swarm15_generalC_scale_choice hC0 hx hy

/-- Threshold fit at the floor scale with `c0 = swarm15ScaleCoeff C`,
for general `C ≥ 0`.  This discharges the hypothesis `hthr` of the
single-scale transfer theorem below. -/
theorem swarm15_threshold_floor_le_sqrt_coeff {C x : ℝ} (hC0 : 0 ≤ C)
    (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hscale2 : 2 ≤ swarmScale (swarm15ScaleCoeff C) x) :
    oneThirteenthThreshold C (Nat.floor (swarmScale (swarm15ScaleCoeff C) x)) ≤
      Real.sqrt (Real.exp x) := by
  have hy0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have hx2 : Real.exp 2 ≤ x := (Real.le_log_iff_exp_le hx).mp hy
    have h1 : (1 : ℝ) ≤ Real.exp 2 := by
      have hge := Real.add_one_le_exp 2
      linarith
    linarith
  have hk1 : 1 ≤ Nat.floor (swarmScale (swarm15ScaleCoeff C) x) := by
    have h2f := swarm15_two_le_floor_swarmScale hscale2
    omega
  have hk := swarm15_floor_swarmScale_le (swarm15ScaleCoeff_pos C).le
    hx.le hy0.le
  have hkx : (Nat.floor (swarmScale (swarm15ScaleCoeff C) x) : ℝ) ≤ x :=
    le_trans hk
      (swarmScale_le_x_of_le_half (swarm15ScaleCoeff_pos C).le
        (swarm15ScaleCoeff_le_half C) hx1 (by linarith))
  exact swarm15_threshold_le_sqrt_of_coeff_le hC0
    (swarm15ScaleCoeff_mul_pow_le hC0) hx hy hk1 hkx hk

/-- Part (a), general scale coefficient: the scaled transfer at
`k = Nat.floor (swarmScale c0 x)` gives
`(c * c0 / 2) * x^(14/13) * (log x)^(-22/13) ≤ M`.
The threshold fit at that floor scale is the explicit hypothesis
`hthr`; it is discharged for `c0 = swarm15ScaleCoeff C` in
`swarm15_threshold_floor_le_sqrt_coeff`. -/
theorem swarm15_lower_bound_of_scaled_at_scale {c c0 C x M : ℝ} (hc : 0 < c)
    (hc0 : 0 < c0) (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hscale2 : 2 ≤ swarmScale c0 x)
    (hthr : oneThirteenthThreshold C (Nat.floor (swarmScale c0 x)) ≤
      Real.sqrt (Real.exp x))
    (hscaled : HasOneThirteenthTransferScaled c C x M) :
    (c * c0 / 2) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hy0 : 0 < Real.log x := by linarith
  set z := swarmScale c0 x with hzdef
  set k := Nat.floor z with hkdef
  have hz2 : 2 ≤ z := by simpa [hzdef] using hscale2
  have hkge : z / 2 ≤ (k : ℝ) := by
    have hhalf := swarm15_half_swarmScale_le_floor hz2
    simpa [hkdef] using hhalf
  have hthr' : oneThirteenthThreshold C k ≤ Real.sqrt (Real.exp x) := by
    simpa [hkdef, hzdef] using hthr
  have hMscaled : c * ((k : ℝ) * (x / Real.log x)) ≤ M := hscaled k hthr'
  have hquarter : (c0 / 2) * x ^ (1 / 13 : ℝ) *
      (Real.log x) ^ (-(9 / 13) : ℝ) ≤ (k : ℝ) := by
    have hzform : z / 2 = (c0 / 2) * x ^ (1 / 13 : ℝ) *
        (Real.log x) ^ (-(9 / 13) : ℝ) := by
      rw [hzdef]
      unfold swarmScale
      ring
    rw [← hzform]
    exact hkge
  have hxy : 0 ≤ x / Real.log x := div_nonneg hx.le hy0.le
  have hstep : c * (((c0 / 2) * x ^ (1 / 13 : ℝ) *
        (Real.log x) ^ (-(9 / 13) : ℝ)) * (x / Real.log x)) ≤ M := by
    calc
      c * (((c0 / 2) * x ^ (1 / 13 : ℝ) *
            (Real.log x) ^ (-(9 / 13) : ℝ)) * (x / Real.log x)) ≤
          c * ((k : ℝ) * (x / Real.log x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hquarter hxy) hc.le
      _ ≤ M := hMscaled
  have hid : c * (((c0 / 2) * x ^ (1 / 13 : ℝ) *
        (Real.log x) ^ (-(9 / 13) : ℝ)) * (x / Real.log x)) =
      (c * c0 / 2) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) := by
    calc
      c * (((c0 / 2) * x ^ (1 / 13 : ℝ) *
            (Real.log x) ^ (-(9 / 13) : ℝ)) * (x / Real.log x)) =
          ((c * c0 / 2) * x ^ (1 / 13 : ℝ) *
            (Real.log x) ^ (-(9 / 13) : ℝ)) * (x / Real.log x) := by ring
      _ = (c * c0 / 2) * x ^ (14 / 13 : ℝ) *
            (Real.log x) ^ (-(22 / 13) : ℝ) :=
        swarm15_scale_mul_div_log hx hy0
  rwa [hid] at hstep

/-- Part (a) at the half scale `c0 = 1/2`, with the threshold fit at
`k = Nat.floor (swarmScale (1/2) x)` as the explicit hypothesis:
the conclusion is `(c/4) * x^(14/13) * (log x)^(-22/13) ≤ M`. -/
theorem swarm15_lower_bound_of_scaled_at_floor_half {c C x M : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hscale2 : 2 ≤ swarmScale (1 / 2) x)
    (hthr : oneThirteenthThreshold C (Nat.floor (swarmScale (1 / 2) x)) ≤
      Real.sqrt (Real.exp x))
    (hscaled : HasOneThirteenthTransferScaled c C x M) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have h := swarm15_lower_bound_of_scaled_at_scale hc
    (show (0 : ℝ) < 1 / 2 by norm_num) hx hy hscale2 hthr hscaled
  have heq : (c * (1 / 2) / 2) * x ^ (14 / 13 : ℝ) *
        (Real.log x) ^ (-(22 / 13) : ℝ) =
      (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) := by ring
  rwa [heq] at h

/-- Part (a) at the half scale under the normalization `C ≤ 1/1024`:
adaptation of `sub3_one_thirteenth_lower_bound_of_scaled`, with the
scale written as `swarmScale (1/2) x`. -/
theorem swarm15_lower_bound_of_scaled_half {c C x M : ℝ} (hc : 0 < c)
    (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hscale2 : 2 ≤ swarmScale (1 / 2) x)
    (hC0 : 0 ≤ C) (hC : C ≤ 1 / 1024)
    (hscaled : HasOneThirteenthTransferScaled c C x M) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M := by
  have hxbig : 2 ≤ oneThirteenthScale x := by
    rw [← swarmScale_half_eq_oneThirteenthScale]
    exact hscale2
  exact sub3_one_thirteenth_lower_bound_of_scaled hc hx hy hxbig hC0 hC hscaled

/-- Parts (a) and (b) combined for general `C ≥ 0`: with the explicit
coefficient `c0 = swarm15ScaleCoeff C`, the scaled transfer gives
`(c * c0(C) / 2) * x^(14/13) * (log x)^(-22/13) ≤ M` at
`k = Nat.floor (swarmScale c0(C) x)`.  This is the dischargeable scaled
form of §7 (25'): no `C ≤ 1/1024` normalization is assumed, because the
scale coefficient is chosen small depending on `C`. -/
theorem swarm15_lower_bound_of_scaled_general_C {c C x M : ℝ} (hc : 0 < c)
    (hC0 : 0 ≤ C) (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hscale2 : 2 ≤ swarmScale (swarm15ScaleCoeff C) x)
    (hscaled : HasOneThirteenthTransferScaled c C x M) :
    (c * swarm15ScaleCoeff C / 2) * x ^ (14 / 13 : ℝ) *
      (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M :=
  swarm15_lower_bound_of_scaled_at_scale hc (swarm15ScaleCoeff_pos C) hx hy
    hscale2 (swarm15_threshold_floor_le_sqrt_coeff hC0 hx hy hscale2) hscaled

/-- Existential form of the combined §7 conclusion: for general `C ≥ 0`
there is a scale coefficient `c0` (explicitly, `swarm15ScaleCoeff C`)
with `0 < c0 ≤ 1/2` and `C * c0^13 ≤ 1/1024` such that, whenever the
`c0`-scale is at least `2`, the scaled transfer yields
`(c * c0 / 2) * x^(14/13) * (log x)^(-22/13) ≤ M`. -/
theorem swarm15_exists_coeff_lower_bound_of_scaled {c C x M : ℝ}
    (hc : 0 < c) (hC0 : 0 ≤ C) (hx : 0 < x) (hy : 2 ≤ Real.log x)
    (hscaled : HasOneThirteenthTransferScaled c C x M) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 2 ∧ C * c0 ^ 13 ≤ 1 / 1024 ∧
      (2 ≤ swarmScale c0 x →
        (c * c0 / 2) * x ^ (14 / 13 : ℝ) *
          (Real.log x) ^ (-(22 / 13) : ℝ) ≤ M) :=
  ⟨swarm15ScaleCoeff C, swarm15ScaleCoeff_pos C,
    swarm15ScaleCoeff_le_half C, swarm15ScaleCoeff_mul_pow_le hC0,
    fun hscale2 => swarm15_lower_bound_of_scaled_general_C hc hC0 hx hy
      hscale2 hscaled⟩

end Erdos787Analytic
