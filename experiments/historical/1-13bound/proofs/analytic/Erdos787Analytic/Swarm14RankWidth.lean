import Mathlib

/-!
# Final rank--width ledger arithmetic for the 1/13 bound

This module proves only the closing ledger arithmetic of
`paper/luna_1_13_proof_2026-12-10.md` §§4--6, equations (20′), (21) and
(24), in both natural-number and real forms.

Conditionality (explicit): the analytic branch estimates are *assumed*,
not proved here. The assumed inputs are exactly

* the total-rank budget `U ≤ cU * k^10 * h^7` of (20′), obtained here
  from the four folded branch budgets (D, edge-mean, C, G), and
* the width budget `W ≤ cW * k^3 * h^2` of (21) and the step budget
  `t ≤ ct * k^2 * h` of §5.

Given those budgets, the conclusions are the products of §6, eq. (24):
`U * (W + t + k * h) ≤ cU * (cW + ct + 1) * k^13 * h^9`, and the
four-branch form with `cU = cD + cMean + cC + cG`.

Two absorption points are worth recording.

* The rank--width product itself needs only `1 ≤ k` and `1 ≤ h`
  (monotonicity `k^2 * h ≤ k^3 * h^2` and `k * h ≤ k^3 * h^2`); it does
  **not** need `h^3 ≤ k`. This is the same statement as
  `Erdos787LowerBound.rank_width_budget` in
  `proofs/ConditionedLowerBoundArithmetic.lean`, reproved here because
  that file lies outside the analytic Lake root and cannot be imported
  from this module.
* The hypothesis `h^3 ≤ k` is needed for the branch sum (20′): it
  absorbs the G term `k^9 * h^10` (via `h^3 ≤ k`) and the D terms.
  For D we prove both the unified form of §4,
  `k^6 * h^8 ≤ k^10 * h^7`, and the raw folded form
  `k^6 * (L * H^8) ≤ k^10 * h^7` for `L, H ≤ h`.
-/

namespace Erdos787Analytic

/-! ## Natural-number monomial absorptions -/

/-- Unified D-branch monomial (§4): `k^6 * h^8 ≤ k^10 * h^7` under
`h^3 ≤ k` (in fact `h ≤ k` and `k^7 ≤ k^10` suffice). -/
theorem swarm14_k6_h8_le_k10_h7_nat {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hlog : h ^ 3 ≤ k) : k ^ 6 * h ^ 8 ≤ k ^ 10 * h ^ 7 := by
  have hh_le_k : h ≤ k :=
    le_trans (pow_le_pow_right₀ hh (by norm_num : 1 ≤ 3)) hlog
  calc
    k ^ 6 * h ^ 8 = k ^ 6 * (h * h ^ 7) := by ring
    _ ≤ k ^ 6 * (k * h ^ 7) :=
      Nat.mul_le_mul (Nat.le_refl _)
        (Nat.mul_le_mul hh_le_k (Nat.le_refl _))
    _ = k ^ 7 * h ^ 7 := by ring
    _ ≤ k ^ 10 * h ^ 7 :=
      Nat.mul_le_mul (pow_le_pow_right₀ hk (by norm_num : 7 ≤ 10)) (Nat.le_refl _)

/-- G-branch monomial absorption in (20′): `k^9 * h^10 ≤ k^10 * h^7`
under `h^3 ≤ k`. -/
theorem swarm14_k9_h10_le_k10_h7_nat {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hlog : h ^ 3 ≤ k) : k ^ 9 * h ^ 10 ≤ k ^ 10 * h ^ 7 := by
  calc
    k ^ 9 * h ^ 10 = k ^ 9 * (h ^ 3 * h ^ 7) := by ring
    _ ≤ k ^ 9 * (k * h ^ 7) :=
      Nat.mul_le_mul (Nat.le_refl _)
        (Nat.mul_le_mul hlog (Nat.le_refl _))
    _ = k ^ 10 * h ^ 7 := by ring

/-- D-branch, unified form (§4): a budget `rD ≤ cD * k^6 * h^8` is
absorbed by the dominant `k^10 * h^7` budget of (20′). -/
theorem swarm14_d_branch_unified_absorbs_nat
    (k h cD rD : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h ^ 3 ≤ k)
    (hD : rD ≤ cD * (k ^ 6 * h ^ 8)) :
    rD ≤ cD * (k ^ 10 * h ^ 7) :=
  le_trans hD (Nat.mul_le_mul_left cD (swarm14_k6_h8_le_k10_h7_nat hk hh hlog))

/-- D-branch, raw folded form (§§4--5): a budget
`rD ≤ cD * (k^6 * (L * H^8))` with `L, H ≤ h` is absorbed by
`k^10 * h^7` under `h^3 ≤ k` (via `L * H^8 ≤ h^9` and `h^2 ≤ k^2`). -/
theorem swarm14_d_branch_raw_absorbs_nat
    (k h L H cD rD : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h ^ 3 ≤ k)
    (hL : L ≤ h) (hH : H ≤ h)
    (hD : rD ≤ cD * (k ^ 6 * (L * H ^ 8))) :
    rD ≤ cD * (k ^ 10 * h ^ 7) := by
  have hLH : L * H ^ 8 ≤ h ^ 9 := by
    calc
      L * H ^ 8 ≤ h * h ^ 8 :=
        Nat.mul_le_mul hL (Nat.pow_le_pow_left hH 8)
      _ = h ^ 9 := by ring
  have hh2 : h ^ 2 ≤ k ^ 2 :=
    le_trans
      (le_trans (pow_le_pow_right₀ hh (by norm_num : 2 ≤ 3)) hlog)
      (pow_le_pow_right₀ hk (by norm_num : 1 ≤ 2))
  have hmono : k ^ 6 * h ^ 9 ≤ k ^ 10 * h ^ 7 := by
    calc
      k ^ 6 * h ^ 9 = k ^ 6 * (h ^ 2 * h ^ 7) := by ring
      _ ≤ k ^ 6 * (k ^ 2 * h ^ 7) :=
        Nat.mul_le_mul (Nat.le_refl _)
          (Nat.mul_le_mul hh2 (Nat.le_refl _))
      _ = k ^ 8 * h ^ 7 := by ring
      _ ≤ k ^ 10 * h ^ 7 :=
        Nat.mul_le_mul (pow_le_pow_right₀ hk (by norm_num : 8 ≤ 10))
          (Nat.le_refl _)
  calc
    rD ≤ cD * (k ^ 6 * (L * H ^ 8)) := hD
    _ ≤ cD * (k ^ 6 * h ^ 9) :=
      Nat.mul_le_mul_left cD (Nat.mul_le_mul (Nat.le_refl _) hLH)
    _ ≤ cD * (k ^ 10 * h ^ 7) := Nat.mul_le_mul_left cD hmono

/-! ## Natural-number rank--width product (equations (20′), (21), (24)) -/

/-- Rank--width product (§6, eq. (24)): from
`U ≤ cU * k^10 * h^7`, `W ≤ cW * k^3 * h^2`, `t ≤ ct * k^2 * h` deduce
`U * (W + t + k * h) ≤ cU * (cW + ct + 1) * k^13 * h^9`.
Only `1 ≤ k`, `1 ≤ h` are needed; no `h^3 ≤ k` hypothesis is used. -/
theorem swarm14_rank_width_budget_nat
    (k h u w t cU cW ct : ℕ) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hu : u ≤ cU * (k ^ 10 * h ^ 7))
    (hw : w ≤ cW * (k ^ 3 * h ^ 2))
    (ht : t ≤ ct * (k ^ 2 * h)) :
    u * (w + t + k * h) ≤ cU * (cW + ct + 1) * (k ^ 13 * h ^ 9) := by
  have hk23 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ hk (by norm_num : 2 ≤ 3)
  have hh12 : h ≤ h ^ 2 := pow_le_pow_right₀ hh (by norm_num : 1 ≤ 2)
  have hk13 : k ≤ k ^ 3 := pow_le_pow_right₀ hk (by norm_num : 1 ≤ 3)
  have hB : k ^ 2 * h ≤ k ^ 3 * h ^ 2 := Nat.mul_le_mul hk23 hh12
  have hC : k * h ≤ k ^ 3 * h ^ 2 := Nat.mul_le_mul hk13 hh12
  have ht2 : ct * (k ^ 2 * h) ≤ ct * (k ^ 3 * h ^ 2) :=
    Nat.mul_le_mul_left ct hB
  have hsum : w + t + k * h ≤ (cW + ct + 1) * (k ^ 3 * h ^ 2) := by
    calc
      w + t + k * h ≤ cW * (k ^ 3 * h ^ 2) + ct * (k ^ 2 * h) + k * h := by
        omega
      _ ≤ cW * (k ^ 3 * h ^ 2) + ct * (k ^ 3 * h ^ 2) + (k ^ 3 * h ^ 2) := by
        omega
      _ = (cW + ct + 1) * (k ^ 3 * h ^ 2) := by ring
  calc
    u * (w + t + k * h) ≤
        (cU * (k ^ 10 * h ^ 7)) * ((cW + ct + 1) * (k ^ 3 * h ^ 2)) :=
      Nat.mul_le_mul hu hsum
    _ = cU * (cW + ct + 1) * (k ^ 13 * h ^ 9) := by ring

/-- Four-branch rank ledger (20′), natural form: the folded branch
budgets (D unified `k^6 h^8`, edge-mean `k^8 h^7`, C `k^10 h^7`,
G `k^9 h^10`) sum to at most `(cD + cMean + cC + cG) * k^10 * h^7`
under `h^3 ≤ k`. -/
theorem swarm14_branch_rank_ledger_nat
    (k h cD cMean cC cG rD rMean rC rG : ℕ)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h ^ 3 ≤ k)
    (hD : rD ≤ cD * (k ^ 6 * h ^ 8))
    (hMean : rMean ≤ cMean * (k ^ 8 * h ^ 7))
    (hC : rC ≤ cC * (k ^ 10 * h ^ 7))
    (hG : rG ≤ cG * (k ^ 9 * h ^ 10)) :
    rD + rMean + rC + rG ≤ (cD + cMean + cC + cG) * (k ^ 10 * h ^ 7) := by
  have hD' : rD ≤ cD * (k ^ 10 * h ^ 7) :=
    swarm14_d_branch_unified_absorbs_nat k h cD rD hk hh hlog hD
  have hMean' : rMean ≤ cMean * (k ^ 10 * h ^ 7) :=
    le_trans hMean
      (Nat.mul_le_mul_left cMean
        (Nat.mul_le_mul (pow_le_pow_right₀ hk (by norm_num : 8 ≤ 10))
          (Nat.le_refl _)))
  have hG' : rG ≤ cG * (k ^ 10 * h ^ 7) :=
    le_trans hG
      (Nat.mul_le_mul_left cG (swarm14_k9_h10_le_k10_h7_nat hk hh hlog))
  calc
    rD + rMean + rC + rG ≤
        cD * (k ^ 10 * h ^ 7) + cMean * (k ^ 10 * h ^ 7) +
          cC * (k ^ 10 * h ^ 7) + cG * (k ^ 10 * h ^ 7) := by omega
    _ = (cD + cMean + cC + cG) * (k ^ 10 * h ^ 7) := by ring

/-- Full volume ledger (24), natural form: composing the four-branch
ledger (20′) with the width budget (21) and the step budget `t`. -/
theorem swarm14_full_volume_budget_nat
    (k h cD cMean cC cG cW ct rD rMean rC rG w t : ℕ)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h ^ 3 ≤ k)
    (hD : rD ≤ cD * (k ^ 6 * h ^ 8))
    (hMean : rMean ≤ cMean * (k ^ 8 * h ^ 7))
    (hC : rC ≤ cC * (k ^ 10 * h ^ 7))
    (hG : rG ≤ cG * (k ^ 9 * h ^ 10))
    (hw : w ≤ cW * (k ^ 3 * h ^ 2))
    (ht : t ≤ ct * (k ^ 2 * h)) :
    (rD + rMean + rC + rG) * (w + t + k * h) ≤
      (cD + cMean + cC + cG) * (cW + ct + 1) * (k ^ 13 * h ^ 9) := by
  have hrank := swarm14_branch_rank_ledger_nat k h cD cMean cC cG
    rD rMean rC rG hk hh hlog hD hMean hC hG
  exact swarm14_rank_width_budget_nat k h (rD + rMean + rC + rG) w t
    (cD + cMean + cC + cG) cW ct hk hh hrank hw ht

/-- Configuration-threshold form of (24), natural form: the reserve
term `k^2 * h` is itself absorbed by `k^13 * h^9`, so
`Cres * (k^2 * h + U * (W + t + k * h))` is at most the explicit
constant `Cres * (1 + (cD + cMean + cC + cG) * (cW + ct + 1))` times
`k^13 * h^9`. -/
theorem swarm14_config_threshold_nat
    (k h cD cMean cC cG cW ct Cres rD rMean rC rG w t : ℕ)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hlog : h ^ 3 ≤ k)
    (hD : rD ≤ cD * (k ^ 6 * h ^ 8))
    (hMean : rMean ≤ cMean * (k ^ 8 * h ^ 7))
    (hC : rC ≤ cC * (k ^ 10 * h ^ 7))
    (hG : rG ≤ cG * (k ^ 9 * h ^ 10))
    (hw : w ≤ cW * (k ^ 3 * h ^ 2))
    (ht : t ≤ ct * (k ^ 2 * h)) :
    Cres * (k ^ 2 * h + (rD + rMean + rC + rG) * (w + t + k * h)) ≤
      Cres * (1 + (cD + cMean + cC + cG) * (cW + ct + 1)) *
        (k ^ 13 * h ^ 9) := by
  have hkle : k ^ 2 * h ≤ k ^ 13 * h ^ 9 :=
    Nat.mul_le_mul (pow_le_pow_right₀ hk (by norm_num : 2 ≤ 13))
      (pow_le_pow_right₀ hh (by norm_num : 1 ≤ 9))
  have hfull := swarm14_full_volume_budget_nat k h cD cMean cC cG cW ct
    rD rMean rC rG w t hk hh hlog hD hMean hC hG hw ht
  have hsum : k ^ 2 * h + (rD + rMean + rC + rG) * (w + t + k * h) ≤
      (1 + (cD + cMean + cC + cG) * (cW + ct + 1)) * (k ^ 13 * h ^ 9) := by
    calc
      k ^ 2 * h + (rD + rMean + rC + rG) * (w + t + k * h) ≤
          (k ^ 13 * h ^ 9) +
            (cD + cMean + cC + cG) * (cW + ct + 1) * (k ^ 13 * h ^ 9) :=
        Nat.add_le_add hkle hfull
      _ = (1 + (cD + cMean + cC + cG) * (cW + ct + 1)) *
            (k ^ 13 * h ^ 9) := by ring
  calc
    Cres * (k ^ 2 * h + (rD + rMean + rC + rG) * (w + t + k * h)) ≤
        Cres * ((1 + (cD + cMean + cC + cG) * (cW + ct + 1)) *
          (k ^ 13 * h ^ 9)) :=
      Nat.mul_le_mul_left Cres hsum
    _ = Cres * (1 + (cD + cMean + cC + cG) * (cW + ct + 1)) *
          (k ^ 13 * h ^ 9) := by ring

/-! ## Real monomial absorptions -/

/-- Unified D-branch monomial (§4), real form:
`K^6 * H^8 ≤ K^10 * H^7` for `1 ≤ K`, `1 ≤ H`, `H^3 ≤ K`. -/
theorem swarm14_k6_h8_le_k10_h7_real {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hlog : H ^ 3 ≤ K) : K ^ 6 * H ^ 8 ≤ K ^ 10 * H ^ 7 := by
  have hK0 : 0 ≤ K := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hh_le_k : H ≤ K :=
    le_trans (pow_le_pow_right₀ hH (by norm_num : 1 ≤ 3)) hlog
  calc
    K ^ 6 * H ^ 8 = K ^ 6 * (H * H ^ 7) := by ring
    _ ≤ K ^ 6 * (K * H ^ 7) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hh_le_k (pow_nonneg hH0 7))
        (pow_nonneg hK0 6)
    _ = K ^ 7 * H ^ 7 := by ring
    _ ≤ K ^ 10 * H ^ 7 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hK (by norm_num : 7 ≤ 10)) (pow_nonneg hH0 7)

/-- G-branch monomial absorption (20′), real form:
`K^9 * H^10 ≤ K^10 * H^7` for `1 ≤ K`, `1 ≤ H`, `H^3 ≤ K`. -/
theorem swarm14_k9_h10_le_k10_h7_real {K H : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hlog : H ^ 3 ≤ K) : K ^ 9 * H ^ 10 ≤ K ^ 10 * H ^ 7 := by
  have hK0 : 0 ≤ K := by linarith
  have hH0 : 0 ≤ H := by linarith
  calc
    K ^ 9 * H ^ 10 = K ^ 9 * (H ^ 3 * H ^ 7) := by ring
    _ ≤ K ^ 9 * (K * H ^ 7) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlog (pow_nonneg hH0 7))
        (pow_nonneg hK0 9)
    _ = K ^ 10 * H ^ 7 := by ring

/-- D-branch, unified form (§4), real form: a budget
`rD ≤ cD * K^6 * H^8` is absorbed by `cD * K^10 * H^7`. -/
theorem swarm14_d_branch_unified_absorbs_real
    {K H rD cD : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H) (hlog : H ^ 3 ≤ K)
    (hcD : 0 ≤ cD) (hD : rD ≤ cD * (K ^ 6 * H ^ 8)) :
    rD ≤ cD * (K ^ 10 * H ^ 7) :=
  le_trans hD
    (mul_le_mul_of_nonneg_left
      (swarm14_k6_h8_le_k10_h7_real hK hH hlog) hcD)

/-! ## Real rank--width product (equations (20′), (21), (24)) -/

/-- Rank--width product (§6, eq. (24)), real form: from
`U ≤ cU * K^10 * H^7`, `W ≤ cW * K^3 * H^2`, `t ≤ ct * K^2 * H` deduce
`U * (W + t + K * H) ≤ cU * (cW + ct + 1) * K^13 * H^9`.
Only `1 ≤ K`, `1 ≤ H` are needed; no `H^3 ≤ K` hypothesis is used. -/
theorem swarm14_rank_width_budget_real
    {K H U W t cU cW ct : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (ht0 : 0 ≤ t)
    (hcU : 0 ≤ cU) (hcW : 0 ≤ cW) (hct : 0 ≤ ct)
    (hu : U ≤ cU * (K ^ 10 * H ^ 7))
    (hw : W ≤ cW * (K ^ 3 * H ^ 2))
    (ht : t ≤ ct * (K ^ 2 * H)) :
    U * (W + t + K * H) ≤ cU * (cW + ct + 1) * (K ^ 13 * H ^ 9) := by
  have hK0 : 0 ≤ K := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hk23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ 3)
  have hh12 : H ≤ H ^ 2 := pow_le_pow_right₀ hH (by norm_num : 1 ≤ 2)
  have hk13 : K ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num : 1 ≤ 3)
  have hB : K ^ 2 * H ≤ K ^ 3 * H ^ 2 :=
    mul_le_mul hk23 hh12 hH0 (pow_nonneg hK0 3)
  have hC : K * H ≤ K ^ 3 * H ^ 2 :=
    mul_le_mul hk13 hh12 hH0 (pow_nonneg hK0 3)
  have ht2 : ct * (K ^ 2 * H) ≤ ct * (K ^ 3 * H ^ 2) :=
    mul_le_mul_of_nonneg_left hB hct
  have hsum : W + t + K * H ≤ (cW + ct + 1) * (K ^ 3 * H ^ 2) := by
    calc
      W + t + K * H ≤ cW * (K ^ 3 * H ^ 2) + ct * (K ^ 2 * H) + K * H := by
        linarith [hw, ht]
      _ ≤ cW * (K ^ 3 * H ^ 2) + ct * (K ^ 3 * H ^ 2) + (K ^ 3 * H ^ 2) := by
        linarith [ht2, hC]
      _ = (cW + ct + 1) * (K ^ 3 * H ^ 2) := by ring
  have hmiddle0 : 0 ≤ W + t + K * H :=
    add_nonneg (add_nonneg hW0 ht0) (mul_nonneg hK0 hH0)
  have hUbound0 : 0 ≤ cU * (K ^ 10 * H ^ 7) :=
    mul_nonneg hcU (mul_nonneg (pow_nonneg hK0 10) (pow_nonneg hH0 7))
  calc
    U * (W + t + K * H) ≤
        (cU * (K ^ 10 * H ^ 7)) * ((cW + ct + 1) * (K ^ 3 * H ^ 2)) :=
      mul_le_mul hu hsum hmiddle0 hUbound0
    _ = cU * (cW + ct + 1) * (K ^ 13 * H ^ 9) := by ring

/-- Four-branch rank ledger (20′), real form: the folded branch
budgets (D unified `K^6 H^8`, edge-mean `K^8 H^7`, C `K^10 H^7`,
G `K^9 H^10`) sum to at most `(cD + cMean + cC + cG) * K^10 * H^7`
under `H^3 ≤ K`. -/
theorem swarm14_branch_rank_ledger_real
    {K H cD cMean cC cG rD rMean rC rG : ℝ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hlog : H ^ 3 ≤ K)
    (hcD : 0 ≤ cD) (hcMean : 0 ≤ cMean) (hcC : 0 ≤ cC) (hcG : 0 ≤ cG)
    (hD : rD ≤ cD * (K ^ 6 * H ^ 8))
    (hMean : rMean ≤ cMean * (K ^ 8 * H ^ 7))
    (hC : rC ≤ cC * (K ^ 10 * H ^ 7))
    (hG : rG ≤ cG * (K ^ 9 * H ^ 10)) :
    rD + rMean + rC + rG ≤ (cD + cMean + cC + cG) * (K ^ 10 * H ^ 7) := by
  have hH0 : 0 ≤ H := by linarith
  have hD' : rD ≤ cD * (K ^ 10 * H ^ 7) :=
    swarm14_d_branch_unified_absorbs_real hK hH hlog hcD hD
  have hMean' : rMean ≤ cMean * (K ^ 10 * H ^ 7) :=
    le_trans hMean
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hK (by norm_num : 8 ≤ 10)) (pow_nonneg hH0 7))
        hcMean)
  have hG' : rG ≤ cG * (K ^ 10 * H ^ 7) :=
    le_trans hG
      (mul_le_mul_of_nonneg_left
        (swarm14_k9_h10_le_k10_h7_real hK hH hlog) hcG)
  calc
    rD + rMean + rC + rG ≤
        cD * (K ^ 10 * H ^ 7) + cMean * (K ^ 10 * H ^ 7) +
          cC * (K ^ 10 * H ^ 7) + cG * (K ^ 10 * H ^ 7) := by
      linarith [hD', hMean', hC, hG']
    _ = (cD + cMean + cC + cG) * (K ^ 10 * H ^ 7) := by ring

/-- Full volume ledger (24), real form: composing the four-branch
ledger (20′) with the width budget (21) and the step budget `t`. -/
theorem swarm14_full_volume_budget_real
    {K H cD cMean cC cG cW ct rD rMean rC rG W t : ℝ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hlog : H ^ 3 ≤ K)
    (hrD : 0 ≤ rD) (hrMean : 0 ≤ rMean) (hrC : 0 ≤ rC) (hrG : 0 ≤ rG)
    (hW0 : 0 ≤ W) (ht0 : 0 ≤ t)
    (hcD : 0 ≤ cD) (hcMean : 0 ≤ cMean) (hcC : 0 ≤ cC) (hcG : 0 ≤ cG)
    (hcW : 0 ≤ cW) (hct : 0 ≤ ct)
    (hD : rD ≤ cD * (K ^ 6 * H ^ 8))
    (hMean : rMean ≤ cMean * (K ^ 8 * H ^ 7))
    (hC : rC ≤ cC * (K ^ 10 * H ^ 7))
    (hG : rG ≤ cG * (K ^ 9 * H ^ 10))
    (hw : W ≤ cW * (K ^ 3 * H ^ 2))
    (ht : t ≤ ct * (K ^ 2 * H)) :
    (rD + rMean + rC + rG) * (W + t + K * H) ≤
      (cD + cMean + cC + cG) * (cW + ct + 1) * (K ^ 13 * H ^ 9) := by
  have hrank := swarm14_branch_rank_ledger_real hK hH hlog
    hcD hcMean hcC hcG hD hMean hC hG
  have hU0 : 0 ≤ rD + rMean + rC + rG :=
    add_nonneg (add_nonneg (add_nonneg hrD hrMean) hrC) hrG
  have hcU0 : 0 ≤ cD + cMean + cC + cG :=
    add_nonneg (add_nonneg (add_nonneg hcD hcMean) hcC) hcG
  exact swarm14_rank_width_budget_real hK hH hU0 hW0 ht0 hcU0 hcW hct
    hrank hw ht

end Erdos787Analytic
