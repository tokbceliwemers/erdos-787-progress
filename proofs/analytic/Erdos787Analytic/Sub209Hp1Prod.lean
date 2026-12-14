import Erdos787Analytic.Sub196InitCases
import Erdos787Analytic.Sub193FloorLen

/-!
# Sub209: hP1 for produced tuples (Sub208 form)

Scratch only: `C:\Temp\opencode\sub209_hp1prod.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `sorry`/`native_decide`.

## Trace (task step 1)

`Sub169Hp1Midpoint.hp1_169` (447-461) needs beyond the package
(`Xp` nonempty, doubling at `Dd kf`, `X'' ⊆ Xp`, halving, Freiman iso,
`N ≤ 8·Dr⁴|Xp|+1`, `Odd N`): `hk88 : 2^88 ≤ kf`, `hk2 : 2 ≤ kf`,
`hBnd : ∀ x ∈ X'', |x| ≤ N`, and `hdensityDd :
(1/(17·(Dd kf)⁴))·N ≤ |X''.image f|`, plus `Mid167Hyp`.
Sub192 `hp1_prime169_from_init_weak` replaces `Mid167Hyp` by
`InitMid167Weak186`; Sub196 `hp1_prime169_from_first_or_weak196`
replaces that by the precise disjunction `InitFirstOrWeak196`
(verbatim from Sub196, used here as the single named hypothesis).
For produced tuples `Dr = Dd kf` in the Plünnecke conversion
(`hdensity_produced193`, Sub193: `N ≤ 8|2•Xp-2•Xp|+1` and
`|2•Xp-2•Xp| ≤ (Dd kf)⁴|Xp|` give the real `N` bound at `Dr = Dd kf`,
then `embedding_package_of_Nle_real` gives `hdensityDd`); `hk88`/`hk2`
come from `ThresholdData.hkbig` (`115200·C₁² ≤ kf`, `C₁ ≥ 2^36`).

## Resolution of `hBnd` (task step 2, honestly)

* (a) `diam X'' ≤ 2N` does **not** follow from the package/diffset
  size: `|2•Xp-2•Xp|` does not control diameter (e.g. an AP with step
  `M` and length `L` has `|2•Xp-2•Xp| = O(L)`, `N = Θ(L)`, but
  `diam = Θ(LM)`; the card argument `|Xp| ≤ diam+1` faces the wrong
  way). No argument from the produced exports available here proves
  `diam Xp ≤ 2N`, and we do not claim one.
* (b) Prime-by-diameter transfer alone is insufficient: Sub193's
  `midRepSum44_transfer_prime_diam193` needs only `|x-y| < p` and
  `|(x+y)-2z| < p`, so `p > 2·diam` works for transfer, but
  `hp1_prime169_from_first_or_weak196` also needs the density floor
  `|T|/p ≥ 1/(34·(Mdbl kf)⁴)` at that same `p`. From
  `hdensityDd` (`|T| ≥ N/(17·(Dd kf)⁴)`) this floor at `p` requires
  `p ≤ 32N`; for `diam ≫ N` it fails. (The `8·exp(363kf)` denominator
  in `hp1_166_of_prime` is indeed `p`-independent, but the floor
  hypothesis of the prime lemma is not.)
* Salvage used here (prime modulus at the *diffset* scale, not the
  diameter scale): choose a prime `P ∈ (4|2•X''-2•X''|, 8|2•X''-2•X''|]`
  and apply Sub26's `exists_subset_isAddFreimanIso_zmod` at `P`
  (internally dilation mod a prime `q > 2·diam`) to get
  `X''' ⊆ X''`, `|X''|/2 ≤ |X'''|`, and a Freiman iso `g` into
  `ZMod P`. Density in `P` is controlled by Plünnecke:
  `P ≤ 8·(2·Dd kf)⁴|X''| = 128·(Dd kf)⁴|X''|`, so
  `|X'''|/P ≥ 1/(256·(Dd kf)⁴) ≥ 1/(34·(Mdbl kf)⁴)`, and
  `|X'''|/P ≤ 1/2` from `P > 4|2•X''-2•X''| ≥ 4|X''|`.
  Integer triple counts are monotone (`triples_mono209`), and
  `midRepSum44` of both Freiman images equals the integer triple
  count (`midRepSum44_image_freiman_166`), so the bound at `X'''`
  transfers up to `X''`; the halving loss `|X'''| ≥ |X''|/2`
  (factor 4 in the square) is absorbed by strengthening the prime
  lemma's budget from `363k` to `363k-2` (`budget149_ineq209minus2`:
  the Sub149 proof's second term is `≤ 181k`, not `182k`, since its
  coefficient divided by `2^88` is `≤ 181` by a wide margin; total
  `≤ 362k ≤ 363k-2`), giving denominator `8·exp(363kf-2)` at `X'''`,
  and `exp 2 ≥ 4` converts this to the exact target
  `|X''.image f|²/(8·exp(363kf)) ≤ midRepSum44 (X''.image f)`.

## Assembly (task step 3)

`hp1_prod209` below: exactly the `CountingInputProd208` (Sub208)
antecedents (ThresholdData + threshold, ssv87 exports, embedding
exports incl. both nat bounds and the real Plünnecke bound), plus
`InitFirstOrWeak196` (Sub196, verbatim) as the only extra named
hypothesis (`hk88`/`hk2` derived from `ThresholdData.hkbig`).
`hP1prod209` is the same statement from the packaged
`ProducedTuple209`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open scoped Pointwise

namespace Erdos787Analytic.Sub209Hp1Prod

/-! ## Budget sharpened by 2 (copy of Sub149 `budget149_ineq`) -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- **`budget149_ineq209minus2`**: `C·(log(2/α))⁴ ≤ 363k - 2` under
exactly `Sub149SectorIteration.budget149_ineq`'s hypotheses. Proof
verbatim from `budget149_ineq` (MidpointCount:23115-23242) except the
final term bound: the second term's coefficient over `D = 2^88` is
`≤ 181` (in fact `< 1`), so the total is `≤ 181k + 181k = 362k ≤
363k - 2` (using `2 ≤ k`). -/
theorem budget149_ineq209minus2 {k α Mdbl C : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α) (hαle : α ≤ 1 / 2) (hα : α ≥ 1 / (34 * Mdbl ^ 4))
    (hC0 : 0 ≤ C) (hC : C ≤ 1400000000) :
    C * (Real.log (2 / α)) ^ 4 ≤ 363 * k - 2 := by
  set D : ℝ := (2 : ℝ) ^ 88 with hDdef
  have hDpos : (0 : ℝ) < D := by rw [hDdef]; positivity
  have hMpos : (0 : ℝ) < Mdbl := lt_of_lt_of_le zero_lt_one hMdbl1
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by norm_num) hk2
  have hL60 : (60 : ℝ) ≤ Real.log k := by
    have h := Real.log_le_log hDpos hk88
    rw [hDdef, Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hLnn : (0 : ℝ) ≤ Real.log k := by linarith
  have h2αle : (2 : ℝ) / α ≤ 68 * Mdbl ^ 4 := by
    have hdenpos : (0 : ℝ) < 34 * Mdbl ^ 4 := by positivity
    have hmult : (68 * Mdbl ^ 4) * (1 / (34 * Mdbl ^ 4))
        ≤ (68 * Mdbl ^ 4) * α :=
      mul_le_mul_of_nonneg_left hα (by positivity)
    have heq : (68 * Mdbl ^ 4) * (1 / (34 * Mdbl ^ 4)) = 2 := by
      field_simp
      norm_num
    rw [div_le_iff₀ hαpos]
    linarith [hmult, heq.le]
  have hlog68 : Real.log (68 : ℝ) ≤ 5 := by
    have h := Real.log_le_log (show (0 : ℝ) < 68 by norm_num)
      (show (68 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hlog68M : Real.log (68 * Mdbl ^ 4)
      = Real.log 68 + 4 * Real.log Mdbl := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hMpos.ne'), Real.log_pow]
    push_cast
    ring
  have hαU : Real.log (2 / α) ≤ 1050 * Real.log k := by
    have hle : Real.log (2 / α)
        ≤ Real.log 68 + 4 * Real.log Mdbl :=
      le_trans (Real.log_le_log (div_pos (by norm_num) hαpos) h2αle)
        (le_of_eq hlog68M)
    linarith [hle, hlog68, hlogMdbl, hL60]
  have hℓnn : (0 : ℝ) ≤ Real.log (2 / α) := by
    apply Real.log_nonneg
    rw [one_le_div hαpos]; linarith [hαle]
  set x : ℝ := k / D with hxdef
  set t : ℝ := x ^ ((1 : ℝ) / 4) with htdef
  have hxpos : (0 : ℝ) < x := div_pos hkpos hDpos
  have hxge1 : (1 : ℝ) ≤ x := by
    rw [hxdef]
    exact (one_le_div hDpos).mpr hk88
  have htpos : (0 : ℝ) < t := Real.rpow_pos_of_pos hxpos _
  have htnn : (0 : ℝ) ≤ t := htpos.le
  have ht4 : t ^ 4 = x := by
    have h := Real.rpow_inv_natCast_pow (x := x) (n := 4) hxpos.le (by norm_num)
    rw [htdef]
    simpa using h
  have hlogx_le : Real.log x ≤ 4 * t := by
    have hlogt_le : Real.log t ≤ t :=
      le_trans (Real.log_le_sub_one_of_pos htpos) (by linarith)
    have hlogt_eq : Real.log t = (1 / 4) * Real.log x := by
      rw [htdef, Real.log_rpow hxpos]
    linarith
  have hlogD_le : Real.log D ≤ 61 := by
    rw [hDdef, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hLogk_le : Real.log k ≤ 61 + 4 * t := by
    have hk_eq : k = D * x := by
      rw [hxdef]
      field_simp
    calc Real.log k = Real.log D + Real.log x := by
          rw [hk_eq, Real.log_mul hDpos.ne' hxpos.ne']
      _ ≤ 61 + 4 * t := by linarith [hlogD_le, hlogx_le]
  have h4t : (4 * t) ^ 4 = 256 * x := by
    have e : (4 * t) ^ 4 = 256 * t ^ 4 := by ring
    rw [e, ht4]
  have hpow4 : (Real.log k) ^ 4 ≤ (512 / 343) * (61 : ℝ) ^ 4 + 512 * 256 * x := by
    have h1 : (Real.log k) ^ 4 ≤ (61 + 4 * t) ^ 4 :=
      pow_le_pow_left₀ hLnn hLogk_le 4
    have h2 := Sub149SectorIteration.pow4_add_le149 (a := (61 : ℝ)) (b := 4 * t) (by norm_num)
      (by linarith [htnn])
    rw [h4t] at h2
    linarith [h1, h2]
  have hquartC : C * (Real.log (2 / α)) ^ 4
      ≤ (1400000000 : ℝ) * (1050 * Real.log k) ^ 4 := by
    calc C * (Real.log (2 / α)) ^ 4
        ≤ (1400000000 : ℝ) * (Real.log (2 / α)) ^ 4 :=
          mul_le_mul_of_nonneg_right hC (pow_nonneg hℓnn 4)
      _ ≤ (1400000000 : ℝ) * (1050 * Real.log k) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓnn hαU 4) (by norm_num)
  have hbound2 : (1400000000 : ℝ) * (1050 * Real.log k) ^ 4
      ≤ ((1400000000 : ℝ) * (1050 : ℝ) ^ 4)
        * ((512 / 343) * (61 : ℝ) ^ 4 + 512 * 256 * x) := by
    calc (1400000000 : ℝ) * (1050 * Real.log k) ^ 4
        = ((1400000000 : ℝ) * (1050 : ℝ) ^ 4) * (Real.log k) ^ 4 := by ring
      _ ≤ ((1400000000 : ℝ) * (1050 : ℝ) ^ 4)
          * ((512 / 343) * (61 : ℝ) ^ 4 + 512 * 256 * x) :=
          mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hfinal : ((1400000000 : ℝ) * (1050 : ℝ) ^ 4)
        * ((512 / 343) * (61 : ℝ) ^ 4 + 512 * 256 * x)
      ≤ 363 * k - 2 := by
    have heq : ((1400000000 : ℝ) * (1050 : ℝ) ^ 4)
          * ((512 / 343) * (61 : ℝ) ^ 4 + 512 * 256 * x)
        = ((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * (512 / 343) * (61 : ℝ) ^ 4)
          + (((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * 512 * 256) / D) * k := by
      rw [hxdef]
      ring
    rw [heq]
    have hterm1 : ((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * (512 / 343) * (61 : ℝ) ^ 4)
        ≤ 181 * k := by
      have hnum : ((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * (512 / 343) * (61 : ℝ) ^ 4)
          ≤ 181 * D := by
        rw [hDdef]
        norm_num
      exact le_trans hnum (mul_le_mul_of_nonneg_left hk88 (by norm_num))
    have hterm2 : (((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * 512 * 256) / D) * k
        ≤ 181 * k := by
      have hcoeff : ((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * 512 * 256) / D ≤ 181 := by
        rw [div_le_iff₀ hDpos, hDdef]
        norm_num
      exact mul_le_mul_of_nonneg_right hcoeff hkpos.le
    calc ((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * (512 / 343) * (61 : ℝ) ^ 4)
          + (((1400000000 : ℝ) * (1050 : ℝ) ^ 4 * 512 * 256) / D) * k
        ≤ 181 * k + 181 * k := add_le_add hterm1 hterm2
      _ = 362 * k := by ring
      _ ≤ 363 * k - 2 := by linarith [hk2]
  exact le_trans hquartC (le_trans hbound2 hfinal)

/-- Strong budget, weak denominator, sharpened (`budget161_strong_weak209`):
copy of Sub196 `budget161_strong_weak196` with conclusion
`E162 ℓ + (2000(ℓ+1)² + ℓ + 75ℓ²) ≤ 363k - 2`. -/
theorem budget161_strong_weak209 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    Erdos787Analytic.Sub168Iteration162.E162 (Real.log (2 / α0))
      + (2000 * (Real.log (2 / α0) + 1) ^ 2 + Real.log (2 / α0)
        + 75 * (Real.log (2 / α0)) ^ 2) ≤ 363 * k - 2 := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hℓ4ge1 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hℓle4 : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hEle : Erdos787Analytic.Sub168Iteration162.E162 ℓ
      ≤ 134400006 * ℓ ^ 4 := by
    rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
    unfold Erdos787Analytic.Sub161HstepDischarge.E161
      Erdos787Analytic.Sub161HstepDischarge.Loss161
    nlinarith [hpow4, hℓ4ge1, hℓle4]
  have hInitLe : 2000 * (ℓ + 1) ^ 2 + ℓ + 75 * ℓ ^ 2 ≤ 8076 * ℓ ^ 4 := by
    have hsq : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 4 := by
      have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
      have h2 : ℓ ^ 2 ≤ ℓ ^ 4 :=
        pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
      nlinarith [h1, h2]
    have hℓ2le4 : ℓ ^ 2 ≤ ℓ ^ 4 :=
      pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
    nlinarith [hsq, hℓle4, hℓ2le4]
  have hsum : Erdos787Analytic.Sub168Iteration162.E162 ℓ
        + (2000 * (ℓ + 1) ^ 2 + ℓ + 75 * ℓ ^ 2)
      ≤ 134408082 * ℓ ^ 4 := by linarith [hEle, hInitLe]
  refine le_trans hsum ?_
  exact budget149_ineq209minus2
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

/-- `budget162` sharpened (`budget162_209`):
`E162 (log(2/α₀)) ≤ 363k - 2` (copy of Sub161 `budget161`). -/
theorem budget162_209 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    Erdos787Analytic.Sub168Iteration162.E162 (Real.log (2 / α0))
      ≤ 363 * k - 2 := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hℓ4ge1 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hℓle : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hEle : Erdos787Analytic.Sub161HstepDischarge.E161 ℓ
      ≤ 134400006 * ℓ ^ 4 := by
    unfold Erdos787Analytic.Sub161HstepDischarge.E161
      Erdos787Analytic.Sub161HstepDischarge.Loss161
    nlinarith [hpow4, hℓ4ge1, hℓle]
  have h161 : Erdos787Analytic.Sub161HstepDischarge.E161 ℓ ≤ 363 * k - 2 :=
    le_trans hEle (budget149_ineq209minus2
      hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num))
  exact h161

/-! ## Strengthened prime lemma (copy of Sub196, budget `-2`) -/

set_option maxHeartbeats 1600000 in
/-- **`hp1_prime209minus2`**: Sub196's
`hp1_prime169_from_first_or_weak196` proof verbatim except the budget
is `363·kf - 2` (`budget162_209` / `budget161_strong_weak209`), so the
conclusion denominator is `8·exp(363·kf - 2)` instead of
`8·exp(363·kf)`. Diagonal threshold and the first-form conversion
(`hp1_first_363k_166` at real `k = kf - 2/363`) adjusted accordingly;
all other steps identical. -/
theorem hp1_prime209minus2 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hFW : InitFirstOrWeak196) {T : Finset (ZMod p)} (hTne : T.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (p : ℝ)) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2))
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos hTposR hpposR
  by_cases hdiag : (T.card : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ) - 2)
  · have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T
    have hd := Sub166AssemblyScale.hp1_diag_166
      (K := 8 * Real.exp (363 * (kf : ℝ) - 2)) (by positivity) hdiag
    rwa [hcast]
  · push_neg at hdiag
    have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
      Sub69MdblBound.one_le_Mdbl (by omega)
    have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
        ≤ 250 * Real.log (kf : ℝ) + 700 :=
      Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
    have hcardle : (T.card : ℝ) ≤ (p : ℝ) := by
      have h := Finset.card_le_univ T
      rw [ZMod.card p] at h
      exact_mod_cast h
    have hexpge1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ) - 2) :=
      Real.one_le_exp (by linarith [hk2R])
    have hTgt8 : (8 : ℝ) < (T.card : ℝ) :=
      lt_of_le_of_lt (by linarith [hexpge1]) hdiag
    have hpgt2 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by linarith) hcardle
    have hpne2 : p ≠ 2 := by
      have h2p : (2 : ℕ) < p := by exact_mod_cast hpgt2
      omega
    have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
    obtain ⟨Γ0, z0, hΓdis, hspec, hmax, hΓ0le, hAlign160, hβinit,
      hαinit, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169 (p := p) (Γ0 := Γ0) (z0 := z0)
    have hAlign8 := Sub159AlignedTrichotomy.alignInv_mono_dev159
      (by norm_num : (1 / 42 : ℝ) ≤ 1 / 8) hAlign42
    have hiter := Sub168Iteration162.iteration162 hpodd hΓdis hTne hα0le
      hΓ0le (by norm_num : (0 : ℝ) ≤ 1 / 42) (le_refl _)
      hAlign42 hTinitB hTinitT0 hTinitne hβinit hInitFloor
    have hEbudget := budget162_209 hk88 hk2R hMdbl1 hlogMdbl
      hαpos hαfloor hα0le
    have hEbudget' : Erdos787Analytic.Sub168Iteration162.E162
          (Sub160AlignedIteration.ℓ160 T)
        ≤ 363 * ((kf : ℝ) - 2 / 363) := by
      have heq : (363 : ℝ) * ((kf : ℝ) - 2 / 363) = 363 * (kf : ℝ) - 2 := by ring
      rw [heq]
      exact hEbudget
    have hfirst_conv : (T.card : ℝ) ^ 2
          * Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
            (Sub160AlignedIteration.ℓ160 T))) / 8 ≤ ((P40 T : ℕ) : ℝ) →
        (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2))
          ≤ ((P40 T : ℕ) : ℝ) := by
      intro hfirst
      have h1 := Sub166AssemblyScale.hp1_first_363k_166
        (k := (kf : ℝ) - 2 / 363) hfirst hEbudget'
      have heq : (363 : ℝ) * ((kf : ℝ) - 2 / 363) = 363 * (kf : ℝ) - 2 := by ring
      rwa [heq] at h1
    rcases hiter with hfirst | _hsecond
    · exact hfirst_conv hfirst
    · obtain hfirst2 | hMid := hFW Γ0 z0 T hpodd hTne hα0le hΓdis hspec hmax
        hΓ0le hAlign160 hAlign8 hβinit hαinit hInitFloor hTinitB hTinitT0
        hTinitne
      · exact hfirst_conv hfirst2
      · have hPmono : ((P40 (T ∩ (bohrSet Γ0
              (Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)
            ≤ ((P40 T : ℕ) : ℝ) := by
          exact_mod_cast P40_mono hTinitT0
        have hℓ1 : (1 : ℝ) ≤ Sub160AlignedIteration.ℓ160 T :=
          Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
            hαpos hα0le
        have hDpos192 : (0 : ℝ) < Dalt196 Γ0.card := Dalt196_pos Γ0.card
        have hlogDalt8 : Real.log (Dalt196 Γ0.card / 8)
            ≤ 75 * (Sub160AlignedIteration.ℓ160 T) ^ 2 := by
          have hle1 : Real.log (Dalt196 Γ0.card / 8)
              ≤ Real.log (Dalt196 Γ0.card) :=
            Real.log_le_log (div_pos hDpos192 (by norm_num)) (by linarith [hDpos192])
          have hle2 := log_Dalt196_le hℓ1 hΓ0le
          linarith [hle1, hle2]
        have hXle : 2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
              + Sub160AlignedIteration.ℓ160 T
              + Real.log (Dalt196 Γ0.card / 8) ≤ 363 * (kf : ℝ) - 2 := by
          have hstrong := budget161_strong_weak209 hk88 hk2R hMdbl1 hlogMdbl
            hαpos hαfloor hα0le
          have hEnn : (0 : ℝ) ≤ Erdos787Analytic.Sub168Iteration162.E162
              (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) := by
            rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
            unfold Erdos787Analytic.Sub161HstepDischarge.E161
              Erdos787Analytic.Sub161HstepDischarge.Loss161
            have hlog1 : (1 : ℝ)
                ≤ Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := hℓ1
            have hnn : (0 : ℝ)
                ≤ (Real.log (2 / ((T.card : ℝ) / (p : ℝ))) + 1) ^ 4 := by
              positivity
            linarith [hnn, hlog1]
          have hterm : Real.log (Dalt196 Γ0.card / 8)
              ≤ 75 * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 2 := by
            have hℓeq2 : Sub160AlignedIteration.ℓ160 T
                = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
            rw [← hℓeq2]
            exact hlogDalt8
          have hℓeq : Sub160AlignedIteration.ℓ160 T
              = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
          rw [hℓeq]
          linarith [hstrong, hEnn, hterm]
        have hαexp : Real.exp (-(Sub160AlignedIteration.ℓ160 T))
            ≤ (T.card : ℝ) / (p : ℝ) := by
          have hℓdef : Sub160AlignedIteration.ℓ160 T
              = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
          have hexpℓ : Real.exp (Sub160AlignedIteration.ℓ160 T)
              = 2 / ((T.card : ℝ) / (p : ℝ)) := by
            rw [hℓdef]
            exact Real.exp_log (div_pos (by norm_num) hαpos)
          have hhalf : ((T.card : ℝ) / (p : ℝ)) / 2
              = Real.exp (-(Sub160AlignedIteration.ℓ160 T)) := by
            rw [Real.exp_neg, hexpℓ, inv_div]
          linarith [(Real.exp_pos (-(Sub160AlignedIteration.ℓ160 T))).le]
        have hA2 : (T.card : ℝ) ^ 2
              * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hInitFloor 2
          have e : Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
              = (Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))) ^ 2 := by
            rw [pow_two (Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))),
              ← Real.exp_add]
            congr 1
            ring
          rw [e, ← mul_pow]
          exact hsq
        have hgeom : (T.card : ℝ) ^ 2
              * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
              * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
            ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)) := by
          calc (T.card : ℝ) ^ 2
                * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
                * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
              ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) ^ 2
                * ((T.card : ℝ) / (p : ℝ)) :=
                mul_le_mul hA2 hαexp (Real.exp_pos _).le
                  (pow_nonneg (Nat.cast_nonneg _) 2)
            _ ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) ^ 2
                * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)
                  / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                    (fun b => z0 + b)).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hβinit (pow_nonneg (Nat.cast_nonneg _) 2)
        have hDeq : (Dalt196 Γ0.card / 8)
            = Real.exp (Real.log (Dalt196 Γ0.card / 8)) :=
          (Real.exp_log (div_pos hDpos192 (by norm_num))).symm
        have hβnn : (0 : ℝ) ≤ ((T ∩ (bohrSet Γ0
              (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
            / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) :=
          le_trans hαpos.le hβinit
        have hexp363ge : Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
              + Sub160AlignedIteration.ℓ160 T
              + Real.log (Dalt196 Γ0.card / 8))
            ≤ Real.exp (363 * (kf : ℝ) - 2) := Real.exp_le_exp.mpr hXle
        have hinner : (T.card : ℝ) ^ 2 * (Dalt196 Γ0.card / 8)
            ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)))
              * Real.exp (363 * (kf : ℝ) - 2) := by
          have eexp : Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
              * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
              * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                + Sub160AlignedIteration.ℓ160 T
                + Real.log (Dalt196 Γ0.card / 8))
              = Real.exp (Real.log (Dalt196 Γ0.card / 8)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc (T.card : ℝ) ^ 2 * (Dalt196 Γ0.card / 8)
              = ((T.card : ℝ) ^ 2
                  * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
                  * Real.exp (-(Sub160AlignedIteration.ℓ160 T)))
                * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                  + Sub160AlignedIteration.ℓ160 T
                  + Real.log (Dalt196 Γ0.card / 8)) := by
                conv_lhs => rw [hDeq]
                rw [← eexp]; ring
            _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                      (fun b => z0 + b)).card : ℝ) ^ 2
                  * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                    (fun b => z0 + b)).card : ℝ)
                    / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                      (fun b => z0 + b)).card : ℝ)))
                * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                  + Sub160AlignedIteration.ℓ160 T
                  + Real.log (Dalt196 Γ0.card / 8)) :=
                mul_le_mul_of_nonneg_right hgeom (Real.exp_pos _).le
            _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                      (fun b => z0 + b)).card : ℝ) ^ 2
                  * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                    (fun b => z0 + b)).card : ℝ)
                    / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                      (fun b => z0 + b)).card : ℝ)))
                * Real.exp (363 * (kf : ℝ) - 2) :=
                mul_le_mul_of_nonneg_left hexp363ge
                  (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) hβnn)
        refine le_trans ?_ (le_trans hMid hPmono)
        rw [div_le_div_iff₀ (by positivity) (Dalt196_pos Γ0.card)]
        calc (T.card : ℝ) ^ 2 * Dalt196 Γ0.card
            = 8 * ((T.card : ℝ) ^ 2 * (Dalt196 Γ0.card / 8)) := by ring
          _ ≤ 8 * ((((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) ^ 2
                * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)
                  / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                    (fun b => z0 + b)).card : ℝ)))
              * Real.exp (363 * (kf : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_left hinner (by norm_num)
          _ = (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ) ^ 2
                * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)
                  / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                    (fun b => z0 + b)).card : ℝ)))
              * (8 * Real.exp (363 * (kf : ℝ) - 2)) := by ring

/-! ## Integer triple-count monotonicity and diffset cardinal -/

/-- Integer triple count is monotone under subsets. -/
theorem triples_mono209 {A B : Finset ℤ} (hBA : B ⊆ A) :
    (∑ z ∈ B, (((B ×ˢ B).filter (fun p => p.1 + p.2 = z + z)).card : ℝ))
      ≤ ∑ z ∈ A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
  calc (∑ z ∈ B, (((B ×ˢ B).filter (fun p => p.1 + p.2 = z + z)).card : ℝ))
      ≤ ∑ z ∈ B, (((A ×ˢ A).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro z _hz
        have hsub : (B ×ˢ B).filter (fun p => p.1 + p.2 = z + z)
            ⊆ (A ×ˢ A).filter (fun p => p.1 + p.2 = z + z) := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          rw [Finset.mem_product] at hp ⊢
          exact ⟨⟨hBA hp.1.1, hBA hp.1.2⟩, hp.2⟩
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ z ∈ A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = z + z)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hBA
          (fun z _hz _hzA => Nat.cast_nonneg _)

/-- `|X''| ≤ |2•X'' - 2•X''|` (fix `a₀`, inject `a ↦ 2a - 2a₀`). -/
theorem card_le_card_two_nsmul_sub209 {X'' : Finset ℤ} (hX''ne : X''.Nonempty) :
    X''.card ≤ (2 • X'' - 2 • X'').card := by
  obtain ⟨a0, ha0⟩ := hX''ne
  have hsub : X''.image (fun a => (a + a) - (a0 + a0)) ⊆ 2 • X'' - 2 • X'' := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact Sub26FreimanEmb.sub_mem_two_nsmul_sub_two_nsmul ha ha ha0 ha0
  have hinj : Set.InjOn (fun a => (a + a) - (a0 + a0)) (↑X'' : Set ℤ) := by
    intro a _ha b _hb hab
    simp only at hab
    linarith
  have hcard : (X''.image (fun a => (a + a) - (a0 + a0))).card = X''.card :=
    Finset.card_image_of_injOn hinj
  calc X''.card = (X''.image (fun a => (a + a) - (a0 + a0))).card := hcard.symm
    _ ≤ (2 • X'' - 2 • X'').card := Finset.card_le_card hsub

/-! ## Produced tuple and the assembled hP1 -/

/-- **Produced tuple (`ProducedTuple209`).** The `CountingInputProd208`
antecedents (Sub208:52-73) packaged: `ThresholdData` + threshold,
ssv87 exports (`Y0 ⊆ Y`, `Y0` diagonal, `Xp ⊆ Y0 ∩ X`, doubling,
`Xp` diagonal, nonempty, threshold export), embedding exports
(`X'' ⊆ Xp`, halving, Freiman iso, both nat bounds, real Plünnecke
bound, `Odd N`). -/
def ProducedTuple209 {kf N : ℕ} [NeZero N]
    (X Y Y0 Xp X'' : Finset ℤ) (d : ℕ) (f : ℤ → ZMod N) : Prop :=
  Sub39FinalAssembly.ThresholdData kf X Y d ∧
  oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) ∧
  Y0 ⊆ Y ∧
  (∀ y ∈ Y0, y + y ∉ Y) ∧
  Xp ⊆ Y0 ∩ X ∧
  ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) ∧
  (∀ a ∈ Xp, a + a ∉ Y) ∧
  Xp.Nonempty ∧
  oneThirteenthThreshold (1 / 1024) kf
    ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
      * (Xp.card : ℝ) ∧
  X'' ⊆ Xp ∧
  ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
  IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
  4 * (2 • Xp - 2 • Xp).card < N ∧
  N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
  ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) ∧
  Odd N

set_option maxRecDepth 10000 in
/-- **`hp1_prod209`**: hP1 at a produced tuple, assuming only
`InitFirstOrWeak196` beyond the `CountingInputProd208` antecedents
(`hk88`/`hk2` derived from `ThresholdData.hkbig`; `hdensityDd` and the
real `N` bound are not needed, density at the prime modulus `P` is
proved directly via Plünnecke at `X''`). No `hBnd`, no diameter bound. -/
theorem hp1_prod209 {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hFW : InitFirstOrWeak196)
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d)
    (hthrX : oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ))
    (hY0Y : Y0 ⊆ Y) (hY0diag : ∀ y ∈ Y0, y + y ∉ Y)
    (hXpsub : Xp ⊆ Y0 ∩ X)
    (hdouble : ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXpdiag : ∀ a ∈ Xp, a + a ∉ Y) (hXpne : Xp.Nonempty)
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNgt : 4 * (2 • Xp - 2 • Xp).card < N)
    (hNle : N ≤ 8 * (2 • Xp - 2 • Xp).card + 1)
    (hNbound : (N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1)
    (hNodd : Odd N) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  -- Scale hyps from `ThresholdData.hkbig`.
  obtain ⟨_hkpos, _hXY, _h0Y, _hV, _hYpos, _hno, _hnear, _hdiff, _hdle,
    _hraw, hkbig⟩ := hdata
  have hC1ge : (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
    le_mul_of_one_le_right (pow_nonneg (by norm_num) _)
      (one_le_pow₀ (by norm_num))
  have hC1sq : ((2 : ℝ) ^ 36) ^ 2
      ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hC1ge 2
  have h2pow72 : ((2 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 72 := by
    rw [← pow_mul]
  have hC1sq' : (2 : ℝ) ^ 72
      ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 := by
    rw [← h2pow72]
    exact hC1sq
  have hkbig' : (115200 : ℝ) * (2 : ℝ) ^ 72 ≤ (kf : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hC1sq' (by norm_num)) hkbig
  have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) := by
    have h88lt : (2 : ℝ) ^ 88 < 115200 * (2 : ℝ) ^ 72 := by
      have heq : (2 : ℝ) ^ 88 = 65536 * (2 : ℝ) ^ 72 := by
        rw [show (88 : ℕ) = 16 + 72 by norm_num, pow_add]
        norm_num
      rw [heq]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    linarith [hkbig', h88lt.le]
  have hk2 : 2 ≤ kf := by
    have hC1sq1 : (1 : ℝ) ≤ (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
      one_le_pow₀ (by linarith [hC1ge, show (1 : ℝ) ≤ (2 : ℝ) ^ 36 from one_le_pow₀ (by norm_num)])
    have h115 : (115200 : ℝ) ≤ (kf : ℝ) := by
      calc (115200 : ℝ) = 115200 * 1 := by ring
        _ ≤ 115200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13)) ^ 2 :=
            mul_le_mul_of_nonneg_left hC1sq1 (by norm_num)
        _ ≤ (kf : ℝ) := hkbig
    have h2R : (2 : ℝ) ≤ (kf : ℝ) := by linarith
    exact_mod_cast h2R
  have hk1 : 1 ≤ kf := by omega
  -- Basic positivities.
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := lt_of_lt_of_le (by linarith) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith
  have hmpos : (0 : ℝ) < (X''.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX''ne
  set DP : ℕ := (2 • X'' - 2 • X'').card with hDPdef
  have hDPpos : 0 < DP := by
    obtain ⟨a0, ha0⟩ := hX''ne
    have h0mem : (0 : ℤ) ∈ 2 • X'' - 2 • X'' := by
      have h := Sub26FreimanEmb.sub_mem_two_nsmul_sub_two_nsmul ha0 ha0 ha0 ha0
      simpa using h
    exact Finset.card_pos.mpr ⟨0, h0mem⟩
  -- Prime modulus at the diffset scale.
  obtain ⟨P, hPprime, hPgt, hPle⟩ := Sub166AssemblyScale.prime_exists_166 DP hDPpos
  haveI : Fact P.Prime := ⟨hPprime⟩
  haveI : NeZero P := ⟨hPprime.pos.ne'⟩
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPprime.pos
  have hPodd : Odd P := hPprime.odd_of_ne_two (by omega)
  obtain ⟨X''', hX'''sub, hX'''card, g, hg⟩ :=
    Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod hX''ne hPodd hPgt
  -- `T = X'''.image g` in `ZMod P`.
  set T : Finset (ZMod P) := X'''.image g with hTdef
  have hTcard : T.card = X'''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hg (Set.Subset.refl _)
  have hX'''ne : X'''.Nonempty := by
    have hpos : (0 : ℝ) < (X'''.card : ℝ) := lt_of_lt_of_le (by linarith) hX'''card
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, hTcard]
    exact Finset.card_pos.mpr hX'''ne
  -- Doubling at `X''` with coefficient `2 * Dd kf`.
  have hdoubleX'' : ((X'' + X'').card : ℝ)
      ≤ (2 * Sub69MdblBound.Dd kf) * (X''.card : ℝ) := by
    have hsub : X'' + X'' ⊆ Xp + Xp := Finset.add_subset_add hXsub hXsub
    have hcardle : ((X'' + X'').card : ℝ) ≤ ((Xp + Xp).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hXp_le : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by linarith [hhalf]
    calc ((X'' + X'').card : ℝ) ≤ ((Xp + Xp).card : ℝ) := hcardle
      _ ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) := hdouble
      _ ≤ Sub69MdblBound.Dd kf * (2 * (X''.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXp_le hDdpos.le
      _ = (2 * Sub69MdblBound.Dd kf) * (X''.card : ℝ) := by ring
  have hDPle : (DP : ℝ) ≤ (2 * Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) :=
    card_two_nsmul_sub_two_nsmul_le_real hX''ne hdoubleX''
  have hPleR : (P : ℝ) ≤ 8 * (DP : ℝ) := by exact_mod_cast hPle
  have hPle128 : (P : ℝ) ≤ 128 * (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) := by
    have h16 : (2 * Sub69MdblBound.Dd kf) ^ 4
        = 16 * (Sub69MdblBound.Dd kf) ^ 4 := by ring
    rw [h16] at hDPle
    linarith [mul_le_mul_of_nonneg_left hDPle (show (0 : ℝ) ≤ 8 by norm_num)]
  -- Density: `|T| / P ≤ 1/2`.
  have hm3_le_m : (X'''.card : ℝ) ≤ (X''.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hX'''sub
  have hm_le_DP : (X''.card : ℝ) ≤ (DP : ℝ) := by
    exact_mod_cast card_le_card_two_nsmul_sub209 hX''ne
  have hαle : (T.card : ℝ) / (P : ℝ) ≤ 1 / 2 := by
    rw [hTcard, div_le_iff₀ hPposR]
    have hPgtR : (4 : ℝ) * (DP : ℝ) < (P : ℝ) := by exact_mod_cast hPgt
    have hDPnn : (0 : ℝ) ≤ (DP : ℝ) := by positivity
    linarith [hm3_le_m, hm_le_DP, hDPnn]
  -- Density floor: `1/(34·(Mdbl kf)⁴) ≤ |T| / P`.
  have hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (P : ℝ) := by
    have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [hTcard, hMdblEq, le_div_iff₀ hPposR]
    have hDd4pos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ 4 := pow_pos hDdpos 4
    have hm_le2m3 : (X''.card : ℝ) ≤ 2 * (X'''.card : ℝ) := by linarith [hX'''card]
    have hPle256 : (P : ℝ)
        ≤ 256 * (Sub69MdblBound.Dd kf) ^ 4 * (X'''.card : ℝ) := by
      calc (P : ℝ) ≤ 128 * (Sub69MdblBound.Dd kf) ^ 4 * (X''.card : ℝ) :=
            hPle128
        _ ≤ 128 * (Sub69MdblBound.Dd kf) ^ 4 * (2 * (X'''.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hm_le2m3
            positivity
        _ = 256 * (Sub69MdblBound.Dd kf) ^ 4 * (X'''.card : ℝ) := by ring
    have hstep : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4)) * (P : ℝ)
        ≤ (X'''.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hPle256
        (show (0 : ℝ) ≤ 1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4) by positivity)
      refine le_trans hmul ?_
      have heq : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4))
            * (256 * (Sub69MdblBound.Dd kf) ^ 4 * (X'''.card : ℝ))
          = (256 / 544) * (X'''.card : ℝ) := by
        field_simp
        ring
      rw [heq]
      have hnn : (0 : ℝ) ≤ (X'''.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact hstep
  -- Prime bound at `T`, transferred to integer triple counts.
  have hprime := hp1_prime209minus2 hFW hTne hk88 hk2 hαle hαfloor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  have hTC_T : Sub44Propagation.midRepSum44 T
      = ∑ z ∈ X''', (((X''' ×ˢ X''').filter (fun p => p.1 + p.2 = z + z)).card : ℝ) :=
    Sub166AssemblyScale.midRepSum44_image_freiman_166 hg
  have hTC_S : Sub44Propagation.midRepSum44 (X''.image f)
      = ∑ z ∈ X'', (((X'' ×ˢ X'').filter (fun p => p.1 + p.2 = z + z)).card : ℝ) :=
    Sub166AssemblyScale.midRepSum44_image_freiman_166 hf
  have hTCmono := triples_mono209 hX'''sub
  have hScard : (X''.image f).card = X''.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Set.Subset.refl _)
  -- Numeric conversion: halving loss absorbed by `exp 2 ≥ 4`.
  have hexp2ge4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [heq]
    nlinarith [he1, Real.exp_pos 1]
  have hkey : ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ) - 2)) := by
    rw [hScard, hTcard]
    have hEpos : (0 : ℝ) < Real.exp (363 * (kf : ℝ)) := Real.exp_pos _
    have hexp2pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos _
    have hEdiff : Real.exp (363 * (kf : ℝ) - 2)
        = Real.exp (363 * (kf : ℝ)) / Real.exp 2 := Real.exp_sub _ _
    rw [hEdiff, div_le_div_iff₀ (by positivity : (0 : ℝ)
      < 8 * Real.exp (363 * (kf : ℝ))) (by positivity : (0 : ℝ)
      < 8 * (Real.exp (363 * (kf : ℝ)) / Real.exp 2))]
    have hm2_le : (X''.card : ℝ) ^ 2 / Real.exp 2 ≤ (X'''.card : ℝ) ^ 2 := by
      have h1 : (X''.card : ℝ) ^ 2 ≤ 4 * (X'''.card : ℝ) ^ 2 := by
        have hm_le2m3 : (X''.card : ℝ) ≤ 2 * (X'''.card : ℝ) := by
          linarith [hX'''card]
        have hsq := pow_le_pow_left₀ hmpos.le hm_le2m3 2
        have heq : (2 * (X'''.card : ℝ)) ^ 2 = 4 * (X'''.card : ℝ) ^ 2 := by ring
        rwa [heq] at hsq
      calc (X''.card : ℝ) ^ 2 / Real.exp 2
          ≤ (X''.card : ℝ) ^ 2 / 4 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hexp2ge4
        _ ≤ (X'''.card : ℝ) ^ 2 := by linarith [h1]
    calc (X''.card : ℝ) ^ 2 * (8 * (Real.exp (363 * (kf : ℝ)) / Real.exp 2))
        = (8 * Real.exp (363 * (kf : ℝ))) * ((X''.card : ℝ) ^ 2 / Real.exp 2) := by
          field_simp
      _ ≤ (8 * Real.exp (363 * (kf : ℝ))) * (X'''.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hm2_le (by positivity)
      _ = (X'''.card : ℝ) ^ 2 * (8 * Real.exp (363 * (kf : ℝ))) := by ring
  refine le_trans hkey ?_
  rw [hTC_T] at hprime
  rw [hTC_S]
  exact le_trans hprime hTCmono

/-- **`hP1prod209`**: `hp1_prod209` from the packaged
`ProducedTuple209`, assuming `InitFirstOrWeak196`. -/
theorem hP1prod209 {kf : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {d N : ℕ} [NeZero N]
    {f : ℤ → ZMod N}
    (hFW : InitFirstOrWeak196)
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  obtain ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
    hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩ := hprod
  exact hp1_prod209 hFW hdata hthrX hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp hXsub hhalf hf hNgt hNle hNbound hNodd

end Erdos787Analytic.Sub209Hp1Prod

#print axioms Erdos787Analytic.Sub209Hp1Prod.budget149_ineq209minus2
#print axioms Erdos787Analytic.Sub209Hp1Prod.budget161_strong_weak209
#print axioms Erdos787Analytic.Sub209Hp1Prod.budget162_209
#print axioms Erdos787Analytic.Sub209Hp1Prod.hp1_prime209minus2
#print axioms Erdos787Analytic.Sub209Hp1Prod.triples_mono209
#print axioms Erdos787Analytic.Sub209Hp1Prod.card_le_card_two_nsmul_sub209
#print axioms Erdos787Analytic.Sub209Hp1Prod.hp1_prod209
#print axioms Erdos787Analytic.Sub209Hp1Prod.hP1prod209
