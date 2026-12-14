import Erdos787Analytic.Sub233Assembly
import Erdos787Analytic.Sub244KMAudit

/-!
# Sub248: TraceAlt variant of the Sub233 assembly

`CountingInputProd233` (Sub233) with the first conjunct (hp1) proved from
`TraceAlt242` (Sub242) via Sub244 `hp1_prod209_of_TraceAlt244` instead of
from `KMInput233` (Kelley–Meka) via Sub230. The second conjunct remains
`WeightedFibreBound233` (Sub233), unchanged. Final theorems:
`g787_lower_boundTA248 (hTrace : TraceAlt242) (hFibre : WeightedFibreBound233)`
and the real-host form, with the same constant `1/204800`. No Kelley–Meka
input is used. Proofs of `host_bound_posTA248`/`host_bound_realTA248`/
`host_bound_intTA248` are verbatim from Sub233 (`host_bound_pos233` lines
707–751, `host_bound_real233` 836–933, `host_bound_int233` 938–979) with
`countingInputProd233_of` replaced by `countingInputProd233_of_TraceAlt248`
and the KM-budget conjunct of the threshold hypothesis dropped
(`exists_thresholdTA248` projects it away from `exists_threshold233` at
`C230 = 1`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open Erdos787Analytic.Sub233Assembly
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub248AssemblyTA

/-- Counting input from `TraceAlt242` (hp1 via Sub244) and the weighted
fibre bound. Identical to Sub233 `countingInputProd233_of` with
`hp1_prod209_km233` replaced by `hp1_prod209_of_TraceAlt244`. -/
theorem countingInputProd233_of_TraceAlt248
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hFibre : WeightedFibreBound233) {kf : ℕ} :
    CountingInputProd233 kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
  haveI := instN
  refine ⟨Erdos787Analytic.Sub244KMAudit.hp1_prod209_of_TraceAlt244 hTrace
    hdata hthrX hY0Y hY0diag hXpsub hdouble hXpdiag hXpne hthrXp
    hXsub hhalf hf hNgt hNle hNbound hNodd, ?_⟩
  exact hFibre kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble
    hXpdiag hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd

/-- Combined scale threshold without the KM budget: projection of
Sub233 `exists_threshold233` at `C230 = 1`. -/
theorem exists_thresholdTA248 :
    ∃ X0 : ℝ, ∃ kf0 : ℕ, ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x) := by
  obtain ⟨X0, kf0, hX0⟩ :=
    exists_threshold233 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨X0, kf0, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hX0 x hx
  exact ⟨h1, h2, h3⟩

/-- **Positive-host bound (TraceAlt form).** Verbatim
`host_bound_pos233` (Sub233:707–751) with the counting input from
`countingInputProd233_of_TraceAlt248` and no KM budget. -/
theorem host_bound_posTA248
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hFibre : WeightedFibreBound233)
    {X0 : ℝ} {kf0 : ℕ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    (hlogA : X0 ≤ Real.log (A.card : ℝ)) :
    (1 / 3200 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨hx640, hx61, -⟩ :=
    hX0 (Real.log (A.card : ℝ)) hlogA
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A →
      (S.card : ℝ) ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) :=
    fun S hsub hfree => by
      exact_mod_cast Sub200Close.card_le_hostMaxOfHost200 hsub hfree
  have hfloor_le : (1 / 800 : ℝ)
        * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x))
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
    by_contra hlt
    push_neg at hlt
    exact nearAmbient233 (A := A)
      (c := 1 / 800) (Mr := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ))
      hApos hx640 hx61 (by norm_num) (by norm_num) hMbound hlt
      (countingInputProd233_of_TraceAlt248 hTrace hFibre)
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx640
  have hmain := sub3_scaled_lower_bound_of_at_floor
    (c := (1 / 800 : ℝ)) (x := x)
    (M := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) (C := (1 / 1024 : ℝ))
    (by norm_num) hxpos hy hx61.2.1 (by norm_num) (by norm_num) hfloor_le
  have heq : ((1 / 800 : ℝ) / 4) = 1 / 3200 := by norm_num
  rw [heq] at hmain
  exact hmain

/-- **Real-host bound (TraceAlt form).** Verbatim `host_bound_real233`
(Sub233:836–933) with `host_bound_posTA248`. -/
theorem host_bound_realTA248
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hFibre : WeightedFibreBound233)
    {X0 : ℝ} {kf0 : ℕ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℝ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by
  have hX0640k : 640000 ≤ X0 := (hX0 X0 le_rfl).1
  obtain ⟨P, B, _hPpos, hBcard, hBpos, hBeq, hPle, hPcard, hPsize, hAle⟩ :=
    Sub206RationalProj.exists_int_host_transfer_uncond206 A
  -- `n ≥ 3`, hence `|B| ≥ 1`.
  have hnR : (0 : ℝ) < (A.card : ℝ) := by
    by_contra hle
    push_neg at hle
    have hn0 : (A.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hn0] at hlogA
    simp at hlogA
    linarith
  have hn3 : 3 ≤ A.card := by
    have h2 : (2 : ℝ) ≤ Real.log (A.card : ℝ) := by linarith
    have hexp2 : Real.exp 2 ≤ (A.card : ℝ) :=
      (Real.le_log_iff_exp_le hnR).mp h2
    have h3le : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h3R : (3 : ℝ) ≤ (A.card : ℝ) := le_trans h3le hexp2
    exact_mod_cast h3R
  have hmpos : 0 < B.card := by
    rw [hBcard]
    omega
  have hmn : B.card ≤ A.card := by
    rw [hBcard, hPcard]
    exact max_le (Finset.card_le_card (Sub206RationalProj.posPart206_subset A))
      (Finset.card_le_card (Sub206RationalProj.negPart206_subset A))
  have hm3 : (A.card : ℝ) / 3 ≤ (B.card : ℝ) := by
    have hAleR : (A.card : ℝ) ≤ 2 * (B.card : ℝ) + 1 := by
      have h := hAle
      rw [← hBcard] at h
      exact_mod_cast h
    have hm1R : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hmpos
    linarith
  have hlog3le : Real.log 3 ≤ 2 := by
    have h32 : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h32
    rwa [Real.log_exp] at h
  have hlogm_ge : X0 ≤ Real.log (B.card : ℝ) := by
    have hmposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hmpos
    have h1 : Real.log ((A.card : ℝ) / 3) ≤ Real.log (B.card : ℝ) :=
      Real.log_le_log (by positivity) hm3
    rw [Real.log_div hnR.ne' (by norm_num)] at h1
    linarith
  have hposbound := host_bound_posTA248 hTrace hFibre hX0 hBpos hlogm_ge
  have hlogn4 : 4 ≤ Real.log (A.card : ℝ) := by linarith
  have hfratio := f_ratio233 hmpos hmn hm3 hlogn4
  have hFn_nonneg : (0 : ℝ) ≤ (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
      * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 1 ≤ A.card by omega)
    have hlogpos : (0 : ℝ) < Real.log (A.card : ℝ) := by linarith
    have hloglogpos : (0 : ℝ) < Real.log (Real.log (A.card : ℝ)) :=
      Real.log_pos (by linarith)
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hA1) _)
      (Real.rpow_nonneg hloglogpos.le _)
  have hbridgeB : Sub200Close.hostMaxOfHost200 B
      = Sub206RationalProj.hostMaxInt B := rfl
  calc (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ (1 / 12800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) hFn_nonneg
    _ = (1 / 3200 : ℝ) * ((1 / 4 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)) := by ring
    _ ≤ (1 / 3200 : ℝ) * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hfratio
          (show (0 : ℝ) ≤ 1 / 3200 by norm_num)
        have e : (1 / 3200 : ℝ) * (Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)
          = (1 / 3200 : ℝ) * ((Real.log (B.card : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (B.card : ℝ))) ^ (-(22 / 13) : ℝ)) := by ring
        rw [e]
        exact h
    _ ≤ ((Sub200Close.hostMaxOfHost200 B : ℕ) : ℝ) := hposbound
    _ = ((Sub206RationalProj.hostMaxInt B : ℕ) : ℝ) := by rw [hbridgeB]
    _ = ((Sub206RationalProj.hostMaxReal P : ℕ) : ℝ) := by rw [hBeq]
    _ ≤ ((Sub206RationalProj.hostMaxReal A : ℕ) : ℝ) := by exact_mod_cast hPle

/-- **Integer-host bound (TraceAlt form).** Verbatim `host_bound_int233`
(Sub233:938–979) with `host_bound_realTA248`. -/
theorem host_bound_intTA248
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hFibre : WeightedFibreBound233)
    {X0 : ℝ} {kf0 : ℕ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      kf0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℤ} (hlogA : X0 + 2 ≤ Real.log (A.card : ℝ)) :
    (1 / 204800 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  classical
  set AR : Finset ℝ := A.image (fun z : ℤ => (z : ℝ)) with hARdef
  have hcardAR : AR.card = A.card :=
    Finset.card_image_of_injective _
      (fun a b h => by exact_mod_cast h)
  have hlogAR : X0 + 2 ≤ Real.log (AR.card : ℝ) := by
    rw [hcardAR]
    exact hlogA
  have hboundR := host_bound_realTA248 hTrace hFibre hX0 (A := AR) hlogAR
  rw [hcardAR] at hboundR
  have hinj : Set.InjOn (fun z : ℤ => (z : ℝ)) (A : Set ℤ) :=
    Set.injOn_of_injective (fun a b h => by exact_mod_cast h)
  have hsum : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      a + b = c ↔ (a : ℝ) + (b : ℝ) = (c : ℝ) := by
    intro a _ b _ c _
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  have hbridge : Sub206RationalProj.hostMaxReal AR
      = Sub200Close.hostMaxOfHost200 A :=
    Sub206RationalProj.hostMaxGen_image_eq hinj hsum
  rw [hbridge] at hboundR
  exact hboundR

/-- **Main theorem (integer minimiser, TraceAlt form).**
`g787_lower_boundTA248 (hTrace : TraceAlt242) (hFibre : WeightedFibreBound233)`:
there is `N0` such that for all `n ≥ N0`,
`(1/204800)·(log n)^{14/13}·(log log n)^{-22/13} ≤ (g787 n : ℝ)`.
No Kelley–Meka input. -/
theorem g787_lower_boundTA248
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hFibre : WeightedFibreBound233) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨X0, kf0, hX0⟩ := exists_thresholdTA248
  refine ⟨⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_intTA248 hTrace hFibre hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  rw [hAhost] at hbound
  exact hbound

/-- **Real minimiser form (TraceAlt form).** Same hypotheses:
`∃ c > 0, ∃ N0, ∀ n ≥ N0, c·(log n)^{14/13}·(log log n)^{-22/13}
≤ (g787Real n : ℝ)` with the explicit `c = 1/204800`. -/
theorem g787Real_lower_boundTA248
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    (hFibre : WeightedFibreBound233) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨X0, kf0, hX0⟩ := exists_thresholdTA248
  refine ⟨1 / 204800, by norm_num, ⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787Real_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_realTA248 hTrace hFibre hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  have hbridge : Sub206RationalProj.hostMaxReal A
      = Sub205Gdef.hostMaxReal A := rfl
  rw [hbridge, hAhost] at hbound
  exact hbound

end Erdos787Analytic.Sub248AssemblyTA

#print axioms Erdos787Analytic.Sub248AssemblyTA.countingInputProd233_of_TraceAlt248
#print axioms Erdos787Analytic.Sub248AssemblyTA.exists_thresholdTA248
#print axioms Erdos787Analytic.Sub248AssemblyTA.host_bound_posTA248
#print axioms Erdos787Analytic.Sub248AssemblyTA.host_bound_realTA248
#print axioms Erdos787Analytic.Sub248AssemblyTA.host_bound_intTA248
#print axioms Erdos787Analytic.Sub248AssemblyTA.g787_lower_boundTA248
#print axioms Erdos787Analytic.Sub248AssemblyTA.g787Real_lower_boundTA248
