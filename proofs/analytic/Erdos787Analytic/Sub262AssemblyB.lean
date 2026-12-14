import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub248AssemblyTA
import Erdos787Analytic.Sub233Assembly

/-!
# Sub257 (Route B assembly, scratch; to be integrated as Sub262)

Complete conditional assembly on Route B: if `FibreUniformInt255` holds at
every produced tuple (Sub209 `ProducedTuple209`) at all scales
`kf ≥ K0` (some `K0`, enlarged-for in the threshold), then the
`1/204800` lower bound holds for `g787` and for `g787Real`, with **no
other named hypotheses** (no `KMInput233`, no `TraceAlt242`, no
`WeightedFibreBound233`).

## Interface check (verbatim, in-tree)

* Sub255 `countingInput_of_produced_fibreUniform (kf : ℕ) (hu : ∀ {N} [NeZero N]
  {X Y Y0 Xp Xpp} {d} {f}, ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
  FibreUniformInt255 Xpp f (8 * Real.exp (363 * (kf : ℝ)))) :
  Sub233Assembly.CountingInputProd233 kf`.
  Its proof supplies *both* conjuncts of `CountingInputProd233 kf`:
  hp1 via `fibreUniform_supplies_hp1_and_avg`, and the weighted bound
  `∀ r, 1 ≤ r → r < kf → …` (Sub233:478–491) from the `∀ r, 1 ≤ r`
  avg conclusion (the `r < kf` hypothesis is discarded).
* The weighted-bound conjunct of `CountingInputProd233 kf` (Sub233:478–491)
  is *identical* to the conclusion of `WeightedFibreBound233`
  (Sub233:414–449) at that fixed `kf`. Hence `CountingInputProd233` at
  every `kf` would imply `WeightedFibreBound233`, but the assembly kernel
  `nearAmbient233` (Sub233:519–666, via Sub212/Sub214) consumes
  `CountingInputProd233 kf` only at the single host scale
  `kf = ⌊oneThirteenthScale (log |A|)⌋₊`. So no global
  `WeightedFibreBound233` is needed: FibreUniform at that one (host-
  dependent) `kf` suffices, **provided `kf ≥ K0`**. There is no interface
  mismatch and no other remaining named input.

## Threshold form (why `∀ kf ≥ K0`)

`kf = ⌊scale (log |A|)⌋₊` varies with the host `A` (and tends to `∞` with
`|A|`), so FibreUniform is needed at *all sufficiently large* `kf`, i.e.
in the form `∃ K0, ∀ kf ≥ K0, ∀ produced tuples at kf, …`.
`exists_thresholdB257 K0` enlarges the Sub248/Sub233 threshold: for
`x ≥ max (exp 4000) Xsc` (Xsc from `sub61_tendsto_scale`), `640000 ≤ x`
and the `hx61` triple hold by Sub200's explicit witness
(`hx640k_of_exp4000_le200`, `hx61_of_exp4000_le200`), and
`K0 ≤ ⌊scale x⌋₊` by `Nat.le_floor`. The host lemmas then apply Sub255's
counting-input theorem at `kf = ⌊scale (log |A|)⌋₊ ≥ K0`.

Proofs of `host_bound_posB257`/`host_bound_realB257`/`host_bound_intB257`
and of the two final theorems are verbatim from Sub248
(`host_bound_posTA248` :65–107, `host_bound_realTA248` :111–206,
`host_bound_intTA248` :210–249, `g787_lower_boundTA248` :256–275,
`g787Real_lower_boundTA248` :280–301) with
`countingInputProd233_of_TraceAlt248 hTrace hFibre` replaced by
`countingInputProd233_of_fibreUniformB257 hkf hU`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open Erdos787Analytic.Sub233Assembly
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub262AssemblyB

set_option maxRecDepth 8192

/-- Counting input at scale `kf ≥ K0` from FibreUniform at every produced
tuple of scale `≥ K0`: direct wrapper of Sub255
`countingInput_of_produced_fibreUniform`. -/
theorem countingInputProd233_of_fibreUniformB257 {K0 kf : ℕ} (hkf : K0 ≤ kf)
    (hU : ∀ kf : ℕ, K0 ≤ kf → ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    CountingInputProd233 kf := by
  apply Erdos787Analytic.Sub255FibreUniform.countingInput_of_produced_fibreUniform
  intro N inst X Y Y0 Xp Xpp d f hprod
  haveI := inst
  exact hU kf hkf hprod

/-- **Threshold enlarged to a prescribed `K0`.** For `x ≥ X0`:
`640000 ≤ x`, the `hx61` triple, and `K0 ≤ ⌊scale x⌋₊`.
`hx61`/`640000` from Sub200's explicit witness `exp 4000`
(`hx640k_of_exp4000_le200`, `hx61_of_exp4000_le200`);
`K0 ≤ ⌊scale x⌋₊` from `sub61_tendsto_scale`. -/
theorem exists_thresholdB257 (K0 : ℕ) :
    ∃ X0 : ℝ, ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x) := by
  obtain ⟨Xsc, hXsc⟩ := Filter.eventually_atTop.mp
    (Erdos787Analytic.sub61_tendsto_scale.eventually_ge_atTop (K0 : ℝ))
  refine ⟨max (Real.exp 4000) Xsc, fun x hx => ?_⟩
  have hexp : Real.exp 4000 ≤ x := le_trans (le_max_left _ _) hx
  have hsc : (K0 : ℝ) ≤ oneThirteenthScale x :=
    hXsc x (le_trans (le_max_right _ _) hx)
  exact ⟨Sub200Close.hx640k_of_exp4000_le200 hexp,
    Sub200Close.hx61_of_exp4000_le200 hexp, Nat.le_floor hsc⟩

/-- **Positive-host bound (Route B form).** Verbatim `host_bound_posTA248`
(Sub248) with the counting input from FibreUniform at
`kf = ⌊scale (log |A|)⌋₊ ≥ K0`. -/
theorem host_bound_posB257 {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ))))
    {X0 : ℝ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x))
    {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a)
    (hlogA : X0 ≤ Real.log (A.card : ℝ)) :
    (1 / 3200 : ℝ) * (Real.log (A.card : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (A.card : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨hx640, hx61, hkf0le⟩ :=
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
      (countingInputProd233_of_fibreUniformB257 hkf0le hU)
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx640
  have hmain := sub3_scaled_lower_bound_of_at_floor
    (c := (1 / 800 : ℝ)) (x := x)
    (M := ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ)) (C := (1 / 1024 : ℝ))
    (by norm_num) hxpos hy hx61.2.1 (by norm_num) (by norm_num) hfloor_le
  have heq : ((1 / 800 : ℝ) / 4) = 1 / 3200 := by norm_num
  rw [heq] at hmain
  exact hmain

/-- **Real-host bound (Route B form).** Verbatim `host_bound_realTA248`
(Sub248) with `host_bound_posB257`. -/
theorem host_bound_realB257 {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ))))
    {X0 : ℝ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x))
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
  have hposbound := host_bound_posB257 hU hX0 hBpos hlogm_ge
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

/-- **Integer-host bound (Route B form).** Verbatim `host_bound_intTA248`
(Sub248) with `host_bound_realB257`. -/
theorem host_bound_intB257 {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ))))
    {X0 : ℝ}
    (hX0 : ∀ x : ℝ, x ≥ X0 →
      640000 ≤ x ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        ∧ 2 ≤ oneThirteenthScale x
        ∧ 1 ≤ Nat.floor (oneThirteenthScale x)) ∧
      K0 ≤ Nat.floor (oneThirteenthScale x))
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
  have hboundR := host_bound_realB257 hU hX0 (A := AR) hlogAR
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

/-- **Main theorem (integer minimiser, Route B, `K0` form).** The sole
hypothesis is FibreUniform at every produced tuple of scale `≥ K0`. -/
theorem g787_lower_boundB257_of_ge {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨X0, hX0⟩ := exists_thresholdB257 K0
  refine ⟨⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_intB257 hU hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  rw [hAhost] at hbound
  exact hbound

/-- **Main theorem (integer minimiser, Route B, eventual form).** Sole
hypothesis: `∃ K0, ∀ kf ≥ K0, ∀ produced tuples at kf, FibreUniformInt255`. -/
theorem g787_lower_boundB257
    (hU : ∃ K0 : ℕ, ∀ kf : ℕ, K0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨K0, hUK0⟩ := hU
  exact g787_lower_boundB257_of_ge hUK0

/-- **Main theorem (integer minimiser, Route B, all-scales form).** Sole
hypothesis: `∀ kf, ∀ produced tuples at kf, FibreUniformInt255` (`K0 = 0`). -/
theorem g787_lower_boundB257_of_forall
    (hU : ∀ kf : ℕ, ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  g787_lower_boundB257 ⟨0, fun kf _ => hU kf⟩

/-- **Real minimiser form (Route B, `K0` form).** Sole hypothesis:
FibreUniform at every produced tuple of scale `≥ K0`. Explicit
`c = 1/204800`. -/
theorem g787Real_lower_boundB257_of_ge {K0 : ℕ}
    (hU : ∀ kf : ℕ, K0 ≤ kf → ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨X0, hX0⟩ := exists_thresholdB257 K0
  refine ⟨1 / 204800, by norm_num, ⌈Real.exp (X0 + 2)⌉₊, ?_⟩
  intro n hn
  have hlogn : X0 + 2 ≤ Real.log (n : ℝ) :=
    le_log_of_ge_ceil_exp233 hn
  have hmem := Nat.sInf_mem (Sub205Gdef.g787Real_set_nonempty n)
  obtain ⟨A, hAcard, hAhost⟩ := hmem
  have hbound := host_bound_realB257 hU hX0 (A := A) (by
    rw [hAcard]
    exact hlogn)
  rw [hAcard] at hbound
  have hbridge : Sub206RationalProj.hostMaxReal A
      = Sub205Gdef.hostMaxReal A := rfl
  rw [hbridge, hAhost] at hbound
  exact hbound

/-- **Real minimiser form (Route B, eventual form).** Sole hypothesis:
`∃ K0, ∀ kf ≥ K0, ∀ produced tuples at kf, FibreUniformInt255`. -/
theorem g787Real_lower_boundB257
    (hU : ∃ K0 : ℕ, ∀ kf : ℕ, K0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨K0, hUK0⟩ := hU
  exact g787Real_lower_boundB257_of_ge hUK0

/-- **Real minimiser form (Route B, all-scales form).** Sole hypothesis:
`∀ kf, ∀ produced tuples at kf, FibreUniformInt255` (`K0 = 0`). -/
theorem g787Real_lower_boundB257_of_forall
    (hU : ∀ kf : ℕ, ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Erdos787Analytic.Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  g787Real_lower_boundB257 ⟨0, fun kf _ => hU kf⟩

end Erdos787Analytic.Sub262AssemblyB

#print axioms Erdos787Analytic.Sub262AssemblyB.countingInputProd233_of_fibreUniformB257
#print axioms Erdos787Analytic.Sub262AssemblyB.exists_thresholdB257
#print axioms Erdos787Analytic.Sub262AssemblyB.host_bound_posB257
#print axioms Erdos787Analytic.Sub262AssemblyB.host_bound_realB257
#print axioms Erdos787Analytic.Sub262AssemblyB.host_bound_intB257
#print axioms Erdos787Analytic.Sub262AssemblyB.g787_lower_boundB257_of_ge
#print axioms Erdos787Analytic.Sub262AssemblyB.g787_lower_boundB257
#print axioms Erdos787Analytic.Sub262AssemblyB.g787_lower_boundB257_of_forall
#print axioms Erdos787Analytic.Sub262AssemblyB.g787Real_lower_boundB257_of_ge
#print axioms Erdos787Analytic.Sub262AssemblyB.g787Real_lower_boundB257
#print axioms Erdos787Analytic.Sub262AssemblyB.g787Real_lower_boundB257_of_forall
