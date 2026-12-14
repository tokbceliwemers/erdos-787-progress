import Erdos787Analytic.Sub541Pull
import Erdos787Analytic.Sub411ArbitraryBox

/-!
Scratch only: C:\Temp\opencode\sub494_pullstep.lean (+ .md).
Namespace Erdos787Analytic.Sub543Pullstep.
Verify from C:\Users\skaya\Desktop\temp\proofs\analytic:
lake env lean C:\Temp\opencode\sub494_pullstep.lean (retry once).
No sorry. Never edit proofs/.

Discharge of UniformStepPull407 B407 (Sub541Pull:1177) by re-running
Sub411ArbitraryBox.arbitrary_box_step407 (Sub411:230) constant
conversion with the Sub541 pullback steps reduced_step_pull
(Sub541:1004) and rank_one_step_pull (Sub541:1062).  The only point
where Sub411 forgets a map is the slicing step for r >= 2:
Ared = slice.image (dropCoord271 ...).  dropCoord is Freiman2Hom261
on slice (freiman_drop271, as used at Sub411:412) and slice is a
subset of A, so exists_pull_of_freiman_image (Sub541:113) gives an
inverse-choice PullData Ared slice, hence PullData Ared A by
PullData.mono_target; composing with the pullback from the
reduced/rank-one step on Ared (PullData.comp, Sub541:96) gives the
forward injective midpoint-preserving map T -> A required by
UniformStepPull407.  All constant arithmetic is Sub411 verbatim.

Corollaries: iter407_pull (Sub541:1205) and km_dichotomy_pull492
(Sub541:1394) at B407 with no hypothesis, and an unconditional
km_AP_dichotomy_pull492 with thin threshold improved from 4k-2 to
3k-2 via exists_AP_in_dense_box_longside below (same Meshalkin
count as Sub541:475, starts-box factor 4 instead of 2).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub281Km6 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73 Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub324PrimeSmall Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong Erdos787Analytic.Sub347Red810
open Erdos787Analytic.Sub349Ex73Adj Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub404Adjusted403 Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub406Step403
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub412KMFinal
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub369Rank2Red
open Erdos787Analytic.Sub541Pull
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub343D12Uncond
open Erdos787Analytic.Sub348Red273

namespace Erdos787Analytic.Sub543Pullstep

/-- Rank-one pullback step at q = 1 (helper form of Sub411:209,
with Sub541Pull.rank_one_step_pull in place of rank_one_step). -/
theorem rank_one_step_of_eq_one407_pull {q : ℕ} (hq : q = 1)
    {Ns : Fin q → ℕ} {A : Finset (Fin q → ℤ)} {d0 : ℝ}
    (hsub : A ⊆ box261 Ns) (hd0 : 0 ≤ d0)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    (2 : ℝ) ^ (-(62 : ℝ)) * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
      ≤ (midCount261 A : ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin q → ℤ)),
      T ⊆ box261 M ∧ (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ density261 T (box261 M) ∧
      (s : ℝ) ≤ 2 + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
      (2 : ℝ) ^ (-(loss d0 2 + 78)) * (A.card : ℝ) ≤ (T.card : ℝ) ∧
      midCount261 T ≤ midCount261 A ∧ PullData T A φ := by
  subst hq
  exact rank_one_step_pull hsub hd0 hdens

set_option maxHeartbeats 1600000 in
theorem arbitrary_box_step407_pull {r : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} {d0 : ℝ}
    (hd0 : 0 ≤ d0) (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hRmax : ((max 2 r : ℕ) : ℝ) ≤ Rmax272 K63_278 (d0 + 2)) :
    (2 : ℝ) ^ (-(B407 * (d0 + 2) ^ 11)) * density261 A (box261 Ns)
        * (A.card : ℝ) ^ 2 ≤ (midCount261 A : ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ))
      (φ : (Fin s → ℤ) → (Fin r → ℤ)),
      T ⊆ box261 M ∧ (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ density261 T (box261 M) ∧
      ((max 2 s : ℕ) : ℝ)
        ≤ ((max 2 r : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
      (2 : ℝ) ^ (-(B407 * (d0 + 2) ^ 11)) * (A.card : ℝ) ≤ (T.card : ℝ) ∧
      midCount261 T ≤ midCount261 A ∧ PullData T A φ := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith [hd0]
  have hD1 : (1 : ℝ) ≤ D := by linarith [hD2]
  have hD0 : (0 : ℝ) ≤ D := by linarith [hD2]
  have ha1 : (1 : ℝ) ≤ Acoef272 K63_278 := Acoef272_ge_one _
  have ha0 : (0 : ℝ) ≤ Acoef272 K63_278 := le_trans (by norm_num) ha1
  have hb0 : (0 : ℝ) ≤ Lb272 K63_278 := Lb272_nonneg _
  have hLc0 : (0 : ℝ) ≤ localCoeff := by
    rw [localCoeff_eq]; linarith [hb0]
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hD11ge1 : (1 : ℝ) ≤ D ^ 11 := one_le_pow₀ hD1
  have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
  have hD9le10 : D ^ 9 ≤ D ^ 10 := pow_le_pow_right₀ hD1 (by norm_num)
  have h2le_aD9 : (2 : ℝ) ≤ Acoef272 K63_278 * D ^ 9 := by
    calc (2 : ℝ) ≤ D ^ 9 := by
          calc (2 : ℝ) ≤ (512 : ℝ) := by norm_num
            _ = (2 : ℝ) ^ 9 := by norm_num
            _ ≤ D ^ 9 := pow_le_pow_left₀ (by norm_num) hD2 9
      _ ≤ Acoef272 K63_278 * D ^ 9 :=
          le_mul_of_one_le_left (pow_nonneg hD0 9) ha1
  have ht1nn : (0 : ℝ)
      ≤ 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) :=
    mul_nonneg (mul_nonneg (by norm_num) ha0)
      (by have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 41) hb0; linarith [h])
  have ht2nn : (0 : ℝ)
      ≤ Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278 :=
    mul_nonneg (mul_nonneg ha0
      (by have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb0; linarith [h])) hb0
  have ht3nn : (0 : ℝ)
      ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) :=
    mul_nonneg hLc0 (by linarith [hKnn, ha0])
  have hBdef : B407
      = 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
        + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
        + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140 := rfl
  have hB1 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB2 : Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB3 : localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB140le : (140 : ℝ) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB12 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB123 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
      + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB1_140 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) + 140
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB3_140 : localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hB13_140 : 2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
      + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140
      ≤ B407 := by
    rw [hBdef]; linarith [ht1nn, ht2nn, ht3nn]
  have hBnn : (0 : ℝ) ≤ B407 := le_trans (by norm_num) hB140le
  have hHnn : (0 : ℝ) ≤ B407 * D ^ 11 := mul_nonneg hBnn (pow_nonneg hD0 11)
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(B407 * D ^ 11)) :=
    Real.rpow_nonneg (by norm_num) _
  have hXle1 : (2 : ℝ) ^ (-(B407 * D ^ 11)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hHnn)
  have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) := density261_nonneg _ _
  have hμ1 : density261 A (box261 Ns) ≤ 1 := density261_le_one hsub
  have hcoeff_mono : ∀ {E : ℝ}, E ≤ B407 * D ^ 11
      → (2 : ℝ) ^ (-(B407 * D ^ 11)) ≤ (2 : ℝ) ^ (-E) :=
    fun hE => Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hE)
  have hmaxcast : ∀ n : ℕ, ((max 2 n : ℕ) : ℝ) = max (2 : ℝ) (n : ℝ) := by
    intro n; simp [Nat.cast_max]
  have h62le140 : (62 : ℝ) ≤ 140 * D ^ 11 := by
    calc (62 : ℝ) ≤ 140 * 1 := by norm_num
      _ ≤ 140 * D ^ 11 := mul_le_mul_of_nonneg_left hD11ge1 (by norm_num)
  have h78le140 : (78 : ℝ) ≤ 140 * D ^ 11 := by
    calc (78 : ℝ) ≤ 140 * 1 := by norm_num
      _ ≤ 140 * D ^ 11 := mul_le_mul_of_nonneg_left hD11ge1 (by norm_num)
  have h62_le_H : (62 : ℝ) ≤ B407 * D ^ 11 :=
    le_trans h62le140 (mul_le_mul_of_nonneg_right hB140le (pow_nonneg hD0 11))
  have hloss2 : loss d0 2
      ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11 :=
    loss_le407 hd0 (q := 2) (by
      have h := h2le_aD9
      rw [hDdef] at h
      exact_mod_cast h)
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with hr0 | hr1 | hr2
  · -- r = 0: diagonal, |A| ≤ 1.
    subst hr0
    left
    have hcard1 : A.card ≤ 1 := by
      have h := Finset.card_le_card hsub
      rw [card_box261] at h
      simpa using h
    exact diag_le407 (P := (1 : ℝ)) hX0 hμnn (by simpa using hXle1) hμ1
      (Nat.cast_nonneg _) (by exact_mod_cast hcard1)
      (by exact_mod_cast card_le_midCount271 A)
  · -- r = 1: rank_one_step directly.
    subst hr1
    rcases rank_one_step_pull hsub hd0 hdens with hterm
      | ⟨s, M, T, φ, hT, hgain, hrank, hsize, hmid, hpull⟩
    · left
      have hcoeff62 : (2 : ℝ) ^ (-(B407 * D ^ 11)) ≤ (2 : ℝ) ^ (-(62 : ℝ)) :=
        hcoeff_mono h62_le_H
      calc (2 : ℝ) ^ (-(B407 * D ^ 11)) * density261 A (box261 Ns)
            * (A.card : ℝ) ^ 2
          = (2 : ℝ) ^ (-(B407 * D ^ 11))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (-(62 : ℝ))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff62
              (mul_nonneg hμnn (pow_nonneg (Nat.cast_nonneg _) 2))
        _ = (2 : ℝ) ^ (-(62 : ℝ)) * density261 A (box261 Ns)
            * (A.card : ℝ) ^ 2 := by ring
        _ ≤ (midCount261 A : ℝ) := hterm
    · right
      refine ⟨s, M, T, φ, hT, hgain, ?_, ?_, hmid, hpull⟩
      · rw [hmaxcast s, show ((max 2 1 : ℕ) : ℝ) = (2 : ℝ) from by norm_num]
        apply max_le
        · have hKD8 : (0 : ℝ) ≤ (K63_278 : ℝ) * D ^ 8 :=
            mul_nonneg hKnn (pow_nonneg hD0 8)
          linarith [hKD8]
        · exact hrank
      · have hEle : loss d0 2 + 78 ≤ B407 * D ^ 11 := by
          calc loss d0 2 + 78
              ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11
                + 140 * D ^ 11 := add_le_add hloss2 h78le140
            _ = (localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140)
                * D ^ 11 := by ring
            _ ≤ B407 * D ^ 11 :=
                mul_le_mul_of_nonneg_right hB3_140 (pow_nonneg hD0 11)
        calc (2 : ℝ) ^ (-(B407 * D ^ 11)) * (A.card : ℝ)
            ≤ (2 : ℝ) ^ (-(loss d0 2 + 78)) * (A.card : ℝ) :=
              mul_le_mul_of_nonneg_right (hcoeff_mono hEle) (Nat.cast_nonneg _)
          _ ≤ (T.card : ℝ) := hsize
  · -- r ≥ 2: slicing at the original rank r (= max 2 r).
    have hmaxr : max 2 r = r := max_eq_right hr2
    have hRmax_r : (r : ℝ) ≤ Rmax272 K63_278 D := by
      have h := hRmax
      rw [hmaxr] at h
      exact h
    have hRle_a : (r : ℝ) ≤ Acoef272 K63_278 * D ^ 9 := by
      have h := hRmax_r
      unfold Rmax272 at h
      exact h
    have hrpos : 0 < r := by omega
    have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hAne : A.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [density261, hne] at hdens
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
        Real.rpow_pos_of_pos (by norm_num) _
      linarith [hdens, hpos]
    have hNpos : ∀ i, 0 < Ns i := Ns_pos_of_nonempty_subset_box hAne hsub
    obtain ⟨v, slice, -, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
      exists_simultaneous_sliceFix270 hsub hNpos
        (smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    set q : ℕ := Fintype.card
      {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} with hqdef
    set Ared : Finset (Fin q → ℤ) :=
      slice.image (dropCoord271 (delta269 r) (T271Strong273 r) Ns) with hAreddef
    set P : ℝ := ∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
      then (Ns i : ℝ) else 1 with hPdef
    have hfreeDrop : Freiman2Hom261 slice
        (dropCoord271 (delta269 r) (T271Strong273 r) Ns) :=
      freiman_drop271 hslice_fixed
    have hinjDrop : Set.InjOn
        (dropCoord271 (delta269 r) (T271Strong273 r) Ns) slice :=
      injOn_drop271 hslice_fixed
    obtain ⟨φdrop, hφdropPull, _hφdropSpec⟩ :=
      exists_pull_of_freiman_image hfreeDrop
    have hpullDropSlice : PullData Ared slice φdrop := by
      rw [hAreddef]; exact hφdropPull
    have hpullDropA : PullData Ared A φdrop :=
      hpullDropSlice.mono_target hslice_sub
    have hcardAredR : (Ared.card : ℝ) = (slice.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn hinjDrop
    have hAredsub : Ared
        ⊆ box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns) := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact drop_mem_box271 hsub (hslice_sub ha)
    have hfacpos : ∀ i, (0 : ℝ) <
        (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
          then (Ns i : ℝ) else 1) := by
      intro i
      by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
      · rw [if_pos hi]; exact_mod_cast hNpos i
      · rw [if_neg hi]; norm_num
    have hPpos : (0 : ℝ) < P := Finset.prod_pos (fun i _ => hfacpos i)
    have hT1 : (1 : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r :=
      one_le_1024_mul_T271Strong274 hrpos
    have ha0log : (0 : ℝ)
        ≤ Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) :=
      Real.logb_nonneg (by norm_num) hT1
    have hlogP_raw : Real.logb 2 P
        ≤ (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
      rw [hPdef, logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
      calc (∑ i, Real.logb 2
              (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                then (Ns i : ℝ) else 1))
          ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
            · rw [if_pos hi]
              exact logb2_mono271 (by exact_mod_cast hNpos i)
                (ns_le_of_small_gen274 hrpos (mem_smallCoords271.mp hi))
            · rw [if_neg hi, Real.logb_one]; exact ha0log
        _ = (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlargepos : (0 : ℝ)
        < ∏ j, ((Nsred271 (delta269 r) (T271Strong273 r) Ns) j : ℝ) := by
      refine Finset.prod_pos fun j _ => ?_
      show (0 : ℝ) < ((Ns ((largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).1) : ℕ) : ℝ)
      exact_mod_cast hNpos _
    have hμred : density261 A (box261 Ns)
        ≤ density261 Ared
          (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) := by
      unfold density261
      rw [hcardAredR, box_card_cast271 Ns,
        box_card_cast271 (Nsred271 (delta269 r) (T271Strong273 r) Ns),
        prod_split271 (delta269 r) (T271Strong273 r) Ns, ← div_div]
      exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice
    have hAleP : (A.card : ℝ) ≤ P * (Ared.card : ℝ) := by
      rw [hcardAredR]
      have h := (div_le_iff₀ hPpos).mp hcard_slice
      linarith [h]
    have hmidEq : (midCount261 Ared : ℝ) = (midCount261 slice : ℝ) := by
      exact_mod_cast midCount_image_eq271 hfreeDrop
        (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
    have hmidRedLeReal : (midCount261 Ared : ℝ) ≤ (midCount261 A : ℝ) := by
      rw [hmidEq]
      exact_mod_cast midCount261_mono hslice_sub
    have hmidRedLeNat : midCount261 Ared ≤ midCount261 A := by
      exact_mod_cast hmidRedLeReal
    have hdensRed : (2 : ℝ) ^ (-d0)
        ≤ density261 Ared
          (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
      hdens.trans hμred
    have hq_le_r : q ≤ r := by
      rw [hqdef]
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le
          (fun i => i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    have hlogR_le : Real.logb 2 (r : ℝ) ≤ Lb272 K63_278 * D := by
      calc Real.logb 2 (r : ℝ) ≤ Real.logb 2 (Rmax272 K63_278 D) :=
            Real.logb_le_logb_of_le (by norm_num) hrposR hRmax_r
        _ ≤ Lb272 K63_278 * D := logb2_Rmax272_le K63_278 hD1
    have hlog1024_le : Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r)
        ≤ 50 + 41 * (Lb272 K63_278 * D) :=
      log1024_le407 hrpos hr2 hlogR_le
    have hlogP_le_L : Real.logb 2 P
        ≤ Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10 := by
      have hfactor_nn : (0 : ℝ) ≤ 50 + 41 * (Lb272 K63_278 * D) := by
        have h := mul_nonneg hb0 hD0
        linarith [h]
      calc Real.logb 2 P
          ≤ (r : ℝ) * (50 + 41 * (Lb272 K63_278 * D)) :=
            hlogP_raw.trans (mul_le_mul_of_nonneg_left hlog1024_le hrposR.le)
        _ ≤ (Acoef272 K63_278 * D ^ 9) * (50 + 41 * (Lb272 K63_278 * D)) :=
            mul_le_mul hRle_a (le_refl _) hfactor_nn
              (mul_nonneg ha0 (pow_nonneg hD0 9))
        _ = 50 * Acoef272 K63_278 * D ^ 9
            + 41 * Acoef272 K63_278 * Lb272 K63_278 * D ^ 10 := by ring
        _ ≤ 50 * Acoef272 K63_278 * D ^ 10
            + 41 * Acoef272 K63_278 * Lb272 K63_278 * D ^ 10 := by
            have h := mul_le_mul_of_nonneg_left hD9le10
              (show (0 : ℝ) ≤ 50 * Acoef272 K63_278 from
                mul_nonneg (by norm_num) ha0)
            linarith [h]
        _ = Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10 := by ring
    have hLnn : (0 : ℝ)
        ≤ Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10 :=
      mul_nonneg (mul_nonneg ha0
        (by have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 41) hb0; linarith [h]))
        (pow_nonneg hD0 10)
    have h2L_le_term1D : 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
        ≤ (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 := by
      calc 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
          = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 10 := by ring
        _ ≤ (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
            mul_le_mul_of_nonneg_left hD10le11 ht1nn
    have hL_le_term1D : Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
        ≤ (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 := by
      linarith [h2L_le_term1D, hLnn]
    have hL_le_H : Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
        ≤ B407 * D ^ 11 :=
      le_trans hL_le_term1D (mul_le_mul_of_nonneg_right hB1 (pow_nonneg hD0 11))
    have hμrednn : (0 : ℝ) ≤ density261 Ared
        (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
      density261_nonneg _ _
    rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq0 | hq1 | hq2
    · -- q = 0: |Ared| ≤ 1, |A| ≤ P, diagonal.
      left
      have hAredcard1 : Ared.card ≤ 1 := by
        have h := Finset.card_le_card hAredsub
        rw [box_card_eq_one_of_rank_zero407 hq0
          (Nsred271 (delta269 r) (T271Strong273 r) Ns)] at h
        exact h
      have hnP : (A.card : ℝ) ≤ P := by
        calc (A.card : ℝ) ≤ P * (Ared.card : ℝ) := hAleP
          _ ≤ P * 1 :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hAredcard1) hPpos.le
          _ = P := mul_one P
      have hXP : (2 : ℝ) ^ (-(B407 * D ^ 11)) * P ≤ 1 := by
        have h := coeff_one_le407 (P := P) (E := (0 : ℝ))
          (L := Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
          (H := B407 * D ^ 11) hPpos hlogP_le_L (by linarith [hL_le_H, hLnn])
        simpa using h
      exact diag_le407 (P := P) hX0 hμnn hXP hμ1 (Nat.cast_nonneg _) hnP
        (by exact_mod_cast card_le_midCount271 A)
    · -- q = 1: rank_one_step on Ared.
      rcases rank_one_step_of_eq_one407_pull hq1 hAredsub hd0 hdensRed with hterm
        | ⟨s, M, T, φr, hT, hgainr, hrankr, hsize, hmidr, hpullr⟩
      · left
        have hE62 : (62 : ℝ)
            + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
            ≤ B407 * D ^ 11 := by
          calc (62 : ℝ)
                + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
              ≤ 140 * D ^ 11
                + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
              add_le_add h62le140 h2L_le_term1D
            _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) + 140)
                * D ^ 11 := by ring
            _ ≤ B407 * D ^ 11 :=
                mul_le_mul_of_nonneg_right hB1_140 (pow_nonneg hD0 11)
        have hcoeff := coeff_sq_le407 hPpos hlogP_le_L hE62
        exact terminal_transfer407 hX0 hcoeff hμrednn hμred
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAleP hterm hmidRedLeReal
      · right
        refine ⟨s, M, T, φdrop ∘ φr, hT,
          (mul_le_mul_of_nonneg_left hμred (by norm_num)).trans hgainr, ?_, ?_,
          hmidr.trans hmidRedLeNat, PullData.comp hpullr hpullDropA⟩
        · rw [hmaxcast s, hmaxcast r]
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hKD8 : (0 : ℝ) ≤ (K63_278 : ℝ) * D ^ 8 :=
            mul_nonneg hKnn (pow_nonneg hD0 8)
          apply max_le
          · have hmax2r : (2 : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_left _ _
            linarith [hmax2r, hKD8]
          · have hmax2r : (2 : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_left _ _
            have hsr : (s : ℝ) ≤ 2 + (K63_278 : ℝ) * D ^ 8 := hrankr
            linarith [hsr, hmax2r, hKD8]
        · have hE : (loss d0 2 + 78)
              + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
              ≤ B407 * D ^ 11 := by
            calc (loss d0 2 + 78)
                  + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
                ≤ (localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11
                  + 140 * D ^ 11)
                  + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
                add_le_add (add_le_add hloss2 h78le140) hL_le_term1D
              _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
                  + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) + 140)
                  * D ^ 11 := by ring
              _ ≤ B407 * D ^ 11 :=
                  mul_le_mul_of_nonneg_right hB13_140 (pow_nonneg hD0 11)
          have hcoeff := coeff_one_le407 hPpos hlogP_le_L hE
          exact successor_transfer407 hX0 hcoeff (Nat.cast_nonneg _) hAleP hsize
    · -- q ≥ 2: reduced_step on Ared with the original R = r.
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hq_le_a : (q : ℝ) ≤ Acoef272 K63_278 * D ^ 9 :=
        le_trans (by exact_mod_cast hq_le_r) hRle_a
      have hlogq_le : Real.logb 2 (q : ℝ) ≤ Lb272 K63_278 * D :=
        (Real.logb_le_logb_of_le (by norm_num) hqposR
          (by exact_mod_cast hq_le_r)).trans hlogR_le
      have hCpCs := CpCs_le407 (show 1 ≤ q by omega) hq_le_r hlogR_le
      have hlarge_red : ∀ j, T271Strong273 r
          ≤ delta269 r
            * ((Nsred271 (delta269 r) (T271Strong273 r) Ns) j : ℝ) := by
        intro j
        have hiS := (largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).2
        have hTle := not_mem_smallCoords271 hiS
        exact hTle
      have hlossq : loss d0 q
          ≤ localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11 :=
        loss_le407 hd0 hq_le_a
      rcases reduced_step_pull (R := r) hq2 hq_le_r hAredsub hd0 hRmax_r hdensRed
        hlarge_red with hterm
        | ⟨s, M, T, φr, hT, hgainr, hrankr, hsize, hmidr, hpullr⟩
      · left
        have hcoeff_eq : (q : ℝ) ^ (-(Cp272_512 r q * (q : ℝ)))
            = (2 : ℝ) ^ (-(Cp272_512 r q * (q : ℝ)
              * Real.logb 2 (q : ℝ))) := by
          rw [rpow_eq265 hqposR]
        have hexpCp : Cp272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
            ≤ (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
              * D ^ 11 :=
          exp_le407 ha0 hb0 hD1 hD0 hq2 hq_le_a hlogq_le (by linarith [hCpCs.1])
        have hE : Cp272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
            + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
            ≤ B407 * D ^ 11 := by
          calc Cp272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
                + 2 * (Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10)
              ≤ (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
                  * D ^ 11
                + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
              add_le_add hexpCp h2L_le_term1D
            _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
                + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
                * D ^ 11 := by ring
            _ ≤ B407 * D ^ 11 :=
                mul_le_mul_of_nonneg_right hB12 (pow_nonneg hD0 11)
        have hcoeff : (2 : ℝ) ^ (-(B407 * D ^ 11)) * P ^ 2
            ≤ (q : ℝ) ^ (-(Cp272_512 r q * (q : ℝ))) := by
          rw [hcoeff_eq]
          exact coeff_sq_le407 hPpos hlogP_le_L hE
        exact terminal_transfer407 hX0 hcoeff hμrednn hμred
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAleP hterm hmidRedLeReal
      · right
        refine ⟨s, M, T, φdrop ∘ φr, hT,
          (mul_le_mul_of_nonneg_left hμred (by norm_num)).trans hgainr, ?_, ?_,
          hmidr.trans hmidRedLeNat, PullData.comp hpullr hpullDropA⟩
        · rw [hmaxcast s, hmaxcast r]
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hKD8 : (0 : ℝ) ≤ (K63_278 : ℝ) * D ^ 8 :=
            mul_nonneg hKnn (pow_nonneg hD0 8)
          have hqrR : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq_le_r
          have hsqr : (s : ℝ) ≤ (r : ℝ) + (K63_278 : ℝ) * D ^ 8 := by
            have hs1 : (s : ℝ) ≤ (q : ℝ) + (K63_278 : ℝ) * D ^ 8 := hrankr
            linarith [hs1, hqrR]
          apply max_le
          · have hmax2r : (2 : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_left _ _
            linarith [hmax2r, hKD8]
          · have hmaxrR : (r : ℝ) ≤ max (2 : ℝ) (r : ℝ) := le_max_right _ _
            linarith [hsqr, hmaxrR]
        · have hexpCs : Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)
              ≤ (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278)
                * D ^ 11 :=
            exp_le407 ha0 hb0 hD1 hD0 hq2 hq_le_a hlogq_le (by linarith [hCpCs.2])
          have hYeq : (2 : ℝ) ^ (-loss d0 q)
                * ((q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ))))
              = (2 : ℝ) ^ (-(loss d0 q
                + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ))) := by
            have hqeq : (q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)))
                = (2 : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)
                  * Real.logb 2 (q : ℝ))) := by
              rw [rpow_eq265 hqposR]
            rw [hqeq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (-loss d0 q)
                  + (-(Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)))
                = -(loss d0 q
                  + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)) by ring]
          have hsizeY : (2 : ℝ) ^ (-(loss d0 q
                + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)))
              * (Ared.card : ℝ) ≤ (T.card : ℝ) := by
            calc (2 : ℝ) ^ (-(loss d0 q
                    + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ)))
                  * (Ared.card : ℝ)
                = ((2 : ℝ) ^ (-loss d0 q)
                  * ((q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)))))
                  * (Ared.card : ℝ) := by rw [← hYeq]
              _ = (2 : ℝ) ^ (-loss d0 q)
                  * ((q : ℝ) ^ (-(Cs272_512 r q * (q : ℝ)))
                    * (Ared.card : ℝ)) := by ring
              _ ≤ (T.card : ℝ) := hsize
          have hEtotal : (loss d0 q
                + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ))
              + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
              ≤ B407 * D ^ 11 := by
            calc (loss d0 q
                    + Cs272_512 r q * (q : ℝ) * Real.logb 2 (q : ℝ))
                  + Acoef272 K63_278 * (50 + 41 * Lb272 K63_278) * D ^ 10
                ≤ (localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1) * D ^ 11
                  + (Acoef272 K63_278 * (38 + 2 * Lb272 K63_278)
                    * Lb272 K63_278) * D ^ 11)
                  + (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)) * D ^ 11 :=
                add_le_add (add_le_add hlossq hexpCs) hL_le_term1D
              _ = (2 * Acoef272 K63_278 * (50 + 41 * Lb272 K63_278)
                  + Acoef272 K63_278 * (38 + 2 * Lb272 K63_278) * Lb272 K63_278
                  + localCoeff * ((K63_278 : ℝ) + Acoef272 K63_278 + 1))
                  * D ^ 11 := by ring
              _ ≤ B407 * D ^ 11 :=
                  mul_le_mul_of_nonneg_right hB123 (pow_nonneg hD0 11)
          have hcoeff := coeff_one_le407 hPpos hlogP_le_L hEtotal
          exact successor_transfer407 hX0 hcoeff (Nat.cast_nonneg _) hAleP hsizeY

/-- **Uniform pullback step at B407** (the discharge): Sub411's
arbitrary_box_step407 re-run with the Sub541 pullback steps and the
slicing pullback composed through Ared. -/
theorem uniformStepPull412 : UniformStepPull407 B407 := by
  intro r Ns A d0 hd0 hmax hsub hdens
  exact arbitrary_box_step407_pull hd0 hsub hdens hmax

/-- Existential form with the explicit in-tree constant B407. -/
theorem uniformStepPull_exists : ∃ B : ℝ, UniformStepPull407 B :=
  ⟨B407, uniformStepPull412⟩

set_option maxHeartbeats 1400000 in
theorem iter407_pull412 {d0 : ℝ} (hd0 : 0 ≤ d0)
    {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) :
    ∀ j : ℕ,
      (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2
          ≤ (midCount261 A0 : ℝ)
      ∨ ∃ (r : ℕ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ))
        (φ : (Fin r → ℤ) → (Fin r0 → ℤ)),
          A ⊆ box261 Ns ∧
          (1 + 1 / 1024) ^ j * (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ)
            ≤ (A.card : ℝ) ∧
          ((max 2 r : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 A : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData A A0 φ := by
  exact iter407_pull B407_nonneg412 hd0 uniformStepPull412 hsub0 hdens0 hr0

theorem km_dichotomy_pull492_uncond {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    {d0 ε : ℝ} (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧ 1 - ε ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ := by
  exact km_dichotomy_pull492 hd0 hsub0 hdens0 hr0 hε0 hε1 uniformStepPull412

/-- **Meshalkin AP in a dense box, longside 3k-2 variant**:
Sub541Pull.exists_AP_in_dense_box (Sub541:475) with the starts-box
factor weakened from 2 to 4: side >= 3k-2 gives len0 = side-(2k-1)
with side <= 4*len0, i.e. |box| <= 4|P0|, and holes*(2k) <=
|box|/(8 log(2k)) < |box|/8 <= |P0|/2 < |P0|. -/
theorem exists_AP_in_dense_box_longside {s : ℕ} {Ms : Fin s → ℕ}
    {T : Finset (Fin s → ℤ)} {k : ℕ} (hk : 2 ≤ k)
    (hMs : ∀ i, 0 < Ms i) (hT : T ⊆ box261 Ms)
    (hdens : 1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
      ≤ density261 T (box261 Ms))
    (i0 : Fin s) (hside : 3 * k - 2 ≤ Ms i0) :
    ∃ a d : Fin s → ℤ, d ≠ 0 ∧ ∀ j < 2 * k, a + j • d ∈ T := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog1 : (1 : ℝ) < Real.log (2 * (k : ℝ)) := one_lt_log492 hk
  have hlogpos : (0 : ℝ) < Real.log (2 * (k : ℝ)) := by linarith
  set ε : ℝ := 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) with hεdef
  have hboxpos : 0 < (box261 Ms).card := by
    rw [card_box261]
    exact Finset.prod_pos (fun i _ => hMs i)
  have hboxR : (0 : ℝ) < ((box261 Ms).card : ℝ) := by exact_mod_cast hboxpos
  -- Starts sub-box and the unit difference in coordinate `i0`.
  set len0 : ℕ := Ms i0 - (2 * k - 1) with hlen0def
  have hlen0ge : 2 * k - 1 ≤ Ms i0 := by omega
  have hMi : ((len0 : ℕ) : ℤ) = (Ms i0 : ℤ) - (2 * (k : ℤ) - 1) := by
    have e1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
      rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      ring
    rw [hlen0def, Int.ofNat_sub hlen0ge, e1]
  set P0 : Finset (Fin s → ℤ) := Fintype.piFinset
    (Function.update (fun i => Finset.Icc (1 : ℤ) (Ms i : ℤ)) i0
      (Finset.Icc (1 : ℤ) (len0 : ℤ))) with hP0def
  set d0 : Fin s → ℤ := Pi.single i0 1 with hd0def
  have hd0ne : d0 ≠ 0 := by
    intro h
    have hi := congrFun h i0
    simp [hd0def] at hi
  have hP0mem : ∀ a ∈ P0, ∀ i, a i ∈ Function.update
      (fun i => Finset.Icc (1 : ℤ) (Ms i : ℤ)) i0
      (Finset.Icc (1 : ℤ) (len0 : ℤ)) i := by
    intro a ha i
    rw [hP0def, Fintype.mem_piFinset] at ha
    exact ha i
  have hAP : ∀ a ∈ P0, ∀ d ∈ ({d0} : Finset (Fin s → ℤ)), ∀ j < 2 * k,
      a + j • d ∈ box261 Ms := by
    intro a ha d hd j hj
    rw [Finset.mem_singleton] at hd
    subst hd
    rw [mem_box261]
    intro i
    have hai := hP0mem a ha i
    have hjk : (j : ℤ) ≤ 2 * (k : ℤ) - 1 := by
      have h : j ≤ 2 * k - 1 := by omega
      have h' : ((j : ℕ) : ℤ) ≤ ((2 * k - 1 : ℕ) : ℤ) := by exact_mod_cast h
      have h2k1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
        rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring
      rwa [h2k1] at h'
    by_cases hi : i = i0
    · rw [hi] at hai ⊢
      rw [Function.update_self] at hai
      rw [Finset.mem_Icc] at hai
      have hsingle : (j • d0) i0 = (j : ℤ) := by
        simp [hd0def, Pi.single_apply]
      constructor
      · have h1 : (a + j • d0) i0 = a i0 + (j • d0) i0 := rfl
        rw [h1, hsingle]
        have hjnn : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
        omega
      · have h1 : (a + j • d0) i0 = a i0 + (j • d0) i0 := rfl
        rw [h1, hsingle]
        omega
    · rw [Function.update_apply, if_neg hi] at hai
      rw [Finset.mem_Icc] at hai
      have hsingle : (j • d0) i = 0 := by
        simp [hd0def, Pi.single_apply, hi]
      have h1 : (a + j • d0) i = a i + (j • d0) i := rfl
      rw [h1, hsingle, add_zero]
      exact hai
  have hDne : (({d0} : Finset (Fin s → ℤ)) \ {0}).Nonempty :=
    ⟨d0, Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self d0, by
      simp [hd0ne]⟩⟩
  -- Cardinalities: |P0| ≥ |box|/2.
  have hP0card : P0.card = len0 * ∏ i ∈ Finset.univ.erase i0, Ms i := by
    rw [hP0def, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    congr 1
    · rw [Function.update_self]
      simp [Int.card_Icc]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_erase] at hi
      rw [Function.update_apply, if_neg hi.1]
      simp [Int.card_Icc]
  have hboxcard : (box261 Ms).card = Ms i0 * ∏ i ∈ Finset.univ.erase i0, Ms i := by
    rw [card_box261, Finset.mul_prod_erase Finset.univ Ms (Finset.mem_univ i0)]
  have hEpos : 0 < ∏ i ∈ Finset.univ.erase i0, Ms i :=
    Finset.prod_pos (fun i _ => hMs i)
  have hlen2 : Ms i0 ≤ 4 * len0 := by
    rw [hlen0def]
    omega
  have hhalf : ((box261 Ms).card : ℝ) ≤ 4 * (P0.card : ℝ) := by
    rw [hboxcard, hP0card]
    push_cast
    have h : Ms i0 * (∏ i ∈ Finset.univ.erase i0, Ms i)
        ≤ (4 * len0) * ∏ i ∈ Finset.univ.erase i0, Ms i :=
      Nat.mul_le_mul_right _ hlen2
    have hR : ((Ms i0 * ∏ i ∈ Finset.univ.erase i0, Ms i : ℕ) : ℝ)
        ≤ (((4 * len0) * ∏ i ∈ Finset.univ.erase i0, Ms i : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith
  -- Holes bound from density.
  have hholes : (((box261 Ms) \ T).card : ℝ)
      ≤ ε * ((box261 Ms).card : ℝ) := by
    have hcardEq : ((box261 Ms) \ T).card + T.card = (box261 Ms).card :=
      Finset.card_sdiff_add_card_eq_card hT
    have hcardEqR : (((box261 Ms) \ T).card : ℝ) + (T.card : ℝ)
        = ((box261 Ms).card : ℝ) := by exact_mod_cast hcardEq
    have hdens' : (1 - ε) * ((box261 Ms).card : ℝ) ≤ (T.card : ℝ) := by
      have h := hdens
      unfold density261 at h
      rw [hεdef] at h ⊢
      exact (le_div_iff₀ hboxR).mp h
    linarith
  have hε2k : ε * (2 * (k : ℝ)) = 1 / (8 * Real.log (2 * (k : ℝ))) := by
    rw [hεdef]
    field_simp
    ring
  have hdense_nat : ((box261 Ms) \ T).card * (2 * k) < P0.card := by
    have hltR : ((((box261 Ms) \ T).card * (2 * k) : ℕ) : ℝ) < (P0.card : ℝ) := by
      push_cast
      have hstep1 : (((box261 Ms) \ T).card : ℝ) * (2 * (k : ℝ))
          ≤ ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ)) := by
        have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        calc (((box261 Ms) \ T).card : ℝ) * (2 * (k : ℝ))
            ≤ (ε * ((box261 Ms).card : ℝ)) * (2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hholes hnn
          _ = ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ)) := by ring
      have hstep2 : ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ))
          = ((box261 Ms).card : ℝ) / (8 * Real.log (2 * (k : ℝ))) := by
        have e : ε * ((box261 Ms).card : ℝ) * (2 * (k : ℝ))
            = (ε * (2 * (k : ℝ))) * ((box261 Ms).card : ℝ) := by ring
        rw [e, hε2k, one_div, div_eq_mul_inv, mul_comm]
      have hstep3 : ((box261 Ms).card : ℝ) / (8 * Real.log (2 * (k : ℝ)))
          < ((box261 Ms).card : ℝ) / 8 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log (2 * (k : ℝ)))]
        nlinarith [hboxR, hlog1, mul_lt_mul_of_pos_left hlog1 hboxR]
      have hP0half : ((box261 Ms).card : ℝ) / 8 ≤ (P0.card : ℝ) := by
        have hnnP0 : (0 : ℝ) ≤ (P0.card : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    exact_mod_cast hltR
  obtain ⟨a, _haP0, d, _hdD, hd0', hpts⟩ :=
    exists_AP_avoid492 (P0 := P0) (P := box261 Ms) (A := T)
      (D := ({d0} : Finset (Fin s → ℤ))) (L := 2 * k)
      (by omega) hAP hT hDne hdense_nat
  exact ⟨a, d, hd0', hpts⟩

/-- AP in A from a dense pullback piece, longside 3k-2 form. -/
theorem exists_AP_in_A_of_dense_pull_longside {s r : ℕ} {Ms : Fin s → ℕ}
    {T : Finset (Fin s → ℤ)} {A : Finset (Fin r → ℤ)}
    {φ : (Fin s → ℤ) → (Fin r → ℤ)} (hφ : PullData T A φ)
    {k : ℕ} (hk : 2 ≤ k)
    (hMs : ∀ i, 0 < Ms i) (hT : T ⊆ box261 Ms)
    (hdens : 1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
      ≤ density261 T (box261 Ms))
    (i0 : Fin s) (hside : 3 * k - 2 ≤ Ms i0) :
    ∃ a0 d0 : Fin r → ℤ, d0 ≠ 0 ∧ ∀ j < 2 * k, a0 + j • d0 ∈ A := by
  obtain ⟨a, d, hd, hpts⟩ := exists_AP_in_dense_box_longside hk hMs hT hdens i0 hside
  exact hφ.exists_AP hd (by omega) hpts

set_option maxHeartbeats 1400000 in
theorem km_AP_dichotomy_pull492_uncond {r0 : ℕ} {Ns0 : Fin r0 → ℕ}
    {A0 : Finset (Fin r0 → ℤ)} {d0 : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2):
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ (∃ a0 d0 : Fin r0 → ℤ, d0 ≠ 0 ∧ ∀ j < 2 * k, a0 + j • d0 ∈ A0)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ))
        (φ : (Fin s → ℤ) → (Fin r0 → ℤ)),
          T ⊆ box261 Ms ∧
          1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
            ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 ∧ PullData T A0 φ ∧
          ∀ i, Ms i < 3 * k - 2 := by
  have hlog1 : (1 : ℝ) < Real.log (2 * (k : ℝ)) := one_lt_log492 hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ε : ℝ := 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]; positivity
  have hε1 : ε < 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have htmp : (k : ℝ) ≤ (k : ℝ) * Real.log (2 * (k : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hlog1.le hkR.le
      simpa using h
    rw [hεdef, div_lt_one (by positivity : (0 : ℝ) < 16 * (k : ℝ) * Real.log (2 * (k : ℝ)))]
    linarith [htmp, hk2]
  rcases km_dichotomy_pull492_uncond hd0 hsub0 hdens0 hr0 hε0 hε1 with
    h | ⟨j, s, Ms, T, φ, hTsub, hdensT, hsize, hrank, hmid, hj, hφ⟩
  · exact Or.inl h
  · by_cases hside : ∃ i0, 3 * k - 2 ≤ Ms i0
    · refine Or.inr (Or.inl ?_)
      obtain ⟨i0, hi0⟩ := hside
      have hMs : ∀ i, 0 < Ms i := by
        intro i
        by_contra hcon
        push_neg at hcon
        have hzi : Ms i = 0 := by omega
        have hcard0 : (box261 Ms).card = 0 := by
          rw [card_box261]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hzi
        have hTcard0 : T.card = 0 := by
          have hle := Finset.card_le_card hTsub
          rw [hcard0] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hTempty : T = ∅ := Finset.card_eq_zero.mp hTcard0
        rw [hTempty] at hdensT
        simp only [density261, Finset.card_empty, Nat.cast_zero, zero_div] at hdensT
        linarith [hdensT, hε1]
      exact exists_AP_in_A_of_dense_pull_longside hφ hk hMs hTsub hdensT i0 hi0
    · refine Or.inr (Or.inr ⟨j, s, Ms, T, φ, hTsub, hdensT, hsize, hrank,
        hmid, hj, hφ, ?_⟩)
      intro i
      by_contra hcon
      push_neg at hcon
      exact hside ⟨i, hcon⟩

/-- **The thin accounting does not force a long side**:
for every k >= 2, the data Ms = (3), T = A0 = box261 Ms (rank 1),
j = 0, d0 = 0 satisfy every accounting inequality occurring in the
thin branch of km_AP_dichotomy_pull492_uncond (density of T and of
A0, the linking inequality 1 - eps < (1+1/1024)^0 * 2^0, size with
j = 0, rank, midCount, step count, PullData along id), yet every
side is 3 < 3k-2 < 4k-2 and T contains no nontrivial AP of length
2k at all (coordinates of an AP in [1,3] at j = 0 and j = 3 already
force the step to be 0).  Hence a side lower bound cannot be derived
from size+rank+density accounting alone; eliminating the thin
disjunct would need extra input from the actual step construction
(e.g. a dense-set midpoint lower bound), not from iter407_pull's
accounting inequalities. -/
theorem thin_accounting_counterexample494 {k : ℕ} (hk : 2 ≤ k) :
    ∃ (Ms : Fin 1 → ℕ) (T A0 : Finset (Fin 1 → ℤ))
      (φ : (Fin 1 → ℤ) → (Fin 1 → ℤ)),
      T ⊆ box261 Ms ∧ A0 ⊆ box261 Ms ∧
      (2 : ℝ) ^ (-(0 : ℝ)) ≤ density261 A0 (box261 Ms) ∧
      ((max 2 1 : ℕ) : ℝ) ≤ 2 ∧
      1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
        ≤ density261 T (box261 Ms) ∧
      1 - 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))
        < (1 + 1 / 1024) ^ 0 * (2 : ℝ) ^ (-(0 : ℝ)) ∧
      (2 : ℝ) ^ (-(((0 : ℕ) : ℝ) * (B407 * ((0 : ℝ) + 2) ^ 11)))
        * (A0.card : ℝ) ≤ (T.card : ℝ) ∧
      ((max 2 1 : ℕ) : ℝ)
        ≤ 2 + ((0 : ℕ) : ℝ) * (K63_278 : ℝ) * ((0 : ℝ) + 2) ^ 8 ∧
      (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
      ((0 : ℕ) : ℝ) ≤ Cstep265 * (0 : ℝ) ∧ PullData T A0 φ ∧
      (∀ i, Ms i < 4 * k - 2) ∧ (∀ i, Ms i < 3 * k - 2) ∧
      ¬ ∃ a d : Fin 1 → ℤ, d ≠ 0 ∧ ∀ j < 2 * k, a + j • d ∈ T := by
  have hlog1 : (1 : ℝ) < Real.log (2 * (k : ℝ)) := one_lt_log492 hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hεpos : 0 < 1 / (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) :=
    div_pos one_pos (mul_pos (mul_pos (by norm_num) hkR) (by linarith))
  have hc3 : ((box261 (fun _ : Fin 1 => 3)).card : ℝ) = 3 := by
    simp [card_box261]
  have hdensT : density261 (box261 (fun _ : Fin 1 => 3))
      (box261 (fun _ : Fin 1 => 3)) = 1 := by
    unfold density261
    rw [hc3]
    norm_num
  refine ⟨fun _ => 3, box261 (fun _ => 3), box261 (fun _ => 3), id,
    Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_,
    le_refl _, ?_, PullData.id _, ?_, ?_, ?_⟩
  · rw [hdensT]; simp
  · norm_num
  · rw [hdensT]; linarith [hεpos.le]
  · simp only [pow_zero, one_mul, neg_zero, Real.rpow_zero]
    linarith [hεpos]
  · simp
  · norm_num
  · simp
  · intro i; show 3 < 4 * k - 2; omega
  · intro i; show 3 < 3 * k - 2; omega
  · rintro ⟨a, d, hd, hAP⟩
    have hd0 : d 0 ≠ 0 := by
      intro h0
      apply hd
      funext i
      simp [fin1_eq_zero493 i, h0]
    have hb0 := (mem_box261 _ _).mp (hAP 0 (by omega)) 0
    have hb3 := (mem_box261 _ _).mp (hAP 3 (by omega)) 0
    simp only [Pi.add_apply, Pi.smul_apply, zero_nsmul, Pi.zero_apply,
      add_zero] at hb0 hb3
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hb0 hb3
    omega

end Erdos787Analytic.Sub543Pullstep

#print axioms Erdos787Analytic.Sub543Pullstep.rank_one_step_of_eq_one407_pull
#print axioms Erdos787Analytic.Sub543Pullstep.arbitrary_box_step407_pull
#print axioms Erdos787Analytic.Sub543Pullstep.uniformStepPull412
#print axioms Erdos787Analytic.Sub543Pullstep.iter407_pull412
#print axioms Erdos787Analytic.Sub543Pullstep.km_dichotomy_pull492_uncond
#print axioms Erdos787Analytic.Sub543Pullstep.exists_AP_in_dense_box_longside
#print axioms Erdos787Analytic.Sub543Pullstep.exists_AP_in_A_of_dense_pull_longside
#print axioms Erdos787Analytic.Sub543Pullstep.km_AP_dichotomy_pull492_uncond
#print axioms Erdos787Analytic.Sub543Pullstep.thin_accounting_counterexample494
