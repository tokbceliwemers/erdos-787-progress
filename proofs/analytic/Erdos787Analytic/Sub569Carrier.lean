import Erdos787Analytic.Sub569Orbit
import Erdos787Analytic.Sub569UyarWindows
import Erdos787Analytic.OneThirteenthScale

-- Apache-2.0. Scratch file for the Erdos #787 569 route. It imports the
-- UyarLocal569/UyarWindows569 extracts (Ali Uyar, Open Math Agents PR 67851);
-- retain that attribution/provenance (see HANDOFF.md) on any redistribution.
-- Licensed under the Apache License, Version 2.0.

/- Carrier-size lower bound and radius/volume accounting for the 569 route.
   The temporary paired-Bohr cover is obtained by applying
   `RootOrbit569.advance` with `Δ = ∅` and shifts `j = 0, 1`; this is a
   candidate cover only, not the successor's cover. -/
namespace RootCarrier569
open Erdos787Beker Finset
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable def H569 (k : ℕ) : ℝ := 1 + Real.log (2 * (k : ℝ))
noncomputable def L569 (k : ℕ) : ℝ := 4000 * H569 k
noncomputable def d0569 (k : ℕ) : ℝ := 9216 * (k : ℝ) ^ 2
noncomputable def C569 : ℝ := (10 : ℝ) ^ 110
def k0 : ℕ := 9216

theorem one_le_H569 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ H569 k := by
  unfold H569
  have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog := Real.log_nonneg h1
  linarith

theorem H569_pos {k : ℕ} (hk : 9216 ≤ k) : 0 < H569 k :=
  lt_of_lt_of_le zero_lt_one (one_le_H569 (by omega))

theorem log_k_le_H569 {k : ℕ} (hk : 1 ≤ k) : Real.log (k : ℝ) ≤ H569 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle : Real.log (k : ℝ) ≤ Real.log (2 * (k : ℝ)) := by
    apply Real.log_le_log hkpos
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  unfold H569
  linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

theorem log_three_le_two : Real.log 3 ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

theorem one_le_mono3 {k : ℕ} (hk : 9216 ≤ k) :
    1 ≤ (k : ℝ) ^ 3 * (H569 k) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ (one_le_H569 (by omega)))

theorem k2H_le_mono3 {k : ℕ} (hk : 9216 ≤ k) :
    (k : ℝ) ^ 2 * H569 k ≤ (k : ℝ) ^ 3 * (H569 k) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hH12 : H569 k ≤ (H569 k) ^ 2 := by
    calc H569 k = (H569 k) ^ 1 := (pow_one _).symm
      _ ≤ (H569 k) ^ 2 := pow_le_pow_right₀ hH1 (by norm_num)
  exact mul_le_mul (pow_le_pow_right₀ hk1 (by norm_num))
    hH12 (by linarith) (by positivity)

theorem kH_le_mono3 {k : ℕ} (hk : 9216 ≤ k) :
    (k : ℝ) * H569 k ≤ (k : ℝ) ^ 3 * (H569 k) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
  have hH12 : H569 k ≤ (H569 k) ^ 2 := by
    calc H569 k = (H569 k) ^ 1 := (pow_one _).symm
      _ ≤ (H569 k) ^ 2 := pow_le_pow_right₀ hH1 (by norm_num)
  exact mul_le_mul hkk hH12 (by linarith) (by positivity)

theorem k2H_le_mono13 {k : ℕ} (hk : 9216 ≤ k) :
    (k : ℝ) ^ 2 * H569 k ≤ (k : ℝ) ^ 13 * (H569 k) ^ 9 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hH19 : H569 k ≤ (H569 k) ^ 9 := by
    calc H569 k = (H569 k) ^ 1 := (pow_one _).symm
      _ ≤ (H569 k) ^ 9 := pow_le_pow_right₀ hH1 (by norm_num)
  exact mul_le_mul (pow_le_pow_right₀ hk1 (by norm_num))
    hH19 (by linarith) (by positivity)

/-- The width of `pairedBohr` is definitionally the constant `s.radius`. -/
theorem pairedBohr_width569 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : LocalConfigurationSet G) (e : G ≃+ G) (f : AddCharacter G) :
    (pairedBohr s e).width f = s.radius := rfl

theorem pairedBohr_frequencies569 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : LocalConfigurationSet G) (e : G ≃+ G) :
    (pairedBohr s e).frequencies =
      s.ambient.frequencies ∪ s.ambient.frequencies.image (frequencyPerm e) := rfl

/-- A. Temporary candidate cover for the paired Bohr set, via
`RootOrbit569.advance` with `Δ = ∅`. -/
theorem pairedBohr_cover {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : LocalConfigurationSet G) (e : G ≃+ G) {t : ℕ}
    {seeds : Finset (AddCharacter G)}
    (hc : RootOrbit569.Cover (frequencyPerm e) t seeds s.ambient.frequencies) :
    ∃ seeds', seeds'.card ≤ seeds.card ∧
      RootOrbit569.Cover (frequencyPerm e) (t + 1) seeds' (pairedBohr s e).frequencies := by
  have hs : ∀ f ∈ (pairedBohr s e).frequencies,
      f ∈ (∅ : Finset (AddCharacter G)) ∨ ∃ z ∈ s.ambient.frequencies,
        ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = ((frequencyPerm e) ^ j) z := by
    intro f hf
    rw [pairedBohr_frequencies569] at hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact Or.inr ⟨f, hf, 0, by norm_num, by norm_num, by simp⟩
    · obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp hf
      refine Or.inr ⟨z, hz, 1, by norm_num, by norm_num, ?_⟩
      rw [zpow_one]
      exact hfz.symm
  obtain ⟨seeds', hcard, hcov⟩ := RootOrbit569.advance hc hs
  exact ⟨seeds', by simpa using hcard, hcov⟩

/-- Dilating does not change frequencies, so the candidate cover persists. -/
theorem dilate_paired_cover {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : LocalConfigurationSet G) (e : G ≃+ G) {t : ℕ}
    {seeds : Finset (AddCharacter G)}
    (hc : RootOrbit569.Cover (frequencyPerm e) t seeds s.ambient.frequencies) (r : ℝ≥0) :
    ∃ seeds', seeds'.card ≤ seeds.card ∧
      RootOrbit569.Cover (frequencyPerm e) (t + 1) seeds'
        ((pairedBohr s e).dilate r).frequencies := by
  obtain ⟨seeds', hcard, hcov⟩ := pairedBohr_cover s e hc
  exact ⟨seeds', hcard, by simpa [BohrSet.dilate_frequencies] using hcov⟩

/-- C (radius part): `-log` is additive over products. -/
theorem neg_log_mul_eq {r ρ : ℝ≥0} (hr : 0 < (r : ℝ)) (hρ : 0 < (ρ : ℝ)) :
    -Real.log (r : ℝ) + -Real.log (ρ : ℝ) = -Real.log ((r : ℝ) * (ρ : ℝ)) := by
  rw [Real.log_mul hr.ne' hρ.ne']
  ring

theorem neg_log_mul_le {r ρ : ℝ≥0} (hr : 0 < (r : ℝ)) (hρ : 0 < (ρ : ℝ)) :
    -Real.log (r : ℝ) + -Real.log (ρ : ℝ) ≤ -Real.log ((r : ℝ) * (ρ : ℝ)) :=
  (neg_log_mul_eq hr hρ).le

/-- C (rank part): if `1 ≤ X` and `rank ≤ X` then `log (max rank 1) ≤ log X`. -/
theorem log_max_rank_le {rank : ℕ} {X : ℝ} (hX : 1 ≤ X) (hr : (rank : ℝ) ≤ X) :
    Real.log ((max rank 1 : ℕ) : ℝ) ≤ Real.log X := by
  apply Real.log_le_log (by positivity)
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le hr hX

/-- Log-bound for `3 * ⌈2^(2(t+1))/w⌉₊`, in terms of the `-log w` budget. -/
theorem log_three_mul_ceil_le {k t : ℕ} (hk : 9216 ≤ k)
    (ht : (t : ℝ) ≤ (10 : ℝ) ^ 13 * (k : ℝ) ^ 2 * H569 k + 1)
    {w : ℝ} (hwpos : 0 < w) (hw1 : w ≤ 1)
    (hneg : -Real.log w ≤ (10 : ℝ) ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2
      + (10 : ℝ) ^ 6 * (k : ℝ) * H569 k) :
    Real.log (3 * (⌈(2 : ℝ) ^ (2 * (t + 1)) / w⌉₊ : ℝ))
      ≤ (10 : ℝ) ^ 22 * (k : ℝ) ^ 3 * (H569 k) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  set A : ℝ := (2 : ℝ) ^ (2 * (t + 1)) / w with hAdef
  set M : ℕ := ⌈A⌉₊ with hMdef
  have hnumpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (t + 1)) := by positivity
  have hnum1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (t + 1)) := one_le_pow₀ (by norm_num)
  have hApos : 0 < A := div_pos hnumpos hwpos
  have hA1 : 1 ≤ A := (one_le_div hwpos).mpr (hw1.trans hnum1)
  have hMposNat : 0 < M := Nat.ceil_pos.mpr hApos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMposNat
  have hMle : (M : ℝ) ≤ 2 * A := by
    have h1 : (M : ℝ) < A + 1 := Nat.ceil_lt_add_one hApos.le
    linarith
  have hlogMle : Real.log (M : ℝ) ≤ 1 + Real.log A := by
    calc Real.log (M : ℝ) ≤ Real.log (2 * A) := Real.log_le_log hMposR hMle
      _ = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hApos.ne'
      _ ≤ 1 + Real.log A := by linarith [log_two_le_one]
  have hlogAeq : Real.log A = (2 * (t : ℝ) + 2) * Real.log 2 - Real.log w := by
    rw [hAdef, Real.log_div hnumpos.ne' hwpos.ne', Real.log_pow]
    push_cast
    ring
  have hlogAle : Real.log A ≤ (2 * (t : ℝ) + 2)
      + ((10 : ℝ) ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2 + (10 : ℝ) ^ 6 * (k : ℝ) * H569 k) := by
    rw [hlogAeq]
    have hcoeff : (0 : ℝ) ≤ 2 * (t : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) t
      linarith
    have hmul := mul_le_mul_of_nonneg_left log_two_le_one hcoeff
    linarith [hmul, hneg]
  have hlog3M : Real.log (3 * (M : ℝ)) ≤ 2 + Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) hMposR.ne']
    linarith [log_three_le_two]
  have htotal : Real.log (3 * (M : ℝ)) ≤ (2 * (t : ℝ) + 2) + 3
      + ((10 : ℝ) ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2
        + (10 : ℝ) ^ 6 * (k : ℝ) * H569 k) := by
    linarith [hlog3M, hlogMle, hlogAle]
  refine htotal.trans ?_
  have hmono1 := one_le_mono3 hk
  have hk2Hle := k2H_le_mono3 hk
  have hkHle := kH_le_mono3 hk
  linarith only [ht, hmono1, hk2Hle, hkHle]

/-- E. Pure volume-loss accounting: the log of `(3M)^seeds'` is at most
`10^105 * k^13 * H^9` (the proof gives `10^102`; `10^105` is the stated
generous bound, dominated by half the `10^110` threshold budget). -/
theorem volume_loss_bound {k t s' : ℕ} (hk : 9216 ≤ k)
    (ht : (t : ℝ) ≤ (10 : ℝ) ^ 13 * (k : ℝ) ^ 2 * H569 k + 1)
    (hs' : (s' : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7)
    {w : ℝ} (hwpos : 0 < w) (hw1 : w ≤ 1)
    (hneg : -Real.log w ≤ (10 : ℝ) ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2
      + (10 : ℝ) ^ 6 * (k : ℝ) * H569 k) :
    Real.log (((3 * ⌈(2 : ℝ) ^ (2 * (t + 1)) / w⌉₊) ^ s' : ℕ) : ℝ)
      ≤ (10 : ℝ) ^ 105 * (k : ℝ) ^ 13 * (H569 k) ^ 9 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hknn : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hHnn : (0 : ℝ) ≤ H569 k := by linarith
  set M : ℕ := ⌈(2 : ℝ) ^ (2 * (t + 1)) / w⌉₊ with hMdef
  have hMposNat : 0 < M :=
    Nat.ceil_pos.mpr (div_pos (by positivity) hwpos)
  have hlog3M : Real.log (3 * (M : ℝ)) ≤ (10 : ℝ) ^ 22 * (k : ℝ) ^ 3 * (H569 k) ^ 2 :=
    log_three_mul_ceil_le hk ht hwpos hw1 hneg
  have hlog3Mnn : 0 ≤ Real.log (3 * (M : ℝ)) := by
    apply Real.log_nonneg
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMposNat
    linarith
  have hseednn : (0 : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hknn _)) (pow_nonneg hHnn _)
  have hcast : (((3 * M) ^ s' : ℕ) : ℝ) = (3 * (M : ℝ)) ^ s' := by push_cast; ring
  rw [hcast, Real.log_pow]
  calc ((s' : ℝ)) * Real.log (3 * (M : ℝ))
      ≤ ((10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7)
        * ((10 : ℝ) ^ 22 * (k : ℝ) ^ 3 * (H569 k) ^ 2) :=
      mul_le_mul hs' hlog3M hlog3Mnn hseednn
    _ = (10 : ℝ) ^ 102 * (k : ℝ) ^ 13 * (H569 k) ^ 9 := by ring
    _ ≤ (10 : ℝ) ^ 105 * (k : ℝ) ^ 13 * (H569 k) ^ 9 := by
      have hmono : (0 : ℝ) ≤ (k : ℝ) ^ 13 * (H569 k) ^ 9 :=
        mul_nonneg (pow_nonneg hknn _) (pow_nonneg hHnn _)
      have hcoef : ((10 : ℝ) ^ 102) * ((k : ℝ) ^ 13 * (H569 k) ^ 9)
          ≤ ((10 : ℝ) ^ 105) * ((k : ℝ) ^ 13 * (H569 k) ^ 9) :=
        mul_le_mul_of_nonneg_right (by norm_num) hmono
      have e1 : (10 : ℝ) ^ 102 * (k : ℝ) ^ 13 * (H569 k) ^ 9
          = ((10 : ℝ) ^ 102) * ((k : ℝ) ^ 13 * (H569 k) ^ 9) := by ring
      have e2 : (10 : ℝ) ^ 105 * (k : ℝ) ^ 13 * (H569 k) ^ 9
          = ((10 : ℝ) ^ 105) * ((k : ℝ) ^ 13 * (H569 k) ^ 9) := by ring
      rw [e1, e2]
      exact hcoef

/-- D. Expanded-rank bound and its log. -/
theorem expanded_log_rank_le {G : Type*} [AddCommGroup G]
    {P : Equiv.Perm (AddCharacter G)} {t : ℕ}
    {seeds F : Finset (AddCharacter G)} {k : ℕ} (hk : 9216 ≤ k)
    (hc : RootOrbit569.Cover P t seeds F)
    (ht : (t : ℝ) ≤ (10 : ℝ) ^ 13 * (k : ℝ) ^ 2 * H569 k + 1)
    (hseeds : (seeds.card : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7) :
    (F.card : ℝ) ≤ (10 : ℝ) ^ 95 * (k : ℝ) ^ 12 * (H569 k) ^ 8 ∧
      Real.log (F.card : ℝ) ≤ 1000 * H569 k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hknn : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hHnn : (0 : ℝ) ≤ H569 k := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hHpos : (0 : ℝ) < H569 k := by linarith
  have hexp := RootOrbit569.expanded_rank hc
  have hFreal : (F.card : ℝ) ≤ (seeds.card : ℝ) * (2 * (t : ℝ) + 1) := by
    have hcast : (F.card : ℝ) ≤ ((seeds.card * (2 * t + 1) : ℕ) : ℝ) := by exact_mod_cast hexp
    push_cast at hcast
    linarith [hcast]
  have hk2Hge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * H569 k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) hH1
  have ht2 : 2 * (t : ℝ) + 1 ≤ (10 : ℝ) ^ 14 * (k : ℝ) ^ 2 * H569 k := by
    linarith only [ht, hk2Hge1]
  have hseednn : (0 : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hknn _)) (pow_nonneg hHnn _)
  have hFle : (F.card : ℝ) ≤ (10 : ℝ) ^ 95 * (k : ℝ) ^ 12 * (H569 k) ^ 8 := by
    calc (F.card : ℝ) ≤ (seeds.card : ℝ) * (2 * (t : ℝ) + 1) := hFreal
      _ ≤ ((10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7)
          * ((10 : ℝ) ^ 14 * (k : ℝ) ^ 2 * H569 k) := by
        apply mul_le_mul hseeds ht2 _ hseednn
        have := Nat.cast_nonneg (α := ℝ) t
        linarith
      _ = (10 : ℝ) ^ 94 * (k : ℝ) ^ 12 * (H569 k) ^ 8 := by ring
      _ ≤ (10 : ℝ) ^ 95 * (k : ℝ) ^ 12 * (H569 k) ^ 8 := by
        have hmono : (0 : ℝ) ≤ (k : ℝ) ^ 12 * (H569 k) ^ 8 :=
          mul_nonneg (pow_nonneg hknn _) (pow_nonneg hHnn _)
        have hcoef : ((10 : ℝ) ^ 94) * ((k : ℝ) ^ 12 * (H569 k) ^ 8)
            ≤ ((10 : ℝ) ^ 95) * ((k : ℝ) ^ 12 * (H569 k) ^ 8) :=
          mul_le_mul_of_nonneg_right (by norm_num) hmono
        have e1 : (10 : ℝ) ^ 94 * (k : ℝ) ^ 12 * (H569 k) ^ 8
            = ((10 : ℝ) ^ 94) * ((k : ℝ) ^ 12 * (H569 k) ^ 8) := by ring
        have e2 : (10 : ℝ) ^ 95 * (k : ℝ) ^ 12 * (H569 k) ^ 8
            = ((10 : ℝ) ^ 95) * ((k : ℝ) ^ 12 * (H569 k) ^ 8) := by ring
        rw [e1, e2]
        exact hcoef
  refine ⟨hFle, ?_⟩
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    linarith [hH1]
  · have hFposR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hpos
    have hlog10 : Real.log 10 ≤ 9 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
      linarith
    have hlogk : Real.log (k : ℝ) ≤ H569 k := log_k_le_H569 (by omega)
    have hlogH : Real.log (H569 k) ≤ H569 k := by
      have h := Real.log_le_sub_one_of_pos hHpos
      linarith
    have hlogexp : Real.log ((10 : ℝ) ^ 95 * (k : ℝ) ^ 12 * (H569 k) ^ 8)
        = 95 * Real.log 10 + 12 * Real.log (k : ℝ) + 8 * Real.log (H569 k) := by
      rw [Real.log_mul (by positivity : ((10 : ℝ) ^ 95 * (k : ℝ) ^ 12) ≠ 0)
        (pow_ne_zero _ hHpos.ne'),
        Real.log_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hkpos.ne'),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    calc Real.log (F.card : ℝ)
        ≤ Real.log ((10 : ℝ) ^ 95 * (k : ℝ) ^ 12 * (H569 k) ^ 8) :=
        Real.log_le_log hFposR hFle
      _ = 95 * Real.log 10 + 12 * Real.log (k : ℝ) + 8 * Real.log (H569 k) := hlogexp
      _ ≤ 1000 * H569 k := by
        have h95 : (95 : ℝ) * Real.log 10 ≤ 95 * 9 :=
          mul_le_mul_of_nonneg_left hlog10 (by norm_num)
        have h12 : (12 : ℝ) * Real.log (k : ℝ) ≤ 12 * H569 k :=
          mul_le_mul_of_nonneg_left hlogk (by norm_num)
        have h8 : (8 : ℝ) * Real.log (H569 k) ≤ 8 * H569 k :=
          mul_le_mul_of_nonneg_left hlogH (by norm_num)
        linarith [h95, h12, h8, hH1]

/-- D (paired corollary): log of the paired rank is at most `1000 * H + 1`. -/
theorem paired_log_rank_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (s : LocalConfigurationSet G) (e : G ≃+ G) {t : ℕ}
    {seeds : Finset (AddCharacter G)} {k : ℕ} (hk : 9216 ≤ k)
    (hc : RootOrbit569.Cover (frequencyPerm e) t seeds s.ambient.frequencies)
    (ht : (t : ℝ) ≤ (10 : ℝ) ^ 13 * (k : ℝ) ^ 2 * H569 k + 1)
    (hseeds : (seeds.card : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7) :
    Real.log (((pairedBohr s e).rank : ℕ) : ℝ) ≤ 1000 * H569 k + 1 := by
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hpair := pairedBohr_rank s e
  have hambpos : 0 < s.ambient.frequencies.card := s.frequency_nonempty.card_pos
  have hpairpos : 0 < (pairedBohr s e).rank := by
    unfold BohrSet.rank
    rw [pairedBohr_frequencies569]
    exact Finset.card_pos.mpr (Finset.Nonempty.mono Finset.subset_union_left s.frequency_nonempty)
  obtain ⟨hFle, hFlog⟩ := expanded_log_rank_le hk hc ht hseeds
  have hbound : (((pairedBohr s e).rank : ℕ) : ℝ)
      ≤ 2 * ((s.ambient.frequencies.card : ℕ) : ℝ) := by
    have hcast : (((pairedBohr s e).rank : ℕ) : ℝ)
        ≤ ((2 * s.ambient.rank : ℕ) : ℝ) := by exact_mod_cast hpair
    unfold BohrSet.rank at hcast ⊢
    push_cast at hcast
    exact hcast
  have hambR : (0 : ℝ) < (s.ambient.frequencies.card : ℝ) := by exact_mod_cast hambpos
  calc Real.log (((pairedBohr s e).rank : ℕ) : ℝ)
      ≤ Real.log (2 * (s.ambient.frequencies.card : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hpairpos) hbound
    _ = Real.log 2 + Real.log (s.ambient.frequencies.card : ℝ) :=
      Real.log_mul (by norm_num) hambR.ne'
    _ ≤ 1000 * H569 k + 1 := by linarith [log_two_le_one, hFlog]

/-- B. Key carrier-size lower bound. The caller (Step569) must supply
`Real.exp (-(10^6 * k * H569 k)) ≤ (r : ℝ)` (a `-(log r) ≤ 10^6 * k * H`
budget) and `(r : ℝ) ≤ 1`. -/
theorem carrier_large569 {N : ℕ} [NeZero N] (hOdd : Odd N) {k : ℕ} (hk : 9216 ≤ k)
    (s : LocalConfigurationSet (ZMod N)) {t : ℕ}
    {seeds : Finset (AddCharacter (ZMod N))}
    (hc : RootOrbit569.Cover (frequencyPerm (BohrSet.doublingEquiv N hOdd)) t seeds
      s.ambient.frequencies)
    (ht : (t : ℝ) ≤ (10 : ℝ) ^ 13 * (k : ℝ) ^ 2 * H569 k + 1)
    (hseeds : (seeds.card : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7)
    (hradius : -Real.log (s.radius : ℝ) ≤ (10 : ℝ) ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2)
    (hN : Erdos787Analytic.oneThirteenthThreshold C569 k ≤ (N : ℝ))
    (r : ℝ≥0) (hr : Real.exp (-((10 : ℝ) ^ 6 * (k : ℝ) * H569 k)) ≤ (r : ℝ))
    (hr1 : (r : ℝ) ≤ 1) :
    Real.exp (6 * (k : ℝ) ^ 2 * L569 k)
      ≤ ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : 1 ≤ H569 k := one_le_H569 (by omega)
  have hknn : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hHnn : (0 : ℝ) ≤ H569 k := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.pos_of_neZero N
    exact_mod_cast this
  -- Candidate cover for the dilated paired Bohr set, at time `t+1`.
  obtain ⟨seeds', hcard', hcov'⟩ :=
    dilate_paired_cover s (BohrSet.doublingEquiv N hOdd) hc r
  have he : ∀ x : ZMod N, BohrSet.doublingEquiv N hOdd x = x + x :=
    fun x => BohrSet.doublingEquiv_apply N hOdd x
  have hrposR : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hr
  have hsradposR : (0 : ℝ) < (s.radius : ℝ) := by exact_mod_cast s.radius_pos
  have hsradle1 : (s.radius : ℝ) ≤ 1 := by exact_mod_cast s.radius_le_one
  have hwpos : (0 : ℝ) < (r : ℝ) * (s.radius : ℝ) := mul_pos hrposR hsradposR
  have hwle1 : (r : ℝ) * (s.radius : ℝ) ≤ 1 := by
    calc (r : ℝ) * (s.radius : ℝ) ≤ 1 * 1 :=
        mul_le_mul hr1 hsradle1 (NNReal.coe_nonneg _) (by norm_num)
      _ = 1 := mul_one _
  set M : ℕ := ⌈(2 : ℝ) ^ (2 * (t + 1)) / ((r : ℝ) * (s.radius : ℝ))⌉₊ with hMdef
  have hMposNat : 0 < M :=
    Nat.ceil_pos.mpr (div_pos (by positivity) hwpos)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMposNat
  have hwidth : ∀ f : AddCharacter (ZMod N),
      ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).width f : ℝ≥0) : ℝ)
        = (r : ℝ) * (s.radius : ℝ) := by
    intro f
    rw [BohrSet.dilate_width, NNReal.coe_mul, pairedBohr_width569]
  have hw : ∀ f ∈ ((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).frequencies,
      (2 : ℝ) ^ (2 * (t + 1)) / (M : ℝ)
        ≤ ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).width f : ℝ≥0) : ℝ) := by
    intro f _
    rw [hwidth f]
    have hMgeA : (2 : ℝ) ^ (2 * (t + 1)) / ((r : ℝ) * (s.radius : ℝ)) ≤ (M : ℝ) :=
      Nat.le_ceil _
    have hle1 : (2 : ℝ) ^ (2 * (t + 1)) ≤ (M : ℝ) * ((r : ℝ) * (s.radius : ℝ)) :=
      (div_le_iff₀ hwpos).mp hMgeA
    rw [div_le_iff₀ hMposR]
    linarith [hle1]
  have hvolNat := RootOrbit569.volume (BohrSet.doublingEquiv N hOdd) he
    ((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r) hcov' hMposNat hw
  rw [ZMod.card] at hvolNat
  have hvolR : (N : ℝ) ≤ (3 * (M : ℝ)) ^ seeds'.card
      * ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) := by
    exact_mod_cast hvolNat
  -- `log N` from the threshold hypothesis.
  have hthr : Real.exp ((10 : ℝ) ^ 110 * (k : ℝ) ^ 13 * (H569 k) ^ 9) ≤ (N : ℝ) := by
    have hexp_eq : (10 : ℝ) ^ 110 * (k : ℝ) ^ 13 * (H569 k) ^ 9
        = C569 * (k : ℝ) ^ 13 * (Real.log (2 * (k : ℝ)) + 1) ^ 9 := by
      unfold C569 H569
      ring
    rw [hexp_eq]
    exact hN
  have hlogN : (10 : ℝ) ^ 110 * (k : ℝ) ^ 13 * (H569 k) ^ 9 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hthr
    rwa [Real.log_exp] at h
  -- `-log r` budget from `exp (-(10^6 k H)) ≤ r`.
  have hlogr : -((10 : ℝ) ^ 6 * (k : ℝ) * H569 k) ≤ Real.log (r : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hr
    rwa [Real.log_exp] at h
  have hnegr : -Real.log (r : ℝ) ≤ (10 : ℝ) ^ 6 * (k : ℝ) * H569 k := by linarith
  have hnegw : -Real.log ((r : ℝ) * (s.radius : ℝ))
      ≤ (10 : ℝ) ^ 20 * (k : ℝ) ^ 3 * (H569 k) ^ 2
        + (10 : ℝ) ^ 6 * (k : ℝ) * H569 k := by
    have heq := neg_log_mul_eq hrposR hsradposR
    rw [← heq]
    linarith [hnegr, hradius]
  have hlog3M : Real.log (3 * (M : ℝ))
      ≤ (10 : ℝ) ^ 22 * (k : ℝ) ^ 3 * (H569 k) ^ 2 :=
    log_three_mul_ceil_le hk ht hwpos hwle1 hnegw
  have hlog3Mnn : 0 ≤ Real.log (3 * (M : ℝ)) := by
    apply Real.log_nonneg
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMposNat
    linarith
  have hseed' : (seeds'.card : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 := by
    have hcast : (seeds'.card : ℝ) ≤ (seeds.card : ℝ) := by exact_mod_cast hcard'
    linarith [hcast, hseeds]
  have hseednn : (0 : ℝ) ≤ (10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hknn _)) (pow_nonneg hHnn _)
  have hloss : (seeds'.card : ℝ) * Real.log (3 * (M : ℝ))
      ≤ (10 : ℝ) ^ 102 * (k : ℝ) ^ 13 * (H569 k) ^ 9 := by
    calc (seeds'.card : ℝ) * Real.log (3 * (M : ℝ))
        ≤ ((10 : ℝ) ^ 80 * (k : ℝ) ^ 10 * (H569 k) ^ 7)
          * ((10 : ℝ) ^ 22 * (k : ℝ) ^ 3 * (H569 k) ^ 2) :=
        mul_le_mul hseed' hlog3M hlog3Mnn hseednn
      _ = (10 : ℝ) ^ 102 * (k : ℝ) ^ 13 * (H569 k) ^ 9 := by ring
  have hcarposNat : 0
      < ((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card :=
    Finset.card_pos.mpr (BohrSet.carrier_nonempty _)
  have hcarposR : (0 : ℝ)
      < ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) := by
    exact_mod_cast hcarposNat
  have hlogvol : Real.log (N : ℝ)
      ≤ (seeds'.card : ℝ) * Real.log (3 * (M : ℝ))
        + Real.log ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) := by
    refine (Real.log_le_log hNpos hvolR).trans_eq ?_
    rw [Real.log_mul (pow_ne_zero _ (by positivity : (3 * (M : ℝ)) ≠ 0)) hcarposR.ne',
      Real.log_pow]
  have hlogcar : (10 : ℝ) ^ 110 * (k : ℝ) ^ 13 * (H569 k) ^ 9
      - (10 : ℝ) ^ 102 * (k : ℝ) ^ 13 * (H569 k) ^ 9
      ≤ Real.log ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) := by
    linarith [hlogN, hlogvol, hloss]
  have hgoal_log : 6 * (k : ℝ) ^ 2 * L569 k
      ≤ Real.log ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) := by
    refine le_trans ?_ hlogcar
    calc 6 * (k : ℝ) ^ 2 * L569 k
        = 24000 * ((k : ℝ) ^ 2 * H569 k) := by unfold L569; ring
      _ ≤ ((10 : ℝ) ^ 110 - (10 : ℝ) ^ 102) * ((k : ℝ) ^ 13 * (H569 k) ^ 9) :=
        mul_le_mul (by norm_num) (k2H_le_mono13 hk)
          (mul_nonneg (pow_nonneg hknn _) hHnn) (by norm_num)
      _ = (10 : ℝ) ^ 110 * (k : ℝ) ^ 13 * (H569 k) ^ 9
          - (10 : ℝ) ^ 102 * (k : ℝ) ^ 13 * (H569 k) ^ 9 := by ring
  calc Real.exp (6 * (k : ℝ) ^ 2 * L569 k)
      ≤ Real.exp (Real.log ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr hgoal_log
    _ = ((((pairedBohr s (BohrSet.doublingEquiv N hOdd)).dilate r).carrier.card : ℕ) : ℝ) :=
      Real.exp_log hcarposR

#print axioms pairedBohr_cover
#print axioms dilate_paired_cover
#print axioms log_three_mul_ceil_le
#print axioms volume_loss_bound
#print axioms expanded_log_rank_le
#print axioms carrier_large569
end
end RootCarrier569
