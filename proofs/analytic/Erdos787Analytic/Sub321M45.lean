import Erdos787Analytic.Sub316B3
import Erdos787Analytic.BohrCovering
import Erdos787Analytic.BohrRegular

/-!
# Sub269: M4 iteration completion + M5 uniformity-as-needed

Scratch only: `C:\Temp\opencode\sub269_m45.lean` (+ report
`C:\Temp\opencode\sub269_m45.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub269_m45.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub321M45`. Imports `Sub316B3`
(`doubling_bohr_regular_step268`, `bohr_sum_subset268`,
`eta_ge_card_inv268`, `stage3Input810_of_uniform268`,
`stage3_translate_package268`, `exists_Dpar_iff268`).

M4 (iteration of the one regular step):
* `card_bohrSet_pow_dilate_le269`: iterating `IsRegularBohr` along the
  geometric radii `r(1+δ)^j`, `j < n`, gives
  `|Bohr(Γ, r(1+δ)^n)| ≤ 2^n |Bohr(Γ, r)|`.
* `doubling_of_bohr_growth269` (generic transfer), hence
  `doubling_bohr_regular_iter269`: if `Y ⊆ Bohr(Γ, δr)`,
  `δr + ρ ≤ r(1+δ)^n`, and `2^{-D}|Bohr(Γ,r)| ≤ |Y|`, then
  `|Y + Bohr(Γ,ρ)| ≤ 2^{D+n}|Y|` (n = 1 is Sub316's one step).
* `doubling_bohr_factor_two_regular269`: factor-2 target `ρ = 2r` with
  the explicit step count `n = ⌈3/δ⌉₊` (Bernoulli), conditional on the
  regularity chain along the geometric radii.
* Unconditional covering route: `card_bohrSet_two_mul_le269` iterates
  in-tree `card_bohrSet_two_mul_le` (`|Bohr(Γ,2ρ)| ≤ 10^d|Bohr(Γ,ρ)|`);
  `doubling_bohr_cover269` gives `|Y+Bohr(Γ,ρ)| ≤ 2^{D+4d(m+1)}|Y|`
  for `ρ ≤ 2^m r` (no regularity chain), and
  `doubling_bohr_factor_two269` is the `m = 1` case:
  `|Y+Bohr(Γ,ρ)| ≤ 2^{D+8d}|Y|` for `ρ ≤ 2r`.
* `exists_regular_eta_window269`: regular radius in
  `[δ²ρ/2, δ²ρ]` from in-tree `exists_isRegularBohr_dilate`.
* `doubling_second_bohr269`: the second doubling
  `|X+Y+Bohr(Γ,ρ)| ≤ C·2^D|X|` from a growth bound and the stage-2
  ratio for `X` (the `X+Y` containment is `bohr_sum_subset269`).

M5 (uniformity-as-needed):
* `Stage2Pair269` / `Stage2Shape269`: the exact conclusion shape of
  Sub312 `stage2_ratio267` (ratios `½·2^{-2dk'}` retained), plus the
  stage-1 card comparison `|Bδ| ≤ |C|`.
* `eta_ge_of_stage2Pair269`: stage-2 pairs have
  `η = |X|/|Y| ≥ 2^{-(2dk'+1)}` (Sub312 `eta_ge267` + `stage2_q267`),
  unlike arbitrary pairs (`eta_ge_card_inv268`: only `1/|G|`).
* `exists_Dpar_of_stage2Pair269`: under the fit inequality
  `2dk'+1 ≤ ⌊d0⌋₊`, a `Dpar ≤ d0` with `2^{-Dpar} ≤ η` exists
  (Sub316 `exists_Dpar_iff268`) — exactly `stage3_core268`'s `hηfit`.
* `stage1_strong269`: stage 1 with the `|Bδ| ≤ |C|` clause retained
  (the weak `stage1_and_stage2_of_isRegular263` existential drops it).
* `Stage3InputSpecific269` + `stage3Input810_from_stage2_269`:
  stage-3 input only for stage-2-shaped pairs, assembled from a
  per-pair core package (proper `P ⊆ B'`, rank/size bounds, and
  pointwise `subInd262`-invariance over `B'` — the M1a bridge, still
  the exact remaining hypothesis) via Sub316
  `stage3_translate_package268`.
* `lemma84_of_stage2_specific269`: consumption bypass. Sub288
  `lemma84_of_inputs262` (consumed by Sub302 `step265`) applies its
  ∀-`hstage3` exactly once, at the pair produced by stage 2 from the
  stage-1 pair; this reproof applies `stage2_ratio267` and the
  specific stage-3 input only at that pair and reaches the same
  Lemma 8.4 conclusion. So `step265` needs the specific form, not
  uniformity over all trigger pairs.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub316B3
open scoped Function

namespace Erdos787Analytic.Sub321M45

/-! ## §1. M4: iteration of the regular dilate step -/

/-- **Iterated regular dilate (Bohr cards)**: regularity at each
geometric radius `r(1+δ)^j`, `j < n`, iterated `n` times, gives
`|Bohr(Γ, r(1+δ)^n)| ≤ 2^n |Bohr(Γ, r)|` (each step loses
`1 + 100δ·#Γ ≤ 2`). This is the finset iteration lemma over
`IsRegularBohr` flagged as M4(i) in the Sub316 report; the chain
hypothesis `∀ j < n, IsRegularBohr Γ (r(1+δ)^j)` is kept explicit. -/
theorem card_bohrSet_pow_dilate_le269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r δ : ℝ}
    (hΓcard : 0 < Γ.card) (hδpos : 0 < δ) (hδle : δ ≤ 1 / (100 * (Γ.card : ℝ))) :
    ∀ n : ℕ, (∀ j, j < n → IsRegularBohr Γ (r * (1 + δ) ^ j)) →
      ((bohrSet Γ (r * (1 + δ) ^ n)).card : ℝ)
        ≤ (2 : ℝ) ^ n * ((bohrSet Γ r).card : ℝ) := by
  classical
  have hΓpos : (0 : ℝ) < 100 * (Γ.card : ℝ) :=
    mul_pos (by norm_num) (by exact_mod_cast hΓcard)
  have hfactor : 100 * δ * (Γ.card : ℝ) ≤ 1 := by
    have h1 := (le_div_iff₀ hΓpos).mp hδle
    linarith [h1]
  have h2 : (1 : ℝ) + 100 * δ * (Γ.card : ℝ) ≤ 2 := by linarith [hfactor]
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hreg
    have hregn := hreg n (Nat.lt_succ_self n)
    have hstep := (hregn δ hδpos hδle).2
    have hIH := ih (fun j hj => hreg j (lt_of_lt_of_le hj (Nat.le_succ n)))
    have heq : r * (1 + δ) ^ (n + 1) = (1 + δ) * (r * (1 + δ) ^ n) := by
      rw [pow_succ]
      ring
    have hcardnn : (0 : ℝ) ≤ ((bohrSet Γ (r * (1 + δ) ^ n)).card : ℝ) :=
      Nat.cast_nonneg _
    rw [heq]
    calc ((bohrSet Γ ((1 + δ) * (r * (1 + δ) ^ n))).card : ℝ)
        ≤ (1 + 100 * δ * (Γ.card : ℝ))
          * ((bohrSet Γ (r * (1 + δ) ^ n)).card : ℝ) := hstep
      _ ≤ 2 * ((bohrSet Γ (r * (1 + δ) ^ n)).card : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hcardnn
      _ ≤ 2 * ((2 : ℝ) ^ n * ((bohrSet Γ r).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hIH (by norm_num)
      _ = (2 : ℝ) ^ (n + 1) * ((bohrSet Γ r).card : ℝ) := by
          rw [pow_succ]
          ring

/-- **Generic doubling transfer**: `Z ⊆ Bohr(Γ,ρY)`, a growth bound
`|Bohr(Γ,ρS)| ≤ C·|Bohr(Γ,r0)|` with `ρY + ρB ≤ ρS`, and a stage-2
ratio `2^{-D}|Bohr(Γ,r0)| ≤ |X|` give `|Z + Bohr(Γ,ρB)| ≤ C·2^D|X|`.
(Sub312 `doubling_of_ratio267` is the case `Z = X`, `C = 2^{D'}`,
`r0 = ρB`; here the growth is measured against the *base* radius
`r0`, which is what iteration from a small radius supplies.) -/
theorem doubling_of_bohr_growth269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r0 ρB ρY ρS C D : ℝ}
    {Z X : Finset G} (hCnn : 0 ≤ C)
    (hZsub : Z ⊆ bohrSet Γ ρY)
    (hS : ((bohrSet Γ ρS).card : ℝ) ≤ C * ((bohrSet Γ r0).card : ℝ))
    (hρle : ρY + ρB ≤ ρS)
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r0).card : ℝ) ≤ (X.card : ℝ)) :
    (((Z ×ˢ bohrSet Γ ρB).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ C * ((2 : ℝ) ^ D * (X.card : ℝ)) := by
  classical
  have hBle : ((bohrSet Γ r0).card : ℝ) ≤ (2 : ℝ) ^ D * (X.card : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ D := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_left hratio hpos.le
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
    simpa using hmul
  have hsub : ((Z ×ˢ bohrSet Γ ρB).image (fun p => p.1 + p.2))
      ⊆ bohrSet Γ ρS :=
    subset_trans (bohr_sum_subset268 hZsub) (bohrSet_mono hρle)
  have hcardle : (((Z ×ˢ bohrSet Γ ρB).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ ((bohrSet Γ ρS).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc (((Z ×ˢ bohrSet Γ ρB).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ ((bohrSet Γ ρS).card : ℝ) := hcardle
    _ ≤ C * ((bohrSet Γ r0).card : ℝ) := hS
    _ ≤ C * ((2 : ℝ) ^ D * (X.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hBle hCnn

/-- **M4 iterated doubling (regular chain)**: one step is Sub316
`doubling_bohr_regular_step268` (`n = 1`, `ρ = r`); in general
`|Y + Bohr(Γ,ρ)| ≤ 2^{D+n}|Y|` whenever `δr + ρ ≤ r(1+δ)^n`, the
`n` geometric radii are regular, and `2^{-D}|Bohr(Γ,r)| ≤ |Y|`.
The containment is `bohr_sum_subset268` (`Y + Bohr(Γ,ρ) ⊆
Bohr(Γ, δr+ρ)`); the growth is `card_bohrSet_pow_dilate_le269`. -/
theorem doubling_bohr_regular_iter269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r δ ρ D : ℝ} {Y : Finset G}
    (hΓcard : 0 < Γ.card) (hδpos : 0 < δ) (hδle : δ ≤ 1 / (100 * (Γ.card : ℝ)))
    (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ))
    (n : ℕ) (hreg : ∀ j, j < n → IsRegularBohr Γ (r * (1 + δ) ^ j))
    (hρle : δ * r + ρ ≤ r * (1 + δ) ^ n) :
    (((Y ×ˢ bohrSet Γ ρ).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + (n : ℝ)) * (Y.card : ℝ) := by
  classical
  have h := doubling_of_bohr_growth269 (Z := Y) (X := Y) (r0 := r) (ρB := ρ)
    (ρY := δ * r) (ρS := r * (1 + δ) ^ n) (C := (2 : ℝ) ^ n) (D := D)
    (by positivity) hYsub
    (card_bohrSet_pow_dilate_le269 hΓcard hδpos hδle n hreg) hρle hratio
  refine le_trans h (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← mul_assoc,
    ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num), add_comm (n : ℝ) D]

/-- **M4 factor-2 via the regular chain (explicit step count)**:
with `δ ≤ 1/(100·#Γ)` (hence `δ ≤ 1`) and `n = ⌈3/δ⌉₊`, Bernoulli
(`one_add_mul_le_pow`) gives `(1+δ)^n ≥ 1 + nδ ≥ 3`, so
`δr + 2r ≤ 3r ≤ r(1+δ)^n` and
`|Y + Bohr(Γ,2r)| ≤ 2^{D+⌈3/δ⌉₊}|Y|`, conditional on regularity at
the `n` geometric radii. The unconditional form is
`doubling_bohr_factor_two269` (covering bound). -/
theorem doubling_bohr_factor_two_regular269 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r δ D : ℝ}
    {Y : Finset G}
    (hΓcard : 0 < Γ.card) (hrpos : 0 < r) (hδpos : 0 < δ)
    (hδle : δ ≤ 1 / (100 * (Γ.card : ℝ)))
    (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ))
    (hreg : ∀ j, j < Nat.ceil (3 / δ) → IsRegularBohr Γ (r * (1 + δ) ^ j)) :
    (((Y ×ˢ bohrSet Γ (2 * r)).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + ((Nat.ceil (3 / δ) : ℕ) : ℝ)) * (Y.card : ℝ) := by
  classical
  set n : ℕ := Nat.ceil (3 / δ) with hndef
  have hd1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by exact_mod_cast hΓcard
  have hδle1 : δ ≤ 1 := by
    have h100 : (1 : ℝ) / (100 * (Γ.card : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos (by norm_num) (by exact_mod_cast hΓcard))]
      linarith [hd1]
    exact le_trans hδle h100
  have hbern : (1 : ℝ) + (n : ℝ) * δ ≤ (1 + δ) ^ n :=
    one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith [hδpos]) n
  have hnδ : (3 : ℝ) ≤ (n : ℝ) * δ := by
    have hceil : (3 : ℝ) / δ ≤ (n : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil hδpos.le
    rw [div_mul_cancel₀ _ hδpos.ne'] at hmul
    linarith [hmul]
  have hn3 : (3 : ℝ) ≤ (1 + δ) ^ n := by linarith [hbern, hnδ]
  have hρle : δ * r + 2 * r ≤ r * (1 + δ) ^ n := by
    calc δ * r + 2 * r = (δ + 2) * r := by ring
      _ ≤ 3 * r := mul_le_mul_of_nonneg_right (by linarith [hδle1]) hrpos.le
      _ ≤ (1 + δ) ^ n * r := mul_le_mul_of_nonneg_right hn3 hrpos.le
      _ = r * (1 + δ) ^ n := by ring
  exact doubling_bohr_regular_iter269 hΓcard hδpos hδle hYsub hratio n hreg hρle

/-- **Iterated covering bound**: `|Bohr(Γ, 2^m ρ₁)| ≤ (10^d)^m
|Bohr(Γ,ρ₁)|` (`d = #Γ`), by induction from in-tree
`card_bohrSet_two_mul_le`; requires the top radius `2^m ρ₁ ≤ 1`
(the in-tree covering bound needs each base radius `≤ 1`, automatic
since they are `≤ 2^{m-1}ρ₁ ≤ 1/2`). No regularity is used. -/
theorem card_bohrSet_two_pow_mul_le269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {ρ₁ : ℝ} (hρ₁pos : 0 < ρ₁) :
    ∀ m : ℕ, (2 : ℝ) ^ m * ρ₁ ≤ 1 →
      ((bohrSet Γ ((2 : ℝ) ^ m * ρ₁)).card : ℝ)
        ≤ ((10 : ℝ) ^ Γ.card) ^ m * ((bohrSet Γ ρ₁).card : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hle
    have hle_m : (2 : ℝ) ^ m * ρ₁ ≤ 1 := by
      have hstep : (2 : ℝ) ^ m * ρ₁ ≤ (2 : ℝ) ^ (m + 1) * ρ₁ := by
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m * ρ₁ :=
          mul_nonneg (pow_nonneg (by norm_num) _) hρ₁pos.le
        calc (2 : ℝ) ^ m * ρ₁ = ((2 : ℝ) ^ m * ρ₁) * 1 := by ring
          _ ≤ ((2 : ℝ) ^ m * ρ₁) * 2 :=
              mul_le_mul_of_nonneg_left (by norm_num) hnn
          _ = (2 : ℝ) ^ (m + 1) * ρ₁ := by rw [pow_succ]; ring
      exact le_trans hstep hle
    have hIH := ih hle_m
    have hcov := card_bohrSet_two_mul_le (Γ := Γ) (ρ := (2 : ℝ) ^ m * ρ₁)
      (mul_pos (pow_pos (by norm_num) _) hρ₁pos) hle_m
    have heq : (2 : ℝ) ^ (m + 1) * ρ₁ = 2 * ((2 : ℝ) ^ m * ρ₁) := by
      rw [pow_succ]
      ring
    rw [heq]
    calc ((bohrSet Γ (2 * ((2 : ℝ) ^ m * ρ₁))).card : ℝ)
        ≤ (10 : ℝ) ^ Γ.card * ((bohrSet Γ ((2 : ℝ) ^ m * ρ₁)).card : ℝ) := hcov
      _ ≤ (10 : ℝ) ^ Γ.card
          * (((10 : ℝ) ^ Γ.card) ^ m * ((bohrSet Γ ρ₁).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hIH (by positivity)
      _ = ((10 : ℝ) ^ Γ.card) ^ (m + 1) * ((bohrSet Γ ρ₁).card : ℝ) := by
          rw [pow_succ]
          ring

/-- `(10^d)^m ≤ 2^{4dm}` (nat-casted exponent): `10 ≤ 16 = 2^4`. -/
theorem ten_pow_card_le269 {d m : ℕ} :
    ((10 : ℝ) ^ d) ^ m ≤ (2 : ℝ) ^ ((4 * d * m : ℕ) : ℝ) := by
  rw [Real.rpow_natCast]
  calc ((10 : ℝ) ^ d) ^ m ≤ ((16 : ℝ) ^ d) ^ m :=
        pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) d) m
    _ = (2 : ℝ) ^ (4 * d * m) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring

/-- **M4 full doubling via covering (unconditional)**:
`Y ⊆ Bohr(Γ,δr)`, `ρ ≤ 2^m r`, `δ ≤ 2^m`, `2^{m+1}r ≤ 1`, and
`2^{-D}|Bohr(Γ,r)| ≤ |Y|` give
`|Y + Bohr(Γ,ρ)| ≤ 2^{D+4d(m+1)}|Y|` with `d = #Γ` — `D'` explicit
in `(D, d, m)`, `m ≈ log₂(ρ/r)`. The containment radius is
`δr + ρ ≤ 2^{m+1}r`, grown by `card_bohrSet_two_pow_mul_le269`
(no regularity chain hypothesis, unlike the regular iteration). -/
theorem doubling_bohr_cover269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r ρ δ D : ℝ} {Y : Finset G}
    (hrpos : 0 < r) (_hδpos : 0 < δ)
    (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ))
    (m : ℕ) (hρle : ρ ≤ (2 : ℝ) ^ m * r) (hδle_m : δ ≤ (2 : ℝ) ^ m)
    (hlem : (2 : ℝ) ^ (m + 1) * r ≤ 1) :
    (((Y ×ˢ bohrSet Γ ρ).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + 4 * (Γ.card : ℝ) * ((m : ℝ) + 1)) * (Y.card : ℝ) := by
  classical
  have hCbound : ((10 : ℝ) ^ Γ.card) ^ (m + 1)
      ≤ (2 : ℝ) ^ (4 * (Γ.card : ℝ) * ((m : ℝ) + 1)) := by
    have hcast : ((4 * Γ.card * (m + 1) : ℕ) : ℝ)
        = 4 * (Γ.card : ℝ) * ((m : ℝ) + 1) := by
      push_cast
      ring
    rw [← hcast]
    exact ten_pow_card_le269
  have hS : ((bohrSet Γ ((2 : ℝ) ^ (m + 1) * r)).card : ℝ)
      ≤ ((10 : ℝ) ^ Γ.card) ^ (m + 1) * ((bohrSet Γ r).card : ℝ) :=
    card_bohrSet_two_pow_mul_le269 hrpos (m + 1) hlem
  have hρle' : δ * r + ρ ≤ (2 : ℝ) ^ (m + 1) * r := by
    have h1 : δ * r ≤ (2 : ℝ) ^ m * r :=
      mul_le_mul_of_nonneg_right hδle_m hrpos.le
    calc δ * r + ρ ≤ (2 : ℝ) ^ m * r + (2 : ℝ) ^ m * r := add_le_add h1 hρle
      _ = (2 : ℝ) ^ (m + 1) * r := by rw [pow_succ]; ring
  have hgen := doubling_of_bohr_growth269 (Z := Y) (X := Y) (r0 := r) (ρB := ρ)
    (ρY := δ * r) (ρS := (2 : ℝ) ^ (m + 1) * r)
    (C := ((10 : ℝ) ^ Γ.card) ^ (m + 1)) (D := D)
    (by positivity) hYsub hS hρle' hratio
  calc (((Y ×ˢ bohrSet Γ ρ).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ ((10 : ℝ) ^ Γ.card) ^ (m + 1)
        * ((2 : ℝ) ^ D * (Y.card : ℝ)) := hgen
    _ ≤ (2 : ℝ) ^ (4 * (Γ.card : ℝ) * ((m : ℝ) + 1))
        * ((2 : ℝ) ^ D * (Y.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hCbound
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
    _ = (2 : ℝ) ^ (D + 4 * (Γ.card : ℝ) * ((m : ℝ) + 1)) * (Y.card : ℝ) := by
        rw [← mul_assoc,
          ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
          add_comm (4 * (Γ.card : ℝ) * ((m : ℝ) + 1)) D]

/-- **M4 factor-2 doubling (covering form)**: for `ρ ≤ 2r`,
`δ ≤ 2`, `4r ≤ 1`: `|Y + Bohr(Γ,ρ)| ≤ 2^{D+8d}|Y|`, `d = #Γ`
(the `m = 1` case of `doubling_bohr_cover269`; `10^{2d} ≤ 2^{8d}`
crude via `10 ≤ 16`). In particular `ρ = 2r` is allowed. -/
theorem doubling_bohr_factor_two269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r ρ δ D : ℝ} {Y : Finset G}
    (hrpos : 0 < r) (hδpos : 0 < δ)
    (hYsub : Y ⊆ bohrSet Γ (δ * r))
    (hratio : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (Y.card : ℝ))
    (hρle : ρ ≤ 2 * r) (hδle2 : δ ≤ 2) (h4r : 4 * r ≤ 1) :
    (((Y ×ˢ bohrSet Γ ρ).image (fun p => p.1 + p.2)).card : ℝ)
      ≤ (2 : ℝ) ^ (D + 8 * (Γ.card : ℝ)) * (Y.card : ℝ) := by
  classical
  have hρle1 : ρ ≤ (2 : ℝ) ^ 1 * r := by simpa using hρle
  have hδle1 : δ ≤ (2 : ℝ) ^ 1 := by simpa using hδle2
  have hlem : (2 : ℝ) ^ (1 + 1) * r ≤ 1 := by
    have e : (2 : ℝ) ^ (1 + 1) * r = 4 * r := by norm_num
    rw [e]
    exact h4r
  have h := doubling_bohr_cover269 hrpos hδpos hYsub hratio 1 hρle1 hδle1 hlem
  have hexp : (4 * (Γ.card : ℝ) * (((1 : ℕ) : ℝ) + 1)) = 8 * (Γ.card : ℝ) := by
    push_cast
    ring
  rwa [hexp] at h

/-- **Regular-dilate choice in the `η ∈ [δ²/2, δ²]` window**:
in-tree `exists_isRegularBohr_dilate` at the nominal radius `δ²ρ`
gives a regular radius `r ∈ [δ²ρ/2, δ²ρ]` (report M4(ii); the
window is for the multiplier `δ²` applied to the outer radius). -/
theorem exists_regular_eta_window269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {ρ δ : ℝ}
    (hρpos : 0 < ρ) (hρle : ρ ≤ 2) (hδpos : 0 < δ) (hδle : δ ≤ 1) :
    ∃ r : ℝ, δ ^ 2 * ρ / 2 ≤ r ∧ r ≤ δ ^ 2 * ρ ∧ IsRegularBohr Γ r := by
  classical
  have hδ2le : δ ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ hδpos.le hδle 2
    simpa using h
  obtain ⟨r, hr1, hr2, hreg⟩ := exists_isRegularBohr_dilate (Γ := Γ)
    (ρ := δ ^ 2 * ρ) (mul_pos (pow_pos hδpos 2) hρpos)
    (by calc δ ^ 2 * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hδ2le hρpos.le
      _ ≤ 2 := by linarith [hρle])
  exact ⟨r, hr1, hr2, hreg⟩

/-- Containment for a sum of two subsets of Bohr sets
(`add_mem_bohrSet` pointwise; the two-set analogue of Sub316
`bohr_sum_subset268`, whose second factor is a Bohr set). -/
theorem bohr_sum_subset269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {a b : ℝ} {X Y : Finset G}
    (hXsub : X ⊆ bohrSet Γ a) (hYsub : Y ⊆ bohrSet Γ b) :
    ((X ×ˢ Y).image (fun p => p.1 + p.2)) ⊆ bohrSet Γ (a + b) := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  exact add_mem_bohrSet (hXsub hp1) (hYsub hp2)

set_option maxHeartbeats 400000 in
/-- **M4 second doubling** (report M4(iii);
`Stage3AssemblyGap810` second conjunct shape): with
`X + Y ⊆ Bohr(Γ,s)` (e.g. `bohr_sum_subset269` from
`X ⊆ Bohr(Γ,a)`, `Y ⊆ Bohr(Γ,b)`), a growth bound
`|Bohr(Γ,s+ρ)| ≤ C|Bohr(Γ,r)|`, and the stage-2 ratio for `X`
(`2^{-D}|Bohr(Γ,r)| ≤ |X|`, from
`(1/2)·2^{-2dk'} ≤ |X|/|C|` once `|Bohr(Γ,r)| ≤ |C|` is
identified), `|X + Y + Bohr(Γ,ρ)| ≤ C·2^D|X|`. Instantiating `C`
by `card_bohrSet_pow_dilate_le269` / `card_bohrSet_two_pow_mul_le269`
gives the `2^{O(dk)}` form with `D = 2dk'+1`. -/
theorem doubling_second_bohr269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {r ρ s C D : ℝ}
    {X Y : Finset G} (hCnn : 0 ≤ C)
    (hXYsub : ((X ×ˢ Y).image (fun p => p.1 + p.2)) ⊆ bohrSet Γ s)
    (hS : ((bohrSet Γ (s + ρ)).card : ℝ)
      ≤ C * ((bohrSet Γ r).card : ℝ))
    (hratioX : (2 : ℝ) ^ (-D) * ((bohrSet Γ r).card : ℝ) ≤ (X.card : ℝ)) :
    (((((X ×ˢ Y).image (fun p => p.1 + p.2)) ×ˢ bohrSet Γ ρ).image
        (fun p => p.1 + p.2)).card : ℝ)
      ≤ C * ((2 : ℝ) ^ D * (X.card : ℝ)) := by
  set Z : Finset G := (X ×ˢ Y).image (fun p => p.1 + p.2) with hZdef
  exact doubling_of_bohr_growth269 (Z := Z) (X := X) (r0 := r) (ρB := ρ)
    (ρY := s) (ρS := s + ρ) (C := C) (D := D)
    hCnn hXYsub hS le_rfl hratioX

/-! ## §2. M5: stage-2 pairs, the η-fit, and the specific stage-3 input -/

/-- **Stage-2 pair with ratios retained** (fixed `Bδ, C, d, k'`):
the conclusion shape of Sub312 `stage2_ratio267`
(`X ⊆ C`, `Y ⊆ Bδ`, trigger, and both Cor. 4.13 relative-density
ratios `½·2^{-2dk'}`), with the unused `k ≤ k'` clause dropped. -/
def Stage2Pair269 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (ε0 : ℝ) (Bδ C X Y : Finset G) (d : ℝ) (k' : ℕ) : Prop :=
  X ⊆ C ∧ Y ⊆ Bδ ∧ X.Nonempty ∧ Y.Nonempty ∧
    innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8 ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      ≤ (Y.card : ℝ) / (Bδ.card : ℝ) ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      ≤ (X.card : ℝ) / (C.card : ℝ)

/-- **Stage-2-shaped pair**: a pair arising from some
`stage2_ratio267` application, together with the stage-1 card
comparison `|Bδ| ≤ |C|` (supplied by `stage1_strong269`; the weak
stage-1 existential drops it). Uniformity-as-needed in M5 is
quantification over these pairs only. -/
def Stage2Shape269 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (ε0 : ℝ) (X Y : Finset G) : Prop :=
  ∃ (d : ℝ) (k' : ℕ) (Bδ C : Finset G),
    Stage2Pair269 A ε0 Bδ C X Y d k' ∧ (Bδ.card : ℝ) ≤ (C.card : ℝ)

/-- `stage2_ratio267` output, packaged as `Stage2Shape269`
(given the stage-1 comparison `|Bδ| ≤ |C|`). -/
theorem stage2Shape_of_stage2_ratio269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {ε0 : ℝ} (hε0pos : 0 < ε0) (hε01 : ε0 ≤ 1)
    {Bδ C : Finset G} (hBδ : Bδ.Nonempty) (hC : C.Nonempty)
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hnorm : 1 + 2 * (ε0 / 4) ≤ knormLoc261
        (convR260 (densR259 Bδ) (densR259 C)) (starDens259 A) k) :
    ∃ X Y : Finset G, Stage2Shape269 A ε0 X Y ∧ X ⊆ C ∧ Y ⊆ Bδ := by
  obtain ⟨d, k', X, Y, hXC, hYBδ, hX, hY, _hk'ge, htrig, hratioY, hratioX⟩ :=
    stage2_ratio267 hA hk hε0pos hε01 hBδ hC hnorm
  exact ⟨X, Y, ⟨d, k', Bδ, C, ⟨hXC, hYBδ, hX, hY, htrig, hratioY, hratioX⟩,
    hBC⟩, hXC, hYBδ⟩

/-- **Stage-2 η lower bound**: for a stage-2 pair (with
`|Bδ| ≤ |C|`), `η = |X|/|Y| ≥ 2^{-(2dk'+1)}`, via Sub312
`eta_ge267` (with `q = ½·2^{-2dk'}`) and `stage2_q267`.
Contrast `eta_ge_card_inv268` (arbitrary pairs: only `1/|G|`). -/
theorem eta_ge_of_stage2Pair269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {ε0 : ℝ} {Bδ C X Y : Finset G} {d : ℝ}
    {k' : ℕ}
    (hpair : Stage2Pair269 A ε0 Bδ C X Y d k')
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ)) :
    (2 : ℝ) ^ (-(2 * d * (k' : ℝ) + 1)) ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  obtain ⟨_hXC, hYBδ, hX, hY, _htrig, _hratioY, hratioX⟩ := hpair
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨x, _hXC hx⟩
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hCne
  have hqnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have hXq : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ)))
      * (C.card : ℝ) ≤ (X.card : ℝ) := (le_div_iff₀ hCpos).mp hratioX
  have h := eta_ge267 hqnn hY hYBδ hBC hXq
  rwa [stage2_q267 d k'] at h

/-- **M5 fit from stage-2 data**: under `2dk' + 1 ≤ ⌊d0⌋₊`, a
stage-2 pair has `Dpar` with `(Dpar:ℝ) ≤ d0` and
`2^{-Dpar} ≤ |X|/|Y|` — exactly the `hηfit` hypothesis of Sub316
`stage3_core268` (with `(Mm, Ll) = (X, Y)`) and the `hDpar` clause;
via `eta_ge_of_stage2Pair269` and Sub316 `exists_Dpar_iff268`.
The fit inequality itself is the remaining stage-2 input flagged
in Sub316 M3 (`2dk'+1 ≤ ⌊d0⌋₊` is not automatic from `d ≤ d0+1`). -/
theorem exists_Dpar_of_stage2Pair269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {ε0 : ℝ} {Bδ C X Y : Finset G} {d : ℝ}
    {k' : ℕ} {d0 : ℝ}
    (hpair : Stage2Pair269 A ε0 Bδ C X Y d k')
    (hBC : (Bδ.card : ℝ) ≤ (C.card : ℝ)) (hd0 : 0 ≤ d0)
    (hfit : 2 * d * (k' : ℝ) + 1 ≤ (Nat.floor d0 : ℝ)) :
    ∃ D : ℕ, (D : ℝ) ≤ d0 ∧ (1 : ℝ) / (2 : ℝ) ^ D
      ≤ (X.card : ℝ) / (Y.card : ℝ) := by
  have heta := eta_ge_of_stage2Pair269 hpair hBC
  refine (exists_Dpar_iff268 hd0).mpr ?_
  have e1 : (1 : ℝ) / (2 : ℝ) ^ (Nat.floor d0)
      = (2 : ℝ) ^ (-(Nat.floor d0 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rw [e1]
  refine le_trans ?_ heta
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hfit])

/-- **Stage 1 with the card comparison retained**: Sub291
`stage1_of_isRegular263` reproved with `|Bδ| ≤ |C|` added
(`Bδ = Bohr(Γ,ηρ) ⊆ Bohr(Γ,ρ)`, `C` a bijective image of
`Bohr(Γ,ρ)`; `η = ε0/(400·#Γ) ≤ 1`). The in-tree weak existential
`stage1_and_stage2_of_isRegular263` drops this clause, which the
η-fit (`eta_ge267`) consumes. -/
theorem stage1_strong269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    {Γ : Finset (AddChar G ℂ)} {ρ ε0 : ℝ} {k : ℕ}
    (hρ : 0 ≤ ρ) (hΓ : 1 ≤ Γ.card) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hnorm : 1 + ε0 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ))
      (starDens259 A) k) :
    ∃ Bδ C : Finset G, Bδ.Nonempty ∧ C.Nonempty
      ∧ 1 + ε0 / 2 ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A) k ∧ (Bδ.card : ℝ) ≤ (C.card : ℝ) := by
  classical
  set r : ℝ := (Γ.card : ℝ) with hrdef
  have hrpos : (0 : ℝ) < r := by
    rw [hrdef]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 1) hΓ)
  set η : ℝ := ε0 / (400 * r) with hηdef
  have hηpos : 0 < η := by
    rw [hηdef]
    exact div_pos hε0 (mul_pos (by norm_num) hrpos)
  have hηle : η ≤ 1 / (100 * r) := by
    have heq : (1 : ℝ) / (100 * r) = 4 / (400 * r) := by
      field_simp
      ring
    rw [hηdef, heq]
    have hpos400 : (0 : ℝ) < 400 * r := mul_pos (by norm_num) hrpos
    rw [div_le_div_iff_of_pos_right hpos400]
    linarith
  have hloss_eq : 100 * η * r = ε0 / 4 := by
    rw [hηdef]
    field_simp
    ring
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  obtain ⟨θ, _hθmem, hnormθ⟩ :=
    stage1_package_of_smoothing263 hA hρ hηpos.le hk hε0.le
      (by rw [hloss_eq]; linarith) (by rw [hloss_eq]; linarith)
      hnorm
      (fun f hf => cor710_of_isRegular262 hρ hηpos hηle hreg hf)
      (pow_gap263 hε0.le hε1 hk (by rw [hloss_eq]; linarith)
        (by rw [hloss_eq]))
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrdef]
    exact_mod_cast hΓ
  have hηle1 : η ≤ 1 := by
    rw [hηdef, div_le_one (mul_pos (by norm_num) hrpos)]
    linarith [hε1, hr1]
  have hCcard : (((bohrSet Γ ρ).image (fun b => θ - b)).card : ℝ)
      = ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn
      (s := bohrSet Γ ρ) (f := fun b => θ - b) (by
        intro a _ b _ hab
        have hab' : θ - a = θ - b := hab
        have h2 := congrArg (fun x : G => θ - x) hab'
        have e1 : θ - (θ - a) = a := by abel
        have e2 : θ - (θ - b) = b := by abel
        rw [e1, e2] at h2
        exact h2)
  have hBδle : ((bohrSet Γ (η * ρ)).card : ℝ)
      ≤ ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (bohrSet_mono (by
      calc η * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hηle1 hρ
        _ = ρ := one_mul _))
  refine ⟨bohrSet Γ (η * ρ), (bohrSet Γ ρ).image (fun b => θ - b),
    ⟨0, zero_mem_bohrSet (mul_nonneg hηpos.le hρ)⟩, hB0ne.image _, hnormθ, ?_⟩
  rw [hCcard]
  exact hBδle

/-- **Stage-3 input, specific form**: the `Stage3Input810`
conclusion required only for stage-2-shaped pairs
(`Stage2Shape269`), at the same fixed `rbound, sbound`. This is
strictly weaker than Sub294 `Stage3Input810` (∀ trigger pairs),
which Sub316 `stage3Input810_of_uniform268` shows would need a
uniform per-pair construction — unavailable since arbitrary pairs
fail the `Dpar ≤ d0` fit (`eta_ge_card_inv268`). -/
def Stage3InputSpecific269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G) (_k : ℕ) (ε0 rbound sbound : ℝ) : Prop :=
  ∀ {X Y : Finset G}, Stage2Shape269 A ε0 X Y
    → innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8
    → ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
        ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
        ∧ sbound ≤ (P.card : ℝ)
        ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
            ∧ P'.Nonempty
            ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
                ≤ (ε0 / 4) / 4

/-- **Per-pair stage-3 package** (conditional form of M1a):
a proper progression `P ⊆ B'` with rank/size bounds and pointwise
invariance of `subInd262 A (ε0/4)` under `B'`-shifts at scale
`e ≤ (ε0/4)/8`, plus the trigger bound, gives the
`Stage3Input810` conclusion for that pair, via Sub316
`stage3_translate_package268`. The invariance hypothesis is the
exact M1a bridge (Sub316 `stage3_core268` exports invariance of
the complex indicator triple `F₀`, not of `subInd262`). -/
theorem stage3Input_pair269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B X Y B' : Finset G} {ε0 e rbound sbound : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8)
    (hcore : ∃ (P : Finset G) (r' : ℕ) (θ' : G), IsProperProg262 P r'
      ∧ P.Nonempty ∧ P ⊆ B' ∧ P ⊆ B.image (fun β => β + θ')
      ∧ (r' : ℝ) ≤ rbound ∧ sbound ≤ (P.card : ℝ)
      ∧ (∀ t ∈ B', ∀ x, |subInd262 A (ε0 / 4) (x + t)
          - subInd262 A (ε0 / 4) x| ≤ e))
    (he : e ≤ (ε0 / 4) / 8) :
    ∃ P : Finset G, ∃ r' : ℕ, ∃ θ' : G, IsProperProg262 P r'
      ∧ P ⊆ B.image (fun β => β + θ') ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t)
          ∧ P'.Nonempty
          ∧ innerExp259 (densR259 P') (subInd262 A (ε0 / 4))
              ≤ (ε0 / 4) / 4 := by
  obtain ⟨P, r', θ', hprog, hPne, hPsubB', hPsub, hrank, hsize, hinv⟩ := hcore
  obtain ⟨P', t, hP'eq, hP'ne, hP'inner⟩ :=
    stage3_translate_package268 hPne hX hY hPsubB' htrig hinv
  refine ⟨P, r', θ', hprog, hPsub, hrank, hsize, P', t, hP'eq, hP'ne, ?_⟩
  refine le_trans hP'inner ?_
  linarith [he]

/-- **`stage3Input810_from_stage2`**: the specific stage-3 input
from a per-pair core package available for every stage-2-shaped
pair. What remains to discharge the core package from Sub316
`stage3_core268` in the product-group setting: (i) `P ⊆ B'` with
`B' = Bohr(Γ₀∪Δ,ρ')`, properness, and the record rank bound are
exported by `stage3_core268`; (ii) `sbound ≤ |P|` is the Prop. 7.7
size under the M2 `hlog` hypothesis
(`sbound_le_of_exponent_domination268`); (iii) pointwise
`subInd262`-invariance over `B'` is the M1a bridge. The `Dpar` fit
feeding `stage3_core268` is `exists_Dpar_of_stage2Pair269`. -/
theorem stage3Input810_from_stage2_269 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {A B : Finset G} {k : ℕ}
    {ε0 e rbound sbound : ℝ} (he : e ≤ (ε0 / 4) / 8)
    (hcore : ∀ {X Y : Finset G}, Stage2Shape269 A ε0 X Y →
      ∃ (B' P : Finset G) (r' : ℕ) (θ' : G), IsProperProg262 P r'
        ∧ P.Nonempty ∧ P ⊆ B' ∧ P ⊆ B.image (fun β => β + θ')
        ∧ (r' : ℝ) ≤ rbound ∧ sbound ≤ (P.card : ℝ)
        ∧ (∀ t ∈ B', ∀ x, |subInd262 A (ε0 / 4) (x + t)
            - subInd262 A (ε0 / 4) x| ≤ e)) :
    Stage3InputSpecific269 A B k ε0 rbound sbound := by
  intro X Y hshape htrig
  obtain ⟨B', P, r', θ', hprog, hPne, hPsubB', hPsub, hrank, hsize, hinv⟩ :=
    hcore hshape
  obtain ⟨d, k', Bδ, C, hpair, _hBC⟩ := hshape
  obtain ⟨_hXC, _hYBδ, hX, hY, _ht, _hrY, _hrX⟩ := hpair
  exact stage3Input_pair269 (B' := B') hX hY htrig
    ⟨P, r', θ', hprog, hPne, hPsubB', hPsub, hrank, hsize, hinv⟩ he

/-- **Lemma 8.4 from the specific stage-3 input (consumption
bypass)**: Sub288 `lemma84_of_inputs262` — the theorem Sub302
`step265` applies at its lines 995–1002 (via
`stage1_and_stage2_of_isRegular263` + `h.hB3stage3`) — quantifies
`hstage3` over all trigger pairs, but its proof instantiates
stage 3 exactly once: at the pair `(X,Y)` produced by stage 2 from
the stage-1 pair `(Bδ,C)` (Sub288 lines 679–684). This reproof
instead applies the ratio-retaining `stage2_ratio267` to the
(strengthened, `stage1_strong269`-shaped) stage-1 pair and the
specific input `Stage3InputSpecific269` only at that pair; the
density-increment steps are Sub288's (§§2–3, lines 685–710).
Hence `step265` consumes the specific form: replacing the
`hB3stage3` field conclusion `Stage3Input810` by
`Stage3InputSpecific269` (with its `rbound/sbound` bounds kept)
leaves the rest of `step265` unchanged after this one application. -/
theorem lemma84_of_stage2_specific269 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A B : Finset G} (hA : A.Nonempty) (_hB : B.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {ε0 : ℝ} (hε0pos : 0 < ε0) (hε01 : ε0 ≤ 1)
    {rbound sbound : ℝ}
    (hstage1 : ∃ Bδ C : Finset G, Bδ.Nonempty ∧ C.Nonempty
      ∧ 1 + ε0 / 2 ≤ knormLoc261 (convR260 (densR259 Bδ) (densR259 C))
          (starDens259 A) k ∧ (Bδ.card : ℝ) ≤ (C.card : ℝ))
    (hspec : Stage3InputSpecific269 A B k ε0 rbound sbound) :
    ∃ P : Finset G, ∃ r' : ℕ, ∃ θ : G, IsProperProg262 P r'
      ∧ P ⊆ B.image (fun β => β + θ) ∧ (r' : ℝ) ≤ rbound
      ∧ sbound ≤ (P.card : ℝ)
      ∧ (1 + ε0 / 8) * ((A.card : ℝ) / (Fintype.card G : ℝ))
          ≤ ((A ∩ P).card : ℝ) / (P.card : ℝ) := by
  classical
  obtain ⟨Bδ, C, hBδ, hC, hCnorm, hBC⟩ := hstage1
  have h2ε : (1 : ℝ) + 2 * (ε0 / 4) = 1 + ε0 / 2 := by ring
  obtain ⟨X, Y, hshape, _hXC, _hYBδ⟩ :=
    stage2Shape_of_stage2_ratio269 hA hk hε0pos hε01 hBδ hC hBC
      (by rw [h2ε]; exact hCnorm)
  have hshape' := hshape
  obtain ⟨d, k', Bδ', C', hpair, _hBC'⟩ := hshape
  obtain ⟨_hXC2, _hYB2, hX, hY, htrig, _hrY, _hrX⟩ := hpair
  obtain ⟨P, r', θ', hprog, hPsub, hrank, hsize, P', t, hP'eq, hP'ne,
    hP'inner⟩ := hspec hshape' htrig
  have hε0' : (0 : ℝ) ≤ ε0 / 4 := by linarith
  have hε1' : ε0 / 4 ≤ 1 := by linarith
  have hstar := inner_star_ge_of_inner_ind_le262 hA hP'ne hε0' hε1' hP'inner
  have heq8 : (ε0 / 4) / 2 = ε0 / 8 := by ring
  obtain ⟨b, _hbA, hb⟩ := exists_translate_density_ge262 hA hP'ne
    (η := ε0 / 8) (by rw [← heq8]; exact hstar)
  have hprog' : IsProperProg262 P' r' := by
    rw [hP'eq]
    exact hprog.translate262 t
  have hcP' : (P'.card : ℝ) = (P.card : ℝ) := by
    rw [hP'eq]
    exact_mod_cast card_image_add262 P t
  have hcP'' : ((P'.image (fun p => p + b)).card : ℝ) = (P'.card : ℝ) := by
    exact_mod_cast card_image_add262 P' b
  have hP''ne : (P'.image (fun p => p + b)).Nonempty := hP'ne.image _
  have hP''pos : (0 : ℝ) < ((P'.image (fun p => p + b)).card : ℝ) :=
    cardA_posR259 hP''ne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := cardG_posR259 (G := G)
  refine ⟨P'.image (fun p => p + b), r', θ' + (t + b),
    hprog'.translate262 b, ?_, hrank, ?_, ?_⟩
  · rw [hP'eq]
    exact prog_subset_translate262 hPsub
  · rw [hcP'', hcP']
    exact hsize
  · rw [← mul_div_assoc, div_le_div_iff₀ hGpos hP''pos, hcP'']
    exact hb

end Erdos787Analytic.Sub321M45

#print axioms Erdos787Analytic.Sub321M45.card_bohrSet_pow_dilate_le269
#print axioms Erdos787Analytic.Sub321M45.doubling_bohr_regular_iter269
#print axioms Erdos787Analytic.Sub321M45.doubling_bohr_factor_two_regular269
#print axioms Erdos787Analytic.Sub321M45.card_bohrSet_two_pow_mul_le269
#print axioms Erdos787Analytic.Sub321M45.doubling_bohr_cover269
#print axioms Erdos787Analytic.Sub321M45.doubling_bohr_factor_two269
#print axioms Erdos787Analytic.Sub321M45.exists_regular_eta_window269
#print axioms Erdos787Analytic.Sub321M45.doubling_second_bohr269
#print axioms Erdos787Analytic.Sub321M45.stage2Shape_of_stage2_ratio269
#print axioms Erdos787Analytic.Sub321M45.eta_ge_of_stage2Pair269
#print axioms Erdos787Analytic.Sub321M45.exists_Dpar_of_stage2Pair269
#print axioms Erdos787Analytic.Sub321M45.stage1_strong269
#print axioms Erdos787Analytic.Sub321M45.stage3Input_pair269
#print axioms Erdos787Analytic.Sub321M45.stage3Input810_from_stage2_269
#print axioms Erdos787Analytic.Sub321M45.lemma84_of_stage2_specific269
