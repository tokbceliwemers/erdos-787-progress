import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub171Hp1Int
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.MidpointCount

/-!
# Sub184: StageProdExp181 is false ∀-tuple; produced tuples are not stage unions

Scratch only: `C:\Temp\opencode\sub184_stageprod.lean`. All proofs complete.

Verbatim copies from `Sub181HtHrep` (tree file
`proofs/analytic/Erdos787Analytic/Sub181HtHrep.lean`, identical to
`C:\Temp\opencode\sub181_ht_hrep.lean`; its tree `.olean` was absent at run
time, so the blocks are copied verbatim into this scratch namespace):
Part 1 (`nine_log_le_181` … `sub80_with_ht181`), `StageUnion181`,
`hp1_Mdbl_of_stageUnion181`, `hp1_exp_of_stageUnion181`,
`stageUnion_card_ge181`, `ExtStageOrSmall181`, `StageProdExp181`,
`StageProdMdbl181`.

## Findings (details in section comments below)

1. `StageProdExp181`/`StageProdMdbl181` as ∀-tuple statements are FALSE:
   the singleton tuple `Xp = X'' = {1}`, `N = 1` satisfies every Sub87
   hypothesis (for `2 ≤ oneThirteenthScale x`, so `Dd kf ≥ 1`) but
   `|X''| = 1 < 1620 ≤ |stage union|`.  Also `ExtStageOrSmall181` alone is
   false ∀-tuple (interval-evens example, `0 ∈` preimage).
2. `hP1_171` (Mdbl² form) as ∀-tuple is FALSE: Behrend sphere in
   `ZMod p` (in-tree `Sub56PairEnergyDirect.sphereSet`, dimension 8,
   digit bound `b ≈ √(Dd/2048)`), lifted to `ℤ`, has
   `midRepSum44 = |S|`, doubling `≤ Dd kf · |S|`, but `|S| > (Mdbl kf)^2`.
   In-tree `density_obstruction171` and Sub64 `midAvg44_false_instance`
   do NOT state this (see §3 comments for exact mismatch); the
   Sub56PairEnergyDirect `exists_counterexample` also does not (its
   doubling constant `M` is uncontrolled).
3. `hRep171` as ∀-tuple is FALSE: for `S = {0} ∪ T' ∪ 2T'` (shifted sphere)
   the prefix `(0)` is good, `Ext(0) = {0} ∪ 2T'`, `midRepSum44 (Ext) = |Ext|`,
   `|Ext| > (Mdbl kf)^2`.
4. Assembly-produced tuples: the Sub166/Sub87 chain produces, after the
   Sub80 stage failure at a SINGLE stage `i`
   (`X = stageCandidate Z i Sfail`, `Y = Z i`), an SSV set
   `Xp ⊆ Y0 ∩ X`, and then `X''` is a half-interval (dilated-mod-`q`)
   subset of `Xp` from Beker/Ruzsa — NOT a union of stageCandidates over
   `2 ≤ i ≤ t`.  `StageUnion181` + `ExtStageOrSmall181` for produced
   tuples is therefore not provable from the produced package; the
   weakest correct replacement (§5) restricts `hP1`/`hRep` to
   `ProducedTuple184` tuples (the exact retained-witness package) and
   reproves the final bound in that form.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub184StageProd

/-! ## Part 1a: elementary log bootstrap -/

theorem nine_log_le_181 {L : ℝ} (hL : 0 < L) :
    9 * Real.log L ≤ 9 * L / 32 + 36 := by
  have h32 : Real.log L = Real.log 32 + Real.log (L / 32) := by
    rw [← Real.log_mul (by norm_num : (32 : ℝ) ≠ 0)
      (div_pos hL (by norm_num)).ne']
    congr 1
    ring
  have hlog32 : Real.log (32 : ℝ) ≤ 5 := by
    have heq : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [heq]
    linarith
  have hlogL32 : Real.log (L / 32) ≤ L / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [h32]
  linarith

theorem log_le_seventy_181 {L K : ℝ} (hL : 0 < L) (hK : 0 < K) (hK1 : 1 ≤ K)
    (h : Real.exp L ≤ 8192 * K ^ 13 * L ^ 9) : L ≤ 70 * K := by
  have hlog := Real.log_le_log (Real.exp_pos L) h
  rw [Real.log_exp] at hlog
  have hRHS : Real.log (8192 * K ^ 13 * L ^ 9)
      = Real.log 8192 + 13 * Real.log K + 9 * Real.log L := by
    rw [Real.log_mul (mul_ne_zero (by norm_num : (8192 : ℝ) ≠ 0)
        (pow_ne_zero 13 hK.ne'))
        (pow_ne_zero 9 hL.ne'),
      Real.log_mul (by norm_num : (8192 : ℝ) ≠ 0) (pow_ne_zero 13 hK.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h8192 : Real.log (8192 : ℝ) ≤ 13 := by
    have heq : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
      rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    rw [heq]
    linarith
  have hlogK : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK
  have h9 := nine_log_le_181 hL
  rw [hRHS] at hlog
  linarith

theorem scale_pow13_181 {x : ℝ} (hx : 0 < x) (hlogx : 0 < Real.log x) :
    (oneThirteenthScale x) ^ 13
      = (1 / 2 : ℝ) ^ 13 * x * ((Real.log x) ^ 9)⁻¹ := by
  unfold oneThirteenthScale
  rw [mul_pow, mul_pow, scale_pow_thirteen hx, log_pow_thirteen hlogx]

/-- `x ≤ kf^300` for `kf = ⌊oneThirteenthScale x⌋₊`, from `scale < kf+1`. -/
theorem x_le_kf_pow300_181 {x : ℝ} (hx0 : 0 < x) (hlogx : 0 < Real.log x)
    (hscale2 : 2 ≤ oneThirteenthScale x) :
    x ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 300 := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  set K : ℝ := (kf : ℝ) + 1 with hKdef
  set L : ℝ := Real.log x with hLdef
  have hk2 : 2 ≤ kf := Nat.le_floor hscale2
  have hkfR2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
  have hscale_lt : oneThirteenthScale x < K := Nat.lt_floor_add_one _
  have hscale_nn : 0 ≤ oneThirteenthScale x :=
    oneThirteenthScale_nonneg hx0 hlogx.le
  have hpow_le : (oneThirteenthScale x) ^ 13 ≤ K ^ 13 :=
    pow_le_pow_left₀ hscale_nn hscale_lt.le 13
  have heq := scale_pow13_181 hx0 hlogx
  have hL9ne : (L ^ 9 : ℝ) ≠ 0 := pow_ne_zero 9 hlogx.ne'
  have hx_eq : x = 8192 * (oneThirteenthScale x) ^ 13 * L ^ 9 := by
    have heq' : (oneThirteenthScale x) ^ 13
        = (1 / 2 : ℝ) ^ 13 * x * (L ^ 9)⁻¹ := by
      rw [hLdef]
      exact heq
    rw [heq']
    field_simp
    norm_num
  have hx_le_pow : x ≤ 8192 * K ^ 13 * L ^ 9 := by
    calc x = 8192 * (oneThirteenthScale x) ^ 13 * L ^ 9 := hx_eq
      _ = (8192 * L ^ 9) * (oneThirteenthScale x) ^ 13 := by ring
      _ ≤ (8192 * L ^ 9) * K ^ 13 :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 8192 * K ^ 13 * L ^ 9 := by ring
  have hexp_le : Real.exp L ≤ 8192 * K ^ 13 * L ^ 9 := by
    rw [hLdef, Real.exp_log hx0]
    exact hx_le_pow
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]
    have hnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
    linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hL70 : L ≤ 70 * K := log_le_seventy_181 hlogx hKpos hK1 hexp_le
  have hpowL : L ^ 9 ≤ (70 * K) ^ 9 := pow_le_pow_left₀ hlogx.le hL70 9
  have hx_le22 : x ≤ 8192 * 70 ^ 9 * K ^ 22 := by
    calc x ≤ 8192 * K ^ 13 * L ^ 9 := hx_le_pow
      _ ≤ 8192 * K ^ 13 * (70 * K) ^ 9 :=
          mul_le_mul_of_nonneg_left hpowL (by positivity)
      _ = 8192 * 70 ^ 9 * K ^ 22 := by ring
  have hK_le : K ≤ 2 * (kf : ℝ) := by
    rw [hKdef]
    linarith
  have hK22 : K ^ 22 ≤ (2 * (kf : ℝ)) ^ 22 :=
    pow_le_pow_left₀ hKpos.le hK_le 22
  have hconst_le : (8192 : ℝ) * 70 ^ 9 * 2 ^ 22 ≤ (kf : ℝ) ^ 278 := by
    calc (8192 : ℝ) * 70 ^ 9 * 2 ^ 22 ≤ (2 : ℝ) ^ 100 := by norm_num
      _ ≤ (2 : ℝ) ^ 278 :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (kf : ℝ) ^ 278 :=
          pow_le_pow_left₀ (by norm_num) hkfR2 278
  calc x ≤ 8192 * 70 ^ 9 * K ^ 22 := hx_le22
    _ ≤ 8192 * 70 ^ 9 * (2 * (kf : ℝ)) ^ 22 :=
        mul_le_mul_of_nonneg_left hK22 (by positivity)
    _ = (8192 * 70 ^ 9 * 2 ^ 22) * (kf : ℝ) ^ 22 := by ring
    _ ≤ ((kf : ℝ) ^ 278) * (kf : ℝ) ^ 22 :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
    _ = ((kf : ℕ) : ℝ) ^ 300 := by rw [← pow_add]

/-! ## Part 1b: generic stage-count consequences -/

/-- `kf ≤ t` from the Sub80 stage-count upper bound `htgt` and the
A1 log bounds, plus `kf^13*(log x)^9 ≤ x` (the scale input). -/
theorem kf_le_t_of_stage181 {x : ℝ} {kf t D Q n : ℕ}
    (hkf2 : 2 ≤ kf) (hlogx2 : 2 ≤ Real.log x) (hD : 1 ≤ D) (hQ : 2 ≤ Q)
    (hn : 0 < n)
    (hlogn_ge : x - 1 ≤ Real.log (n : ℝ))
    (hlog2D : Real.log (2 * (D : ℝ)) ≤ x / 2 + 2)
    (hlogQ : Real.log (Q : ℝ) ≤ 100 * Real.log x)
    (htgt : n < 2 * D * Q ^ (t + 1))
    (hkf13 : (kf : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ x) :
    kf ≤ t := by
  have hkfR2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf2
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have htgtR : (n : ℝ) < 2 * (D : ℝ) * (Q : ℝ) ^ (t + 1) := by
    exact_mod_cast htgt
  have hloghtgt : Real.log (n : ℝ)
      < Real.log (2 * (D : ℝ)) + ((t : ℝ) + 1) * Real.log (Q : ℝ) := by
    calc Real.log (n : ℝ)
        < Real.log (2 * (D : ℝ) * (Q : ℝ) ^ (t + 1)) :=
          Real.log_lt_log hnR htgtR
      _ = Real.log (2 * (D : ℝ)) + ((t : ℝ) + 1) * Real.log (Q : ℝ) := by
          rw [Real.log_mul (by positivity : (2 : ℝ) * (D : ℝ) ≠ 0)
            (pow_ne_zero _ hQR.ne'),
            Real.log_pow]
          push_cast
          ring
  have hmulQ : ((t : ℝ) + 1) * Real.log (Q : ℝ)
      ≤ ((t : ℝ) + 1) * (100 * Real.log x) :=
    mul_le_mul_of_nonneg_left hlogQ (by positivity)
  have hupper : x / 2 - 3 < ((t : ℝ) + 1) * (100 * Real.log x) := by
    linarith [hlogn_ge, hloghtgt, hlog2D, hmulQ]
  -- `200*(kf+1)*(log x)+6 ≤ kf^13*(log x)^9 ≤ x`.
  set a : ℝ := (kf : ℝ) with hadef
  set b : ℝ := Real.log x with hbdef
  have ha12 : (2 : ℝ) ^ 12 ≤ a ^ 12 :=
    pow_le_pow_left₀ (by norm_num) hkfR2 12
  have hb8 : (2 : ℝ) ^ 8 ≤ b ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hlogx2 8
  have hfactor : (402 : ℝ) ≤ a ^ 12 * b ^ 8 := by
    have hprod := mul_le_mul ha12 hb8 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 8)
      (by positivity : (0 : ℝ) ≤ a ^ 12)
    norm_num at hprod ⊢
    linarith [hprod]
  have hab4 : (4 : ℝ) ≤ a * b := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ a * b := mul_le_mul hkfR2 hlogx2 (by norm_num) (by linarith)
  have h402 : 402 * (a * b) ≤ a ^ 13 * b ^ 9 := by
    have heq : a ^ 13 * b ^ 9 = (a * b) * (a ^ 12 * b ^ 8) := by ring
    rw [heq]
    have habnn : (0 : ℝ) ≤ a * b :=
      mul_nonneg (by linarith) (by linarith)
    calc 402 * (a * b) ≤ (a ^ 12 * b ^ 8) * (a * b) :=
          mul_le_mul_of_nonneg_right hfactor habnn
      _ = (a * b) * (a ^ 12 * b ^ 8) := by ring
  have hfirst : 200 * (a + 1) * b ≤ 400 * (a * b) := by
    have h1 : (a + 1) * b ≤ (2 * a) * b :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e1 : 200 * (a + 1) * b = 200 * ((a + 1) * b) := by ring
    have e2 : 400 * (a * b) = 200 * ((2 * a) * b) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hkey : 200 * (a + 1) * b + 6 ≤ a ^ 13 * b ^ 9 := by
    linarith [hfirst, h402, hab4]
  have hle1 : (a + 1) * (100 * b) ≤ x / 2 - 3 := by
    have e : (a + 1) * (100 * b) = (200 * (a + 1) * b) / 2 := by ring
    rw [e]
    linarith [hkey, hkf13]
  have hfactorpos : (0 : ℝ) < 100 * b := by linarith
  have hlt : (a + 1) * (100 * b) < ((t : ℝ) + 1) * (100 * b) := by
    have hupper' : x / 2 - 3 < ((t : ℝ) + 1) * (100 * b) := hupper
    linarith [hle1, hupper']
  have hreal : a + 1 < (t : ℝ) + 1 := lt_of_mul_lt_mul_right hlt hfactorpos.le
  have hnat : ((kf : ℕ) : ℝ) < (t : ℝ) := by linarith [hreal]
  have : kf < t := by exact_mod_cast hnat
  omega

/-- `(t:ℝ) ≤ x` from `2*D*Q^t ≤ n ≤ exp x` and `log Q ≥ 1`. -/
theorem t_real_le_of_stage181 {x : ℝ} {t D Q n : ℕ}
    (hD : 1 ≤ D) (hQpos : 0 < Q) (_hnpos : 0 < n)
    (htle : 2 * D * Q ^ t ≤ n) (hn_le : (n : ℝ) ≤ Real.exp x)
    (hlogQge1 : 1 ≤ Real.log (Q : ℝ)) :
    (t : ℝ) ≤ x := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have htleR : 2 * (D : ℝ) * (Q : ℝ) ^ t ≤ Real.exp x := by
    have h1 : 2 * (D : ℝ) * (Q : ℝ) ^ t ≤ (n : ℝ) := by exact_mod_cast htle
    exact le_trans h1 hn_le
  have hlogle : Real.log (2 * (D : ℝ)) + (t : ℝ) * Real.log (Q : ℝ) ≤ x := by
    calc Real.log (2 * (D : ℝ)) + (t : ℝ) * Real.log (Q : ℝ)
        = Real.log (2 * (D : ℝ) * (Q : ℝ) ^ t) := by
          rw [Real.log_mul (by positivity : (2 : ℝ) * (D : ℝ) ≠ 0)
            (pow_ne_zero _ hQR.ne'), Real.log_pow]
      _ ≤ Real.log (Real.exp x) :=
          Real.log_le_log (by positivity) htleR
      _ = x := Real.log_exp x
  have hlog2Dnn : (0 : ℝ) ≤ Real.log (2 * (D : ℝ)) := by
    apply Real.log_nonneg
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have htlog : (t : ℝ) ≤ (t : ℝ) * Real.log (Q : ℝ) := by
    calc (t : ℝ) = (t : ℝ) * 1 := by ring
      _ ≤ (t : ℝ) * Real.log (Q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQge1 (Nat.cast_nonneg _)
  linarith

/-! ## Part 1c: Sub80 package with `ht` discharged -/

/-- **Sub80 with `ht` (`sub80_with_ht181`).**
`blocks_bridge165_of_sub80` strengthened by `kf ≤ t` (the `ht` of
`config_with_blocks165`), `(t:ℝ) ≤ kf^300`, `5t ≤ (Mdbl kf)^2`
(Sub171's `htMdbl`), `2 ≤ t`, and the retained stage-count bounds
`htle`/`htgt`, `30 ≤ Q63 kf x`, `1 ≤ D63 kf` (for `hp1_171`). -/
theorem sub80_with_ht181 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    {p : ℕ} [Fact p.Prime] (hp : 2 * Nat.floor (Real.exp x) < p) :
    ∃ t : ℕ, ∃ Z : ℕ → Finset ℤ,
      Sub42PrefixBridge.PrefixFamily
          (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z
      ∧ (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
          Sub42PrefixBridge.SumFreeWrt S
            (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub42PrefixBridge.stageCandidate Z i S).card)
      ∧ (∀ i, 0 < i → i ≤ t →
          (Z i).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ i)
      ∧ (∀ i, 0 < i → i ≤ t →
          Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            ≤ (Sub165BlocksBridge.bridgeBlocks165 Z ∅ p i).card)
      ∧ Nat.floor (oneThirteenthScale x) ≤ t
      ∧ 2 ≤ t
      ∧ (t : ℝ) ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 300
      ∧ 5 * (t : ℝ)
          ≤ (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
      ∧ 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ t
          ≤ Nat.floor (Real.exp x)
      ∧ Nat.floor (Real.exp x)
          < 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
            * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ (t + 1)
      ∧ 30 ≤ Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x
      ∧ 1 ≤ Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x)) := by
  obtain ⟨t, Z, _hApos, hPref, _hMbound, _hA1, hA2pair, _hkbig60, _hDthr,
    hk2, htle, htgt, hZcard, _hZstep⟩ :=
    Sub80HHostDischarge.sub80_hhost_discharge_interval hx hx61 hc0 hc
      hMboundReal
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := by omega
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  have hk_le_scale : (kf : ℝ) ≤ oneThirteenthScale x :=
    Nat.floor_le (oneThirteenthScale_nonneg hxpos hlogxpos.le)
  have hk_le_x : (kf : ℝ) ≤ x :=
    le_trans hk_le_scale
      (oneThirteenthScale_le_x (by linarith) (by linarith))
  have hthr : oneThirteenthThreshold (1 / 1024) kf
      ≤ Real.sqrt (Real.exp x) :=
    oneThirteenthThreshold_le_sqrt (C := 1 / 1024) (by norm_num) le_rfl
      hxpos hlogx2 hk1 hk_le_x hk_le_scale
  obtain ⟨_hDthr_q, hD1, hlog2D, hQk29, hQ2, hlogQ100⟩ :=
    Sub63QDChoice.qd63_all hk1 hlogx2 hk_le_x hthr
  obtain ⟨hnpos, hlogn_ge, _hlogn_le_x⟩ :=
    Sub80HHostDischarge.log_floor_exp_bounds hx
  have hkf13 : (kf : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ x :=
    thirteen_power_mul_le hxpos hk_le_scale hlogxpos
  have hkf_le_t : kf ≤ t :=
    kf_le_t_of_stage181 hk2 hlogx2 hD1 hQ2 hnpos hlogn_ge hlog2D hlogQ100
      htgt hkf13
  have ht2 : 2 ≤ t := le_trans hk2 hkf_le_t
  -- `log Q ≥ 1`: `exp 1 < 3 ≤ 4 ≤ 4*kf^29 ≤ Q`.
  have hQposR : (0 : ℝ) < (Sub63QDChoice.Q63 kf x : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Sub63QDChoice.Q63 kf x : ℝ) := by
      have hkf29 : (1 : ℝ) ≤ (kf : ℝ) ^ 29 :=
        one_le_pow₀ (by exact_mod_cast hk1)
      linarith [hQk29, hkf29]
    linarith
  have hlogQge1 : (1 : ℝ) ≤ Real.log (Sub63QDChoice.Q63 kf x : ℝ) := by
    rw [Real.le_log_iff_exp_le hQposR]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hkf29 : (1 : ℝ) ≤ (kf : ℝ) ^ 29 :=
      one_le_pow₀ (by exact_mod_cast hk1)
    linarith [hexp1.le, hQk29, hkf29]
  have hn_le_exp : ((Nat.floor (Real.exp x) : ℕ) : ℝ) ≤ Real.exp x :=
    Nat.floor_le (Real.exp_pos x).le
  have ht_le_x : (t : ℝ) ≤ x :=
    t_real_le_of_stage181 hD1 (by omega) hnpos htle hn_le_exp hlogQge1
  have hx300 : x ≤ (kf : ℝ) ^ 300 :=
    x_le_kf_pow300_181 hxpos hlogxpos hx61.2.1
  have ht300 : (t : ℝ) ≤ (kf : ℝ) ^ 300 := le_trans ht_le_x hx300
  have htMdbl : 5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2 :=
    Sub171Hp1Int.five_mul_le_Mdbl_sq171 hk2 ht300
  have hQ30 : 30 ≤ Sub63QDChoice.Q63 kf x := by
    have hkfR2 : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have hpow29 : (2 : ℝ) ^ 29 ≤ (kf : ℝ) ^ 29 :=
      pow_le_pow_left₀ (by norm_num) hkfR2 29
    have hR : (30 : ℝ) ≤ (Sub63QDChoice.Q63 kf x : ℝ) := by
      calc (30 : ℝ) ≤ 4 * (2 : ℝ) ^ 29 := by norm_num
        _ ≤ 4 * (kf : ℝ) ^ 29 :=
            mul_le_mul_of_nonneg_left hpow29 (by norm_num)
        _ ≤ (Sub63QDChoice.Q63 kf x : ℝ) := hQk29
    exact_mod_cast hR
  -- ZMod blocks, as in `blocks_bridge165_of_sub80`.
  have hZbound : ∀ i, ∀ z ∈ Z i,
      |z| ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) := by
    intro i z hz
    have hzIcc := hPref.1 i hz
    rw [Finset.mem_Icc] at hzIcc
    have hn_nonneg : (0 : ℤ) ≤ ((Nat.floor (Real.exp x) : ℕ) : ℤ) :=
      Int.natCast_nonneg _
    exact abs_le.mpr ⟨by linarith, hzIcc.2⟩
  have hSfree : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ)
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) := by
    intro a ha
    simp at ha
  have hbridge : ∀ i, 0 < i → i ≤ t →
      Sub63QDChoice.D63 kf
        ≤ (Sub165BlocksBridge.bridgeBlocks165 Z ∅ p i).card :=
    Sub165BlocksBridge.blocks_bridge165 hp hZbound hA2pair.2
      (fun i _ _ => Finset.empty_subset _) hSfree
  exact ⟨t, Z, hPref, hA2pair.2, hZcard, hbridge, hkf_le_t, ht2, ht300,
    htMdbl, htle, htgt, hQ30, hD1⟩
/-! ## Part 2a: stage unions, Freiman restriction, extension preimages -/

/-- A finset which is a Sub171 stage union (over `2 ≤ i ≤ t`), with
`5t ≤ (Mdbl kf)^2` — exactly the data consumed by `hp1_171`. -/
def StageUnion181 (kf : ℕ) (Xext : Finset ℤ) : Prop :=
  ∃ (n D Q t : ℕ) (Z : ℕ → Finset ℤ) (Sseq : ℕ → Finset ℤ),
    Sub42PrefixBridge.PrefixFamily (Finset.Icc 1 (n : ℤ)) Z ∧
    (∀ j, 0 < j → j ≤ t → (Z j).card = 2 * D * Q ^ j) ∧
    1 ≤ D ∧ 30 ≤ Q ∧ 2 ≤ t ∧
    (∀ i ∈ Finset.Icc 2 t, Sseq i ⊆ Z (i - 1)) ∧
    Xext = (Finset.Icc 2 t).biUnion
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)) ∧
    5 * (t : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2

theorem hp1_Mdbl_of_stageUnion181 {N kf : ℕ} [NeZero N]
    {Xext : Finset ℤ} {f : ℤ → ZMod N}
    (hstage : StageUnion181 kf Xext)
    (hf : IsAddFreimanIso 2 (↑Xext : Set ℤ) (↑(Xext.image f) : Set (ZMod N)) f) :
    (((Xext.image f).card : ℝ)) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
      ≤ Sub44Propagation.midRepSum44 (Xext.image f) := by
  obtain ⟨n, D, Q, t, Z, Sseq, hZ, hcard, hD, hQ, ht2, hSsub, hXeq, htMdbl⟩ :=
    hstage
  exact Sub171Hp1Int.hp1_171 hZ hcard hD hQ ht2 hSsub hXeq hf htMdbl

theorem hp1_exp_of_stageUnion181 {N kf : ℕ} [NeZero N]
    {Xext : Finset ℤ} {f : ℤ → ZMod N}
    (hstage : StageUnion181 kf Xext)
    (hf : IsAddFreimanIso 2 (↑Xext : Set ℤ) (↑(Xext.image f) : Set (ZMod N)) f)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ)) :
    (((Xext.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (Xext.image f) := by
  obtain ⟨n, D, Q, t, Z, Sseq, hZ, hcard, hD, hQ, ht2, hSsub, hXeq, htMdbl⟩ :=
    hstage
  exact Sub171Hp1Int.hp1_171_exp hZ hcard hD hQ ht2 hSsub hXeq hf htMdbl
    hk2 hkbig

/-- Any stage union (Sub171 sense, `Q ≥ 30`, `t ≥ 2`) has card `≥ 1620`:
the `i = 2` stage alone has `|Z 2| ≥ 1800` and density
`removed*10 ≤ |Z 2|` (`stage_density_tenth171`).  In particular
sparse/small `X''` can never satisfy a stage-production hypothesis. -/
theorem stageUnion_card_ge181 {kf : ℕ} {Xext : Finset ℤ}
    (hstage : StageUnion181 kf Xext) : 1620 ≤ Xext.card := by
  obtain ⟨n, D, Q, t, Z, Sseq, hZ, hcard, hD, hQ, ht2, hSsub, hXeq, _htMdbl⟩ :=
    hstage
  have h2mem : 2 ∈ Finset.Icc 2 t := Finset.mem_Icc.mpr ⟨le_refl 2, ht2⟩
  have hdense := (Sub171Hp1Int.stage_density_tenth171 hZ hcard hD hQ
    le_rfl ht2 (hSsub 2 h2mem)).1
  have hcard2 : (Z 2).card = 2 * D * Q ^ 2 := hcard 2 (by norm_num) ht2
  have hcandsub : Sub42PrefixBridge.stageCandidate Z 2 (Sseq 2) ⊆ Xext := by
    rw [hXeq]
    exact Finset.subset_biUnion_of_mem
      (fun i => Sub42PrefixBridge.stageCandidate Z i (Sseq i)) h2mem
  have hcandle := Finset.card_le_card hcandsub
  have hcandZsub : Sub42PrefixBridge.stageCandidate Z 2 (Sseq 2) ⊆ Z 2 :=
    Finset.sdiff_subset
  have hcandZ := Finset.card_le_card hcandZsub
  have hrem_eq : (Z 2 \ Sub42PrefixBridge.stageCandidate Z 2 (Sseq 2)).card
      = (Z 2).card - (Sub42PrefixBridge.stageCandidate Z 2 (Sseq 2)).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcandZsub]
  have hQ2 : 900 ≤ Q ^ 2 := by
    calc (900 : ℕ) = 30 ^ 2 := by norm_num
      _ ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have hZge : 1800 ≤ (Z 2).card := by
    rw [hcard2]
    calc (1800 : ℕ) = 2 * 1 * 900 := by norm_num
      _ ≤ 2 * D * Q ^ 2 := by
          exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hD) hQ2
  omega
/-- **Per-extension hypothesis (`ExtStageOrSmall181`).**  For every good
prefix `y` (at threshold sequence `tau44 τ1 K`), either `|Ext(y)| ≤ K`
(diagonal case) or the preimage of `Ext(y)` in `X''` is a stage union. -/
def ExtStageOrSmall181 {N : ℕ} [NeZero N] (kf : ℕ) (X'' : Finset ℤ)
    (f : ℤ → ZMod N) (τ1 K : ℝ) : Prop :=
  ∀ s (y : Fin (s + 1) → ZMod N),
    y ∈ goodPrefixes (X''.image f) (Sub44Propagation.tau44 τ1 K) (s + 1) →
    ((Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y).card : ℝ) ≤ K ∨
    StageUnion181 kf (X''.filter
      (fun x => f x ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y))
/-- **Missing reconciliation (`StageProdExp181`, exp form).**  Every
Sub87 tuple `(Xp, Dr, N, X'', f)` (verbatim hyps) has `X''` a stage
union and stage-or-small extensions at `8·exp(363·kf)`.  NOT proved
here — see the file header. -/
def StageProdExp181 {x : ℝ} : Prop :=
  ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
        * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    StageUnion181 (Nat.floor (oneThirteenthScale x)) X'' ∧
    ExtStageOrSmall181 (Nat.floor (oneThirteenthScale x)) X'' f
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363
        * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))

/-- **Missing reconciliation (`StageProdMdbl181`, Mdbl² form).** -/
def StageProdMdbl181 {x : ℝ} : Prop :=
  ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
        * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    StageUnion181 (Nat.floor (oneThirteenthScale x)) X'' ∧
    ExtStageOrSmall181 (Nat.floor (oneThirteenthScale x)) X'' f
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      ((Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2)

/-! ## §1. `StageProdExp181`/`StageProdMdbl181` are FALSE as ∀-tuple statements

The singleton tuple `Xp = X'' = {0}`, `N = 1`, `Dr = 1`, `f = fun _ => 0`
satisfies every Sub87 hypothesis whenever `1 ≤ Dd kf` (in particular when
`2 ≤ oneThirteenthScale x`), but `{0}` is not a stage union:
`stageUnion_card_ge181` gives card `≥ 1620`.  Hence no ∀-tuple
`StageProd` hypothesis can be discharged; the statement must be
restricted to produced tuples (§5). -/

theorem stageUnion_singleton184_false {kf : ℕ} :
    ¬ StageUnion181 kf ({0} : Finset ℤ) := by
  intro h
  have hcard := stageUnion_card_ge181 h
  rw [Finset.card_singleton] at hcard
  omega

theorem freiman_singleton184 {N : ℕ} [NeZero N] :
    IsAddFreimanIso 2 (↑({0} : Finset ℤ) : Set ℤ)
      (↑(({0} : Finset ℤ).image (fun _ => (0 : ZMod N))) : Set (ZMod N))
      (fun _ => (0 : ZMod N)) := by
  apply Sub26FreimanEmb.isAddFreimanIso_of_pairwise_zmod
  intro a ha b hb c hc d hd
  have ha0 : a = 0 := by simpa using ha
  have hb0 : b = 0 := by simpa using hb
  have hc0 : c = 0 := by simpa using hc
  have hd0 : d = 0 := by simpa using hd
  subst ha0; subst hb0; subst hc0; subst hd0
  simp

theorem not_stageProdExp184 {x : ℝ} (hx : 2 ≤ oneThirteenthScale x) :
    ¬ StageProdExp181 (x := x) := by
  intro h
  have hk1 : 1 ≤ Nat.floor (oneThirteenthScale x) :=
    le_trans (by norm_num) (Nat.le_floor hx)
  have hDd : (1 : ℝ) ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) :=
    Sub69MdblBound.one_le_Dd hk1
  have hdouble : ((({0} : Finset ℤ) + {0}).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
        * (({0} : Finset ℤ).card : ℝ) := by
    have hcard : (({0} : Finset ℤ) + {0}).card = 1 := by decide
    rw [hcard]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    exact hDd
  obtain ⟨hstage, -⟩ := h ({0} : Finset ℤ) 1 1 ({0} : Finset ℤ) (fun _ => 0)
    (by simp) hdouble (Finset.Subset.refl _) (by norm_num)
    freiman_singleton184 (by norm_num) ⟨0, rfl⟩
  exact stageUnion_singleton184_false hstage

theorem not_stageProdMdbl184 {x : ℝ} (hx : 2 ≤ oneThirteenthScale x) :
    ¬ StageProdMdbl181 (x := x) := by
  intro h
  have hk1 : 1 ≤ Nat.floor (oneThirteenthScale x) :=
    le_trans (by norm_num) (Nat.le_floor hx)
  have hDd : (1 : ℝ) ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) :=
    Sub69MdblBound.one_le_Dd hk1
  have hdouble : ((({0} : Finset ℤ) + {0}).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
        * (({0} : Finset ℤ).card : ℝ) := by
    have hcard : (({0} : Finset ℤ) + {0}).card = 1 := by decide
    rw [hcard]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    exact hDd
  obtain ⟨hstage, -⟩ := h ({0} : Finset ℤ) 1 1 ({0} : Finset ℤ) (fun _ => 0)
    (by simp) hdouble (Finset.Subset.refl _) (by norm_num)
    freiman_singleton184 (by norm_num) ⟨0, rfl⟩
  exact stageUnion_singleton184_false hstage

/-! ## §2. Common numeric/sphere helpers

`Dd k ≥ 2^126` for `k ≥ 1` (via `C2 k ≥ 115200`, `2^30` factor), and digit
bound `b = ⌊√(Dd/8192)⌋` with `Dd/65536 ≤ b² ≤ Dd/8192`.  Sphere fibres are
the in-tree `Sub56PairEnergyDirect.sphereSet (2*b) b 8 R`. -/

theorem Dd_ge_2pow126_184 {k : ℕ} (hk1 : 1 ≤ k) :
    (2 : ℝ) ^ 126 ≤ Sub69MdblBound.Dd k := by
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hC1sq : (1 : ℝ) ≤ Sub69MdblBound.C1 ^ 2 :=
    one_le_pow₀ Sub69MdblBound.C1_ge_one
  have hk28 : (1 : ℝ) ≤ (k : ℝ) ^ 28 := one_le_pow₀ hkR1
  have hC2 : (115200 : ℝ) ≤ (Sub69MdblBound.C2 k : ℝ) := by
    refine le_trans ?_ (Sub69MdblBound.le_C2 k)
    calc (115200 : ℝ) = 115200 * 1 * 1 := by ring
      _ ≤ 115200 * Sub69MdblBound.C1 ^ 2 * (k : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC1sq (by norm_num)) hk28
            zero_le_one (mul_nonneg (by norm_num) (le_trans zero_le_one hC1sq))
  have h3k : (1 : ℝ) ≤ 3 * (k : ℝ) / 2 := by linarith
  have heq : (2 : ℝ) ^ 126
      = (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 16) ^ 6 * (1 : ℝ) := by ring
  rw [heq]
  unfold Sub69MdblBound.Dd
  have h1 : (65536 : ℝ) ≤ (Sub69MdblBound.C2 k : ℝ) :=
    le_trans (by norm_num) hC2
  have h2 : ((2 : ℝ) ^ 16) ^ 6 ≤ (Sub69MdblBound.C2 k : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num [show (65536 : ℝ) = (2 : ℝ) ^ 16 by norm_num] at h1 ⊢; exact h1) 6
  have h3 : (1 : ℝ) ≤ (3 * (k : ℝ) / 2) ^ 13 := one_le_pow₀ h3k
  calc (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 16) ^ 6 * (1 : ℝ)
      ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 k : ℝ) ^ 6
          * (3 * (k : ℝ) / 2) ^ 13 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
          zero_le_one (by positivity)

theorem exists_b184 {D : ℝ} (hD : (2 : ℝ) ^ 126 ≤ D) :
    ∃ b : ℕ, 2 ≤ b ∧ (b : ℝ) ^ 2 ≤ D / 8192 ∧ D / 65536 ≤ (b : ℝ) ^ 2 := by
  set N0 := ⌊D / 8192⌋₊ with hN0def
  set b := Nat.sqrt N0 with hbdef
  have hDpos : (0 : ℝ) < D :=
    lt_of_lt_of_le (by positivity) hD
  have hDge : (16384 : ℝ) ≤ D := by
    refine le_trans ?_ hD
    have h : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 126 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    norm_num at h ⊢
  have hN0le : (N0 : ℝ) ≤ D / 8192 := Nat.floor_le (by positivity)
  have hN0gt : D / 8192 - 1 < (N0 : ℝ) := by
    have h := Nat.lt_floor_add_one (D / 8192)
    push_cast at h
    linarith
  have hN04 : 4 ≤ N0 := by
    rw [hN0def]
    apply Nat.le_floor
    have h32768 : (32768 : ℝ) ≤ D := by
      have h15 : (2 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 126 :=
        pow_le_pow_right₀ (by norm_num) (by norm_num)
      have he15 : (32768 : ℝ) = (2 : ℝ) ^ 15 := by norm_num
      rw [he15]
      exact le_trans h15 hD
    push_cast
    linarith
  have hb2 : 2 ≤ b := Nat.le_sqrt.mpr (by omega)
  have hb1 : 1 ≤ b := by omega
  have hbR1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hbsq_nat : b ^ 2 ≤ N0 := Nat.sqrt_le' N0
  have hbsq_le : (b : ℝ) ^ 2 ≤ D / 8192 := by
    have hcast : ((b ^ 2 : ℕ) : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hbsq_nat
    push_cast at hcast
    linarith
  have hN0lt : (N0 : ℝ) < ((b : ℝ) + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt N0
    have hcast : ((N0 : ℕ) : ℝ) < (((b + 1) * (b + 1) : ℕ) : ℝ) := by
      have h' : N0 < (b + 1) * (b + 1) := by
        rw [hbdef]
        exact h
      exact_mod_cast h'
    push_cast at hcast
    calc (N0 : ℝ) < ((b : ℝ) + 1) * ((b : ℝ) + 1) := hcast
      _ = ((b : ℝ) + 1) ^ 2 := by ring
  have h4 : ((b : ℝ) + 1) ^ 2 ≤ 4 * (b : ℝ) ^ 2 := by
    calc ((b : ℝ) + 1) ^ 2 ≤ (2 * (b : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 4 * (b : ℝ) ^ 2 := by ring
  have hN0ge : D / 16384 ≤ (N0 : ℝ) := by linarith
  refine ⟨b, hb2, hbsq_le, ?_⟩
  linarith

theorem add_mem_digSet184 {B d x y : ℕ} (hB : 0 < B)
    (hx : x ∈ Sub56PairEnergyDirect.digSet (2 * B) B d)
    (hy : y ∈ Sub56PairEnergyDirect.digSet (2 * B) B d) :
    x + y ∈ Sub56PairEnergyDirect.digSet (2 * B) (2 * B - 1) d := by
  induction d generalizing x y with
  | zero =>
      rw [Sub56PairEnergyDirect.digSet_zero] at hx hy
      simp only [Finset.mem_singleton] at hx hy
      subst hx; subst hy
      simp [Sub56PairEnergyDirect.digSet_zero]
  | succ d ih =>
      obtain ⟨ex, hex, tx, htx, rfl⟩ :=
        Sub56PairEnergyDirect.mem_digSet_succ.mp hx
      obtain ⟨ey, hey, ty, hty, rfl⟩ :=
        Sub56PairEnergyDirect.mem_digSet_succ.mp hy
      refine Sub56PairEnergyDirect.mem_digSet_succ.mpr
        ⟨ex + ey, by omega, tx + ty, ih htx hty, by ring⟩

theorem exists_sphere184 {b : ℕ} (hb : 0 < b) :
    ∃ R : ℕ, (b : ℝ) ^ 6 / 8
      ≤ ((Sub56PairEnergyDirect.sphereSet (2 * b) b 8 R).card : ℝ) := by
  obtain ⟨R, -, hR⟩ := Sub56PairEnergyDirect.exists_large_digSq_fiber
    (Q := 2 * b) (B := b) (d := 8) (by omega) (by omega)
  refine ⟨R, ?_⟩
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hden : ((8 * (b - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ 8 * (b : ℝ) ^ 2 := by
    have hcast : ((8 * (b - 1) ^ 2 + 1 : ℕ) : ℝ)
        = 8 * ((b : ℝ) - 1) ^ 2 + 1 := by
      have h1b : (((b - 1 : ℕ)) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      push_cast
      rw [h1b]
    rw [hcast]
    nlinarith [sq_nonneg ((b : ℝ) - 1), hbR]
  have hdenpos : (0 : ℝ) < ((8 * (b - 1) ^ 2 + 1 : ℕ) : ℝ) := by positivity
  have hR' : ((b : ℝ) ^ 8) / ((8 * (b - 1) ^ 2 + 1 : ℕ) : ℝ)
      ≤ ((Sub56PairEnergyDirect.sphereSet (2 * b) b 8 R).card : ℝ) := by
    have h := hR
    push_cast at h
    unfold Sub56PairEnergyDirect.sphereSet
    have hden_eq : ((8 * (b - 1) ^ 2 + 1 : ℕ) : ℝ)
        = 8 * (((b - 1 : ℕ)) : ℝ) ^ 2 + 1 := by push_cast; ring
    rw [hden_eq]
    exact h
  calc (b : ℝ) ^ 6 / 8 = (b : ℝ) ^ 8 / (8 * (b : ℝ) ^ 2) := by
        field_simp
    _ ≤ (b : ℝ) ^ 8 / ((8 * (b - 1) ^ 2 + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hdenpos hden
    _ ≤ ((Sub56PairEnergyDirect.sphereSet (2 * b) b 8 R).card : ℝ) := hR'

/-! ## §3. `hP1_171` (Mdbl² form) is FALSE as a ∀-tuple statement

In-tree check (exact statements):
* `Sub171Hp1Int.density_obstruction171`: `∃ A ⊆ Icc 0 2^20`, `|A|=21`,
  doubling `≤2^30|A|`, and every `X''⊆A` fails the *interval density*
  inequality `((Icc 0 2^20)\X'').card*10 ≤ 2^20+1`.  It does not mention
  `midRepSum44`, a Freiman map, or `Mdbl kf`; it obstructs the
  interval-density proof route, not the `hP1_171` statement.
* `Sub64MidAvgZModCounterexample.midAvg44_false_instance`: for every
  `C>0,a` there are `S,T⊆ZMod p` with `T⊆S`, `|S+S|≤3|S|`, `|S|=3^m`,
  `|T|=2^m`, `|T|²/(C·3^a) > midRepSum44 T` and `¬MidAvg44 S 1 C 3 a`.
  As a `hP1_171` tuple one would need `X''=T` of half the size of `Xp`
  with doubling `≤Dd kf`; `T` has proportion `(2/3)^m < 1/2` in `S`, and
  with `Xp=X''=T` its doubling ratio is `(3/2)^m`, incompatible with
  `2^m > (Mdbl kf)²` for fixed `kf`.  So Sub64 does not verbatim refute
  `hP1_171`.
* `Sub56PairEnergyDirect.exists_counterexample` (TuranConflict): for
  every `C>0,a` gives `S⊆ZMod N` odd `N`, `M≥1` with `|S+S|≤M|S|`,
  density `|S|/N ≥ 1/(17M⁴)`, `C·M^a<|S|`, pair energy `=|S|`, and
  `¬MidAvg44`.  Its `M` is uncontrolled (in the proof `M=2L/s` grows
  with the chosen digit bound), so it does not give `M ≤ Dd kf`.

The refutation below uses the same in-tree sphere
(`Sub56PairEnergyDirect.sphereSet (2b) b 8 R`, `exists_large_digSq_fiber`,
`pairEnergy38_zero_image_sphereSet`) with dimension fixed `8` and digit
bound `b` chosen from `Dd kf` (`b² ≤ Dd/8192`), giving doubling
`≤2048·b²·|T| ≤ Dd·|T|` actually `≤ Dd/4` ratio bound, while
`|T| ≥ b⁶/8 > (Mdbl kf)²` since `Dd kf ≥ 2^126`. -/

set_option maxRecDepth 8192 in
theorem not_hP1_171_tuple184 {kf : ℕ} (hk1 : 1 ≤ kf) :
    ¬ ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2 / (Sub69MdblBound.Mdbl kf) ^ 2
        ≤ Sub44Propagation.midRepSum44 (X''.image f)) := by
  intro h
  have hD126 : (2 : ℝ) ^ 126 ≤ Sub69MdblBound.Dd kf := Dd_ge_2pow126_184 hk1
  have hDpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le (by positivity) hD126
  obtain ⟨b, hb2, hble, hbge⟩ := exists_b184 hD126
  have hb0 : 0 < b := by omega
  obtain ⟨R, hRcard⟩ := exists_sphere184 hb0 (b := b)
  set T : Finset ℕ := Sub56PairEnergyDirect.sphereSet (2 * b) b 8 R with hTdef
  have hTmem : ∀ x ∈ T, x ∈ Sub56PairEnergyDirect.digSet (2 * b) b 8 ∧
      Sub56PairEnergyDirect.digSq (2 * b) 8 x = R :=
    fun x hx => Sub56PairEnergyDirect.mem_sphereSet.mp hx
  have hTlt : ∀ x ∈ T, x < (2 * b) ^ 8 :=
    fun x hx => Sub56PairEnergyDirect.lt_pow_of_mem_digSet (by omega) 8 x
      (hTmem x hx).1
  set TZ : Finset ℤ := T.image (fun n : ℕ => (n : ℤ)) with hTZdef
  have hTZcard : TZ.card = T.card :=
    Finset.card_image_of_injective _ (fun a b hab => by exact_mod_cast hab)
  have hsposR : (0 : ℝ) < (T.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hRcard
  have hspos : 0 < T.card := by exact_mod_cast hsposR
  have hTZne : TZ.Nonempty :=
    Finset.card_pos.mp (by rw [hTZcard]; exact hspos)
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (2 * (2 * b) ^ 8 + 1)
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpgt : 2 * (2 * b) ^ 8 < p := by omega
  have hodd : Odd p := by
    apply hpprime.odd_of_ne_two
    have hpos8 : 0 < (2 * b) ^ 8 := by positivity
    omega
  set f : ℤ → ZMod p := fun x => (x : ZMod p) with hfdef
  have hsumTZ : (TZ + TZ).card ≤ (2 * b - 1) ^ 8 := by
    calc (TZ + TZ).card
        ≤ ((Sub56PairEnergyDirect.digSet (2 * b) (2 * b - 1) 8).image
            (fun n : ℕ => (n : ℤ))).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨a, ha, b2, hb2, rfl⟩ := Finset.mem_add.mp hu
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hb2
          refine Finset.mem_image.mpr ⟨x + y,
            add_mem_digSet184 hb0 (hTmem x hxT).1 (hTmem y hyT).1, ?_⟩
          push_cast
          ring
      _ ≤ (Sub56PairEnergyDirect.digSet (2 * b) (2 * b - 1) 8).card :=
          Finset.card_image_le
      _ = (2 * b - 1) ^ 8 :=
          Sub56PairEnergyDirect.card_digSet (by omega) (by omega) 8
  have hdouble : ((TZ + TZ).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (TZ.card : ℝ) := by
    have hle1 : ((TZ + TZ).card : ℝ) ≤ ((2 * b - 1) ^ 8 : ℕ) := by
      exact_mod_cast hsumTZ
    have hle2 : (((2 * b - 1) ^ 8 : ℕ) : ℝ) ≤ (256 : ℝ) * (b : ℝ) ^ 8 := by
      have hcast : (((2 * b - 1) ^ 8 : ℕ) : ℝ) = (((2 * b - 1 : ℕ) : ℝ)) ^ 8 := by
        push_cast
        ring
      rw [hcast]
      have hle : (((2 * b - 1 : ℕ)) : ℝ) ≤ 2 * (b : ℝ) := by
        have hnat : 2 * b - 1 ≤ 2 * b := by omega
        have hcast2 : (((2 * b - 1 : ℕ)) : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast2
        linarith
      calc (((2 * b - 1 : ℕ) : ℝ)) ^ 8 ≤ (2 * (b : ℝ)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) hle 8
        _ = (256 : ℝ) * (b : ℝ) ^ 8 := by ring
    have hle3 : (256 : ℝ) * (b : ℝ) ^ 8
        ≤ Sub69MdblBound.Dd kf * (T.card : ℝ) := by
      calc (256 : ℝ) * (b : ℝ) ^ 8 = ((b : ℝ) ^ 6 / 8) * (2048 * (b : ℝ) ^ 2) := by ring
        _ ≤ ((b : ℝ) ^ 6 / 8) * Sub69MdblBound.Dd kf :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (T.card : ℝ) * Sub69MdblBound.Dd kf :=
            mul_le_mul_of_nonneg_right hRcard hDpos.le
        _ = Sub69MdblBound.Dd kf * (T.card : ℝ) := by ring
    rw [hTZcard]
    exact le_trans hle1 (le_trans hle2 hle3)
  have hf : IsAddFreimanIso 2 (↑TZ : Set ℤ) (↑(TZ.image f) : Set (ZMod p)) f := by
    have h := Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval
      (S := TZ) (N := p) (lo := 0) (hi := (((2 * b) ^ 8 : ℕ) : ℤ))
      (by
        intro x hx
        obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨Int.natCast_nonneg n, ?_⟩
        exact_mod_cast (hTlt n hnT).le)
      (by
        have hcastZ : (2 : ℤ) * (((2 * b) ^ 8 : ℕ) : ℤ) < (p : ℤ) := by
          exact_mod_cast hpgt
        simp only [sub_zero]
        exact hcastZ)
    exact h
  have himg : TZ.image f = T.image (fun n : ℕ => (n : ZMod p)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [hTZdef] at hx
      obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨n, hnT, ?_⟩
      rw [hfdef]
      exact (Int.cast_natCast n).symm
    · intro hz
      obtain ⟨n, hnT, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨(n : ℤ), ?_, ?_⟩
      · rw [hTZdef]
        exact Finset.mem_image.mpr ⟨n, hnT, rfl⟩
      · rw [hfdef]
        exact Int.cast_natCast n
  have himgcard : (TZ.image f).card = T.card := by
    rw [himg]
    exact Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => by have h1 := hTlt x hx; omega)
  have hmid : Sub44Propagation.midRepSum44 (TZ.image f) = (T.card : ℝ) := by
    rw [Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hodd
      (y := (0 : Fin 0 → ZMod p)), himg,
      Sub56PairEnergyDirect.pairEnergy38_zero_image_sphereSet hb0 le_rfl
        (by omega) (by omega) (0 : Fin 0 → ZMod p)]
    have hc := Sub56PairEnergyDirect.card_image_natCast
      (p := p) (T := T) (fun x hx => by have h1 := hTlt x hx; omega)
    exact_mod_cast hc
  have hNbound : (p : ℝ) ≤ 8 * (p : ℝ) ^ 4 * (TZ.card : ℝ) + 1 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 0 < p := hpprime.pos
      exact_mod_cast this
    have hs1 : (1 : ℝ) ≤ (TZ.card : ℝ) := by
      rw [hTZcard]
      exact_mod_cast hspos
    have hppow : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
    have hmul : (p : ℝ) * 1 ≤ (p : ℝ) ^ 4 * (TZ.card : ℝ) :=
      mul_le_mul hppow hs1 zero_le_one (by positivity)
    linarith
  have hle := h TZ (p : ℝ) p TZ f hTZne hdouble (Finset.Subset.refl _)
    (by have hnn : (0 : ℝ) ≤ (TZ.card : ℝ) := Nat.cast_nonneg _; linarith)
    hf hNbound hodd
  rw [himgcard, hmid] at hle
  have hMdblpos : (0 : ℝ) < (Sub69MdblBound.Mdbl kf) ^ 2 := by
    have hpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf := by
      unfold Sub69MdblBound.Mdbl
      linarith
    positivity
  have hsle : (T.card : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 2 :=
    Sub56PairEnergyDirect.le_of_sq_div_le_self hsposR hMdblpos hle
  have hsize : (Sub69MdblBound.Mdbl kf) ^ 2 < (T.card : ℝ) := by
    have h53 : (32 : ℝ) * 65536 ^ 3 < Sub69MdblBound.Dd kf := by
      have heq53 : (32 : ℝ) * 65536 ^ 3 = (2 : ℝ) ^ 53 := by norm_num
      have hlt53 : (2 : ℝ) ^ 53 < (2 : ℝ) ^ 126 := by
        have hfac : (2 : ℝ) ^ 126 = (2 : ℝ) ^ 53 * (2 : ℝ) ^ 73 := by
          rw [← pow_add]
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ 73 :=
          one_lt_pow₀ (by norm_num) (by norm_num)
        rw [hfac]
        exact (lt_mul_iff_one_lt_right (by positivity)).mpr hgt1
      rw [heq53]
      exact lt_of_lt_of_le hlt53 hD126
    calc (Sub69MdblBound.Mdbl kf) ^ 2 = 4 * (Sub69MdblBound.Dd kf) ^ 2 := by
          unfold Sub69MdblBound.Mdbl
          ring
      _ < (Sub69MdblBound.Dd kf / 65536) ^ 3 / 8 := by
          have he : (Sub69MdblBound.Dd kf / 65536) ^ 3 / 8
              = (Sub69MdblBound.Dd kf) ^ 3 / (8 * 65536 ^ 3) := by ring
          rw [he, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8 * 65536 ^ 3)]
          have hmul2 : (Sub69MdblBound.Dd kf) ^ 2 * (32 * 65536 ^ 3)
              < (Sub69MdblBound.Dd kf) ^ 2 * Sub69MdblBound.Dd kf :=
            mul_lt_mul_of_pos_left h53 (by positivity)
          calc 4 * (Sub69MdblBound.Dd kf) ^ 2 * (8 * 65536 ^ 3)
              = (Sub69MdblBound.Dd kf) ^ 2 * (32 * 65536 ^ 3) := by ring
            _ < (Sub69MdblBound.Dd kf) ^ 2 * Sub69MdblBound.Dd kf := hmul2
            _ = (Sub69MdblBound.Dd kf) ^ 3 := by ring
      _ ≤ ((b : ℝ) ^ 2) ^ 3 / 8 := by
          have hpow3 := pow_le_pow_left₀
            (show (0 : ℝ) ≤ Sub69MdblBound.Dd kf / 65536 by positivity) hbge 3
          linarith
      _ = (b : ℝ) ^ 6 / 8 := by ring
      _ ≤ (T.card : ℝ) := hRcard
  exact absurd hsle (not_le_of_gt hsize)

theorem not_hP1_171_184 {x : ℝ}
    (hx61 : 1 ≤ Nat.floor (oneThirteenthScale x)) :
    ¬ ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (((X''.image f).card : ℝ) ^ 2
        / (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) ^ 2
        ≤ Sub44Propagation.midRepSum44 (X''.image f)) :=
  not_hP1_171_tuple184 hx61

/-! ## §4. `hRep171` (Mdbl² form) is FALSE as a ∀-tuple statement

For the shifted sphere `S = {0} ∪ T' ∪ 2T'` in `ZMod p`
(`T' = T + (2b)^8`, `T` the §3 sphere), the prefix `(0)` is good,
`Ext(0) = {0} ∪ 2T'`, every extension triple is diagonal
(`midRepSum44 (Ext) = |Ext|`), but `|Ext| > (Mdbl kf)^2`.  Hence
`MidAvgExtRep44` at `1 · (Mdbl kf)^2` fails at `s = 0`, `y = (0)`.
Note the in-tree Sub90 family is explicitly *not* such a
counterexample (its extension set is a singleton, `threshold_consistency`),
and Sub64's `midAvg44_false_instance` is about `MidAvg44` at `τ₁=1`,
not the `tau1Canon`/`MidAvgExtRep44` shape of `hRep171`. -/

def sphere184 (b R : ℕ) : Finset ℕ :=
  Sub56PairEnergyDirect.sphereSet (2 * b) b 8 R

def shifted184 (b R : ℕ) : Finset ℕ :=
  (sphere184 b R).image (fun t => t + (2 * b) ^ 8)

def S184 (b R : ℕ) : Finset ℕ :=
  insert 0 (shifted184 b R ∪ (shifted184 b R).image (fun x => 2 * x))

def E184 (b R : ℕ) : Finset ℕ :=
  insert 0 ((shifted184 b R).image (fun x => 2 * x))

theorem sphere184_lt {b R t : ℕ} (ht : t ∈ sphere184 b R) : t < (2 * b) ^ 8 := by
  unfold sphere184 at ht
  exact Sub56PairEnergyDirect.lt_pow_of_mem_digSet (by omega) 8 t
    (Sub56PairEnergyDirect.mem_sphereSet.mp ht).1

theorem sphere184_mem {b R t : ℕ} (ht : t ∈ sphere184 b R) :
    t ∈ Sub56PairEnergyDirect.digSet (2 * b) b 8 ∧
      Sub56PairEnergyDirect.digSq (2 * b) 8 t = R := by
  unfold sphere184 at ht
  exact Sub56PairEnergyDirect.mem_sphereSet.mp ht

theorem mem_shifted184 {b R x : ℕ} :
    x ∈ shifted184 b R ↔ ∃ t ∈ sphere184 b R, t + (2 * b) ^ 8 = x := by
  simp [shifted184]

theorem shifted184_bounds {b R x : ℕ} (hx : x ∈ shifted184 b R) :
    (2 * b) ^ 8 ≤ x ∧ x < 2 * (2 * b) ^ 8 := by
  obtain ⟨t, ht, rfl⟩ := mem_shifted184.mp hx
  have htlt := sphere184_lt ht
  omega

theorem mem_S184 {b R x : ℕ} :
    x ∈ S184 b R ↔ x = 0 ∨ x ∈ shifted184 b R ∨
      ∃ t ∈ shifted184 b R, 2 * t = x := by
  simp only [S184, Finset.mem_insert, Finset.mem_union, Finset.mem_image]

theorem mem_E184 {b R x : ℕ} :
    x ∈ E184 b R ↔ x = 0 ∨ ∃ t ∈ shifted184 b R, 2 * t = x := by
  simp only [E184, Finset.mem_insert, Finset.mem_image]

theorem S184_lt {b R x : ℕ} (hb : 0 < b) (hx : x ∈ S184 b R) :
    x < 4 * (2 * b) ^ 8 := by
  have hpos : 0 < (2 * b) ^ 8 := by positivity
  rcases mem_S184.mp hx with rfl | h | ⟨t, ht, rfl⟩
  · omega
  · have h2 := (shifted184_bounds h).2
    omega
  · have h2 := (shifted184_bounds ht).2
    omega

theorem E184_lt {b R x : ℕ} (hb : 0 < b) (hx : x ∈ E184 b R) :
    x < 4 * (2 * b) ^ 8 := by
  have hpos : 0 < (2 * b) ^ 8 := by positivity
  rcases mem_E184.mp hx with rfl | ⟨t, ht, rfl⟩
  · omega
  · have h2 := (shifted184_bounds ht).2
    omega

theorem card_shifted184 {b R : ℕ} :
    (shifted184 b R).card = (sphere184 b R).card := by
  unfold shifted184
  exact Finset.card_image_of_injective _
    (fun a b hab => by omega)

theorem card_E184 {b R : ℕ} (hb : 0 < b) :
    (E184 b R).card = (sphere184 b R).card + 1 := by
  have h0not : (0 : ℕ) ∉ (shifted184 b R).image (fun x => 2 * x) := by
    intro h0
    obtain ⟨t, ht, ht0⟩ := Finset.mem_image.mp h0
    have hge := (shifted184_bounds ht).1
    have hpos : 0 < (2 * b) ^ 8 := by positivity
    omega
  unfold E184
  rw [Finset.card_insert_of_notMem h0not,
    Finset.card_image_of_injective _ (fun a b hab => by omega : ∀ a b : ℕ, 2 * a = 2 * b → a = b),
    card_shifted184]

theorem card_S184 {b R : ℕ} (hb : 0 < b) :
    (S184 b R).card = 2 * (sphere184 b R).card + 1 := by
  have hdisj : Disjoint (shifted184 b R)
      ((shifted184 b R).image (fun x => 2 * x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := shifted184_bounds hx1
    have h2 := shifted184_bounds ht
    omega
  have h0not : (0 : ℕ) ∉ shifted184 b R ∪ (shifted184 b R).image (fun x => 2 * x) := by
    simp only [Finset.mem_union, not_or]
    constructor
    · intro h0
      have hge := (shifted184_bounds h0).1
      have hpos : 0 < (2 * b) ^ 8 := by positivity
      omega
    · intro h0
      obtain ⟨t, ht, ht0⟩ := Finset.mem_image.mp h0
      have hge := (shifted184_bounds ht).1
      have hpos : 0 < (2 * b) ^ 8 := by positivity
      omega
  unfold S184
  rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b hab => by omega : ∀ a b : ℕ, 2 * a = 2 * b → a = b),
    card_shifted184]
  ring

theorem image_cast184 {U : Finset ℕ} {p : ℕ} :
    (U.image (fun n : ℕ => (n : ℤ))).image (fun x : ℤ => (x : ZMod p))
      = U.image (fun n : ℕ => (n : ZMod p)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨n, hnU, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨n, hnU, ?_⟩
    exact (@Int.cast_natCast (ZMod p) _ n).symm
  · intro hz
    obtain ⟨n, hnU, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨(n : ℤ), Finset.mem_image.mpr ⟨n, hnU, rfl⟩, ?_⟩
    exact @Int.cast_natCast (ZMod p) _ n

theorem extSet38_S184_eq184 {p b R : ℕ} [NeZero p] (hb : 0 < b)
    (hp : 8 * (2 * b) ^ 8 < p) :
    Sub38ExtensionEnergy.extSet38
        ((S184 b R).image (fun n : ℕ => (n : ZMod p))) 1 (fun _ => 0)
      = (E184 b R).image (fun n : ℕ => (n : ZMod p)) := by
  ext a
  rw [Sub38ExtensionEnergy.mem_extSet38_iff]
  constructor
  · rintro ⟨haS, hall⟩
    obtain ⟨j, hj⟩ := hall 0
    obtain ⟨a0, ha0S, rfl⟩ := Finset.mem_image.mp haS
    obtain ⟨z0, hz0S, hz0⟩ := Finset.mem_image.mp hj.1
    -- hj.2 : (fun _ => 0) 0 + ↑a0 = ↑z0 + ↑z0
    have hcast : ((a0 : ℕ) : ZMod p) = ((2 * z0 : ℕ) : ZMod p) := by
      have h2 := hj.2
      rw [← hz0] at h2
      simp only [zero_add] at h2
      calc ((a0 : ℕ) : ZMod p) = (z0 : ZMod p) + (z0 : ZMod p) := h2
        _ = ((2 * z0 : ℕ) : ZMod p) := by push_cast; ring
    have ha0lt : a0 < p := lt_trans (S184_lt hb ha0S) (by omega)
    have hz0lt : 2 * z0 < p := by
      have h1 := S184_lt hb hz0S
      omega
    have hnat : a0 = 2 * z0 :=
      Sub56PairEnergyDirect.natCast_inj_of_lt ha0lt hz0lt hcast
    refine Finset.mem_image.mpr ⟨a0, ?_, rfl⟩
    rw [mem_E184]
    rcases mem_S184.mp hz0S with rfl | hz | ⟨t, ht, rfl⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨z0, hz, hnat.symm⟩
    · exfalso
      have hge : (2 * b) ^ 8 ≤ t := (shifted184_bounds ht).1
      have ha0ge : 4 * (2 * b) ^ 8 ≤ a0 := by omega
      have ha0lt4 := S184_lt hb ha0S
      omega
  · intro haE
    obtain ⟨a0, ha0E, rfl⟩ := Finset.mem_image.mp haE
    refine ⟨?_, fun j => ?_⟩
    · refine Finset.mem_image.mpr ⟨a0, ?_, rfl⟩
      rw [mem_S184]
      rcases mem_E184.mp ha0E with rfl | ⟨t, ht, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
    · rcases mem_E184.mp ha0E with rfl | ⟨t, ht, rfl⟩
      · exact ⟨0, Finset.mem_image.mpr ⟨0, by
          rw [mem_S184]; exact Or.inl rfl, by simp⟩, by simp⟩
      · refine ⟨(t : ZMod p), Finset.mem_image.mpr ⟨t, ?_, rfl⟩, by push_cast; ring⟩
        rw [mem_S184]
        exact Or.inr (Or.inl ht)

theorem midRepSum44_E184 {p b R : ℕ} [NeZero p] (hb : 0 < b)
    (hp : 8 * (2 * b) ^ 8 < p) :
    Sub44Propagation.midRepSum44 ((E184 b R).image (fun n : ℕ => (n : ZMod p)))
      = (((E184 b R).image (fun n : ℕ => (n : ZMod p))).card : ℝ) := by
  set E : Finset (ZMod p) := (E184 b R).image (fun n : ℕ => (n : ZMod p)) with hEdef
  have hrep1 : ∀ z ∈ E, Sub44Propagation.rep44 E (z + z) = 1 := by
    intro z hz
    obtain ⟨z0, hz0E, rfl⟩ := Finset.mem_image.mp hz
    have hfilter : ((E ×ˢ E).filter (fun q => q.1 + q.2 = (z0 : ZMod p) + (z0 : ZMod p)))
        = {((z0 : ZMod p), (z0 : ZMod p))} := by
      ext q
      obtain ⟨a, b2⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨haE, hbE⟩, hsum⟩
        obtain ⟨a0, ha0E, rfl⟩ := Finset.mem_image.mp haE
        obtain ⟨b0, hb0E, rfl⟩ := Finset.mem_image.mp hbE
        have hcast : ((a0 + b0 : ℕ) : ZMod p) = ((2 * z0 : ℕ) : ZMod p) := by
          push_cast
          rw [hsum]
          push_cast
          ring
        have ha0lt : a0 + b0 < p := by
          have h1 := E184_lt hb ha0E
          have h2 := E184_lt hb hb0E
          omega
        have hz0lt : 2 * z0 < p := by
          have h1 := E184_lt hb hz0E
          omega
        have hnat : a0 + b0 = 2 * z0 :=
          Sub56PairEnergyDirect.natCast_inj_of_lt ha0lt hz0lt hcast
        have hzz : a0 = z0 ∧ b0 = z0 := by
          rcases mem_E184.mp hz0E with rfl | ⟨ζ', hζ', rfl⟩
          · constructor <;> omega
          · obtain ⟨ζ, hζsph, hζ'eq⟩ := mem_shifted184.mp hζ'
            subst hζ'eq
            have hζ'ge : (2 * b) ^ 8 ≤ ζ + (2 * b) ^ 8 := by omega
            have hζ'lt := sphere184_lt hζsph
            rcases mem_E184.mp ha0E with rfl | ⟨α', hα', rfl⟩
            · rcases mem_E184.mp hb0E with rfl | ⟨β', hβ', rfl⟩
              · omega
              · exfalso
                have hβ1 := shifted184_bounds hβ'
                omega
            · rcases mem_E184.mp hb0E with rfl | ⟨β', hβ', rfl⟩
              · exfalso
                have hα1 := shifted184_bounds hα'
                omega
              · obtain ⟨α, hαsph, hα'eq⟩ := mem_shifted184.mp hα'
                obtain ⟨β, hβsph, hβ'eq⟩ := mem_shifted184.mp hβ'
                subst hα'eq; subst hβ'eq
                have hαβ : α + β = 2 * ζ := by omega
                have hαeqβ : α = β :=
                  Sub56PairEnergyDirect.eq_of_add_eq_two_mul_of_digSq_eq hb le_rfl
                    (by omega) (sphere184_mem hαsph).1 (sphere184_mem hζsph).1
                    (sphere184_mem hβsph).1 hαβ (sphere184_mem hαsph).2
                    (sphere184_mem hζsph).2 (sphere184_mem hβsph).2
                have hαeqζ : α = ζ := by omega
                constructor <;> omega
        exact ⟨by rw [hzz.1], by rw [hzz.2]⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hz, hz⟩, rfl⟩
    unfold Sub44Propagation.rep44
    rw [hfilter]
    simp
  unfold Sub44Propagation.midRepSum44
  rw [Finset.sum_congr rfl (fun z hz => by rw [hrep1 z hz])]
  simp

theorem tau1Canon_le_half_card184 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hS : 0 < S.card) :
    Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ) / 2 := by
  have hle := Sub57FinalAssembly.midRepSum44_le_sq_card (T := S)
  have hcpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  unfold Sub57FinalAssembly.tau1Canon
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (S.card : ℝ))]
  calc Sub44Propagation.midRepSum44 S ≤ (S.card : ℝ) ^ 2 := hle
    _ = (S.card : ℝ) / 2 * (2 * (S.card : ℝ)) := by ring

set_option maxRecDepth 8192 in
theorem not_hRep171_tuple184 {kf : ℕ} (hk1 : 1 ≤ kf) :
    ¬ ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
        (Sub69MdblBound.Mdbl kf) 2 := by
  intro h
  have hD126 : (2 : ℝ) ^ 126 ≤ Sub69MdblBound.Dd kf := Dd_ge_2pow126_184 hk1
  have hDpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le (by positivity) hD126
  obtain ⟨b, hb2, hble, hbge⟩ := exists_b184 hD126
  have hb0 : 0 < b := by omega
  obtain ⟨R, hRcard0⟩ := exists_sphere184 hb0 (b := b)
  have hRcard : (b : ℝ) ^ 6 / 8 ≤ ((sphere184 b R).card : ℝ) := hRcard0
  have hQ8pos : 0 < (2 * b) ^ 8 := by positivity
  obtain ⟨p, hpge, hpprime⟩ :=
    Nat.exists_infinite_primes (16 * (2 * b) ^ 8 + 1)
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hp8 : 8 * (2 * b) ^ 8 < p := by omega
  have hodd : Odd p := by
    apply hpprime.odd_of_ne_two
    omega
  set SZ : Finset ℤ := (S184 b R).image (fun n : ℕ => (n : ℤ)) with hSZdef
  set f : ℤ → ZMod p := fun x => (x : ZMod p) with hfdef
  set Sp : Finset (ZMod p) := (S184 b R).image (fun n : ℕ => (n : ZMod p)) with hSpdef
  set Ep : Finset (ZMod p) := (E184 b R).image (fun n : ℕ => (n : ZMod p)) with hEpdef
  have hSZcard : SZ.card = (S184 b R).card :=
    Finset.card_image_of_injective _ (fun a b hab => by exact_mod_cast hab)
  have hSZcardR : (SZ.card : ℝ) = 2 * ((sphere184 b R).card : ℝ) + 1 := by
    rw [hSZcard, card_S184 hb0]
    push_cast
    ring
  have hSpcardN : Sp.card = (S184 b R).card :=
    Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => lt_trans (S184_lt hb0 hx) (by omega))
  have hEpcardN : Ep.card = (E184 b R).card :=
    Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => lt_trans (E184_lt hb0 hx) (by omega))
  have hEpcardR : (Ep.card : ℝ) = ((sphere184 b R).card : ℝ) + 1 := by
    rw [hEpcardN, card_E184 hb0]
    push_cast
    ring
  have hsposR : (0 : ℝ) < ((sphere184 b R).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hRcard
  have hSZne : SZ.Nonempty := by
    rw [← Finset.card_pos, hSZcard, card_S184 hb0]
    have : 0 < (sphere184 b R).card := by exact_mod_cast hsposR
    omega
  have himgSZ : SZ.image f = Sp := image_cast184
  have hsumSZ : (SZ + SZ).card ≤ 8 * (2 * b) ^ 8 := by
    calc (SZ + SZ).card
        ≤ ((Finset.Icc 0 (8 * (2 * b) ^ 8 - 1)).image
            (fun n : ℕ => (n : ℤ))).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨a, ha, b2, hb2, rfl⟩ := Finset.mem_add.mp hu
          rw [hSZdef] at ha hb2
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hb2
          refine Finset.mem_image.mpr ⟨x + y, ?_, by push_cast; ring⟩
          rw [Finset.mem_Icc]
          have h1 := S184_lt hb0 hxS
          have h2 := S184_lt hb0 hyS
          omega
      _ ≤ (Finset.Icc 0 (8 * (2 * b) ^ 8 - 1)).card := Finset.card_image_le
      _ = 8 * (2 * b) ^ 8 := by
          rw [Nat.card_Icc]
          omega
  have hdouble : ((SZ + SZ).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (SZ.card : ℝ) := by
    have hle1 : ((SZ + SZ).card : ℝ) ≤ (2048 : ℝ) * (b : ℝ) ^ 8 := by
      have hcast : ((SZ + SZ).card : ℝ)
          ≤ ((8 * (2 * b) ^ 8 : ℕ) : ℝ) := by exact_mod_cast hsumSZ
      have heq : ((8 * (2 * b) ^ 8 : ℕ) : ℝ) = (2048 : ℝ) * (b : ℝ) ^ 8 := by
        push_cast
        ring
      rwa [heq] at hcast
    have hle2 : (256 : ℝ) * (b : ℝ) ^ 8 ≤ Sub69MdblBound.Dd kf * (SZ.card : ℝ) := by
      calc (256 : ℝ) * (b : ℝ) ^ 8 ≤ ((b : ℝ) ^ 6 / 4) * Sub69MdblBound.Dd kf := by
            have heq256 : (256 : ℝ) * (b : ℝ) ^ 8
                = ((b : ℝ) ^ 6 / 4) * (1024 * (b : ℝ) ^ 2) := by ring
            rw [heq256]
            exact mul_le_mul_of_nonneg_left
              (by linarith : 1024 * (b : ℝ) ^ 2 ≤ Sub69MdblBound.Dd kf) (by positivity)
        _ ≤ (SZ.card : ℝ) * Sub69MdblBound.Dd kf := by
            apply mul_le_mul_of_nonneg_right _ hDpos.le
            rw [hSZcardR]
            linarith
        _ = Sub69MdblBound.Dd kf * (SZ.card : ℝ) := by ring
    -- 2048·b^8 bound needs the stronger factor; redo with 8192·b² ≤ Dd:
    have hle3 : (2048 : ℝ) * (b : ℝ) ^ 8
        ≤ Sub69MdblBound.Dd kf * (SZ.card : ℝ) := by
      calc (2048 : ℝ) * (b : ℝ) ^ 8
          = ((b : ℝ) ^ 6 / 4) * (8192 * (b : ℝ) ^ 2) := by ring
        _ ≤ ((b : ℝ) ^ 6 / 4) * Sub69MdblBound.Dd kf :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (SZ.card : ℝ) * Sub69MdblBound.Dd kf := by
            apply mul_le_mul_of_nonneg_right _ hDpos.le
            rw [hSZcardR]
            linarith
        _ = Sub69MdblBound.Dd kf * (SZ.card : ℝ) := by ring
    exact le_trans hle1 hle3
  have hf : IsAddFreimanIso 2 (↑SZ : Set ℤ) (↑(SZ.image f) : Set (ZMod p)) f := by
    have h := Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval
      (S := SZ) (N := p) (lo := 0) (hi := (((4 * (2 * b) ^ 8 : ℕ)) : ℤ))
      (by
        intro x hx
        rw [hSZdef] at hx
        obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨Int.natCast_nonneg n, ?_⟩
        exact_mod_cast (S184_lt hb0 hnS).le)
      (by
        have hcastZ : (2 : ℤ) * (((4 * (2 * b) ^ 8 : ℕ)) : ℤ) < (p : ℤ) := by
          have h8 : 2 * (4 * (2 * b) ^ 8) < p := by omega
          exact_mod_cast h8
        simp only [sub_zero]
        exact hcastZ)
    exact h
  have hNbound : (p : ℝ) ≤ 8 * (p : ℝ) ^ 4 * (SZ.card : ℝ) + 1 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 0 < p := hpprime.pos
      exact_mod_cast this
    have hs1 : (1 : ℝ) ≤ (SZ.card : ℝ) := by
      rw [hSZcardR]
      linarith [hsposR]
    have hppow : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
    have hmul : (p : ℝ) * 1 ≤ (p : ℝ) ^ 4 * (SZ.card : ℝ) :=
      mul_le_mul hppow hs1 zero_le_one (by positivity)
    linarith
  have hRepS := h SZ (p : ℝ) p SZ f hSZne hdouble (Finset.Subset.refl _)
    (by have hnn : (0 : ℝ) ≤ (SZ.card : ℝ) := Nat.cast_nonneg _; linarith)
    hf hNbound hodd
  rw [himgSZ] at hRepS
  have hSppos : 0 < Sp.card := by
    rw [hSpcardN, card_S184 hb0]
    have : 0 < (sphere184 b R).card := by exact_mod_cast hsposR
    omega
  have hτle : Sub57FinalAssembly.tau1Canon Sp ≤ (Ep.card : ℝ) := by
    have h1 := tau1Canon_le_half_card184 hSppos (S := Sp)
    have hSpR : (Sp.card : ℝ) = 2 * ((sphere184 b R).card : ℝ) + 1 := by
      rw [hSpcardN, card_S184 hb0]
      push_cast
      ring
    rw [hSpR] at h1
    rw [hEpcardR]
    linarith
  have hgood : (fun _ : Fin 1 => (0 : ZMod p)) ∈
      goodPrefixes Sp
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon Sp)
          (1 * (Sub69MdblBound.Mdbl kf) ^ 2)) (0 + 1) := by
    rw [mem_goodPrefixes_succ]
    refine ⟨?_, ?_⟩
    · rw [mem_goodTuples_one_iff]
      refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
      exact mem_S184.mpr (Or.inl rfl)
    · rw [Sub44Propagation.tau44_one,
        Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38,
        extSet38_S184_eq184 hb0 hp8]
      exact hτle
  have hle := hRepS 0 (fun _ : Fin 1 => (0 : ZMod p)) hgood
  simp only [one_mul] at hle
  rw [show Sub38ExtensionEnergy.extSet38 Sp (0 + 1) (fun _ : Fin 1 => (0 : ZMod p)) = Ep from
      extSet38_S184_eq184 hb0 hp8,
    show Sub44Propagation.midRepSum44 Ep = (Ep.card : ℝ) from
      midRepSum44_E184 hb0 hp8, hEpcardR] at hle
  have hMdblpos : (0 : ℝ) < (Sub69MdblBound.Mdbl kf) ^ 2 := by
    have hpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf := by
      unfold Sub69MdblBound.Mdbl
      linarith
    positivity
  have hsle : ((sphere184 b R).card : ℝ) + 1 ≤ (Sub69MdblBound.Mdbl kf) ^ 2 :=
    Sub56PairEnergyDirect.le_of_sq_div_le_self (by linarith) hMdblpos hle
  have hsize : (Sub69MdblBound.Mdbl kf) ^ 2 < ((sphere184 b R).card : ℝ) + 1 := by
    have h53 : (32 : ℝ) * 65536 ^ 3 < Sub69MdblBound.Dd kf := by
      have heq53 : (32 : ℝ) * 65536 ^ 3 = (2 : ℝ) ^ 53 := by norm_num
      have hlt53 : (2 : ℝ) ^ 53 < (2 : ℝ) ^ 126 := by
        have hfac : (2 : ℝ) ^ 126 = (2 : ℝ) ^ 53 * (2 : ℝ) ^ 73 := by
          rw [← pow_add]
        have hgt1 : (1 : ℝ) < (2 : ℝ) ^ 73 :=
          one_lt_pow₀ (by norm_num) (by norm_num)
        rw [hfac]
        exact (lt_mul_iff_one_lt_right (by positivity)).mpr hgt1
      rw [heq53]
      exact lt_of_lt_of_le hlt53 hD126
    have hlt4 : (Sub69MdblBound.Mdbl kf) ^ 2 < (b : ℝ) ^ 6 / 8 := by
      calc (Sub69MdblBound.Mdbl kf) ^ 2 = 4 * (Sub69MdblBound.Dd kf) ^ 2 := by
            unfold Sub69MdblBound.Mdbl
            ring
        _ < (Sub69MdblBound.Dd kf / 65536) ^ 3 / 8 := by
            have he : (Sub69MdblBound.Dd kf / 65536) ^ 3 / 8
                = (Sub69MdblBound.Dd kf) ^ 3 / (8 * 65536 ^ 3) := by ring
            rw [he, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8 * 65536 ^ 3)]
            have hmul2 : (Sub69MdblBound.Dd kf) ^ 2 * (32 * 65536 ^ 3)
                < (Sub69MdblBound.Dd kf) ^ 2 * Sub69MdblBound.Dd kf :=
              mul_lt_mul_of_pos_left h53 (by positivity)
            calc 4 * (Sub69MdblBound.Dd kf) ^ 2 * (8 * 65536 ^ 3)
                = (Sub69MdblBound.Dd kf) ^ 2 * (32 * 65536 ^ 3) := by ring
              _ < (Sub69MdblBound.Dd kf) ^ 2 * Sub69MdblBound.Dd kf := hmul2
              _ = (Sub69MdblBound.Dd kf) ^ 3 := by ring
        _ ≤ ((b : ℝ) ^ 2) ^ 3 / 8 := by
            have hpow3 := pow_le_pow_left₀
              (show (0 : ℝ) ≤ Sub69MdblBound.Dd kf / 65536 by positivity) hbge 3
            linarith
        _ = (b : ℝ) ^ 6 / 8 := by ring
    linarith [hRcard]
  exact absurd hsle (not_le_of_gt hsize)

theorem not_hRep171_184 {x : ℝ}
    (hx61 : 1 ≤ Nat.floor (oneThirteenthScale x)) :
    ¬ ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
        (Sub69MdblBound.Mdbl (Nat.floor (oneThirteenthScale x))) 2 :=
  not_hRep171_tuple184 hx61

/-! ## §5. `ExtStageOrSmall181` alone is FALSE as a ∀-tuple statement

Stage unions lie in `Icc 1 n`, hence every element is `≥ 1`
(`stageUnion_one_le184`).  For `X'' = [0,2M]` in `ℤ` cast into a large
prime modulus, the prefix `(0)` is good, `Ext(0)` is the evens,
`|Ext(0)| = M+1 > K`, and the preimage contains `0`, so it is not a
stage union.  This refutes the ∀-tuple `ExtStageOrSmall181` at every
`K` (in particular both `8·exp(363kf)` and `(Mdbl kf)^2`).  (For
assembly-produced `X'' ⊆ Icc 1 ⌊exp x⌋` the element `0` is absent; this
obstruction is ∀-tuple, and §6 bypasses `ExtStageOrSmall181` entirely.) -/

theorem stageUnion_one_le184 {kf : ℕ} {Xext : Finset ℤ}
    (h : StageUnion181 kf Xext) {x : ℤ} (hx : x ∈ Xext) : 1 ≤ x := by
  obtain ⟨n, D, Q, t, Z, Sseq, hZ, _hcard, _hD, _hQ, _ht2, _hSsub, hXeq, _⟩ := h
  rw [hXeq] at hx
  obtain ⟨i, _hi, hxi⟩ := Finset.mem_biUnion.mp hx
  have hxZi : x ∈ Z i := Finset.sdiff_subset hxi
  have hxIcc := hZ.1 i hxZi
  rw [Finset.mem_Icc] at hxIcc
  exact hxIcc.1

theorem evens_card184 (M : ℕ) :
    ((Finset.Icc 0 (2 * M)).filter Even).card = M + 1 := by
  have hfilter : (Finset.Icc 0 (2 * M)).filter (fun n => Even n)
      = (Finset.range (M + 1)).image (fun k => 2 * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, hn2M⟩, ⟨k, hk⟩⟩
      refine ⟨k, by omega, by omega⟩
    · rintro ⟨k, hkM, rfl⟩
      refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨k, by ring⟩⟩
  rw [hfilter, Finset.card_image_of_injective _
    (fun a b hab => by omega : ∀ a b : ℕ, 2 * a = 2 * b → a = b),
    Finset.card_range]

theorem extSet38_evens184 {p M : ℕ} [NeZero p] (hp : 4 * M < p) :
    Sub38ExtensionEnergy.extSet38
        ((Finset.Icc 0 (2 * M)).image (fun n : ℕ => (n : ZMod p))) 1 (fun _ => 0)
      = ((Finset.Icc 0 (2 * M)).filter (fun n => Even n)).image
          (fun n : ℕ => (n : ZMod p)) := by
  ext a
  rw [Sub38ExtensionEnergy.mem_extSet38_iff]
  constructor
  · rintro ⟨haS, hall⟩
    obtain ⟨j, hj⟩ := hall 0
    obtain ⟨a0, ha0I, rfl⟩ := Finset.mem_image.mp haS
    obtain ⟨z0, hz0I, hz0⟩ := Finset.mem_image.mp hj.1
    have hcast : ((a0 : ℕ) : ZMod p) = ((2 * z0 : ℕ) : ZMod p) := by
      have h2 := hj.2
      rw [← hz0] at h2
      simp only [zero_add] at h2
      calc ((a0 : ℕ) : ZMod p) = (z0 : ZMod p) + (z0 : ZMod p) := h2
        _ = ((2 * z0 : ℕ) : ZMod p) := by push_cast; ring
    rw [Finset.mem_Icc] at ha0I hz0I
    have hnat : a0 = 2 * z0 :=
      Sub56PairEnergyDirect.natCast_inj_of_lt (by omega) (by omega) hcast
    refine Finset.mem_image.mpr ⟨a0, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha0I.2⟩, ⟨z0, by omega⟩⟩, rfl⟩
  · intro haE
    obtain ⟨a0, ha0F, rfl⟩ := Finset.mem_image.mp haE
    rw [Finset.mem_filter] at ha0F
    rw [Finset.mem_Icc] at ha0F
    obtain ⟨⟨-, ha0le⟩, ⟨k, hk⟩⟩ := ha0F
    refine ⟨Finset.mem_image.mpr ⟨a0, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha0le⟩, rfl⟩,
      fun j => ?_⟩
    refine ⟨(k : ZMod p), Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, by omega⟩, rfl⟩, ?_⟩
    simp only []
    rw [hk]
    push_cast
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem not_extStageOrSmall_forall184 {kf : ℕ} (hk1 : 1 ≤ kf) (K : ℝ) :
    ¬ ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ExtStageOrSmall181 kf X'' f
        (Sub57FinalAssembly.tau1Canon (X''.image f)) K := by
  intro h
  obtain ⟨M0, hM0⟩ := exists_nat_gt K
  set M := max M0 1 with hMdef
  have hMpos : 1 ≤ M := Nat.le_max_right _ _
  have hMK : K < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast Nat.le_max_left M0 1)
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (4 * M + 1)
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hp4M : 4 * M < p := by omega
  have hodd : Odd p := by
    apply hpprime.odd_of_ne_two
    omega
  set X'' : Finset ℤ := (Finset.Icc 0 (2 * M)).image (fun n : ℕ => (n : ℤ)) with hXdef
  set f : ℤ → ZMod p := fun x => (x : ZMod p) with hfdef
  have hXcardN : X''.card = 2 * M + 1 := by
    rw [hXdef, Finset.card_image_of_injective _
      (fun a b hab => by exact_mod_cast hab), Nat.card_Icc]
    omega
  have hXne : X''.Nonempty := by
    rw [hXdef]
    exact ⟨0, Finset.mem_image.mpr ⟨0, by simp, by simp⟩⟩
  have hD126 : (2 : ℝ) ^ 126 ≤ Sub69MdblBound.Dd kf := Dd_ge_2pow126_184 hk1
  have hDd2 : (2 : ℝ) ≤ Sub69MdblBound.Dd kf := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ 126 := by
      have h := le_self_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show (126 : ℕ) ≠ 0 by norm_num)
      simpa using h
    exact le_trans h2le hD126
  have hdouble : ((X'' + X'').card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (X''.card : ℝ) := by
    have hsum : (X'' + X'').card ≤ 4 * M + 1 := by
      calc (X'' + X'').card
          ≤ ((Finset.Icc 0 (4 * M)).image (fun n : ℕ => (n : ℤ))).card := by
            apply Finset.card_le_card
            intro u hu
            obtain ⟨a, ha, b2, hb2, rfl⟩ := Finset.mem_add.mp hu
            rw [hXdef] at ha hb2
            obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hb2
            rw [Finset.mem_Icc] at hxI hyI
            refine Finset.mem_image.mpr ⟨x + y, Finset.mem_Icc.mpr
              ⟨Nat.zero_le _, by omega⟩, by push_cast; ring⟩
        _ ≤ (Finset.Icc 0 (4 * M)).card := Finset.card_image_le
        _ = 4 * M + 1 := by rw [Nat.card_Icc]; omega
    have h1 : ((X'' + X'').card : ℝ) ≤ 4 * (M : ℝ) + 1 := by
      have hcast : ((X'' + X'').card : ℝ) ≤ ((4 * M + 1 : ℕ) : ℝ) := by
        exact_mod_cast hsum
      push_cast at hcast
      linarith
    have h2 : (4 * (M : ℝ) + 1) ≤ Sub69MdblBound.Dd kf * (2 * (M : ℝ) + 1) := by
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hDd2
        (show (0 : ℝ) ≤ 2 * (M : ℝ) + 1 by positivity)
      linarith
    rw [hXcardN] 
    push_cast
    exact le_trans h1 h2
  have hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod p)) f := by
    have h := Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval
      (S := X'') (N := p) (lo := 0) (hi := (((2 * M : ℕ)) : ℤ))
      (by
        intro x hx
        rw [hXdef] at hx
        obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_Icc] at hnI
        refine ⟨Int.natCast_nonneg n, ?_⟩
        exact_mod_cast hnI.2)
      (by
        have hcastZ : (2 : ℤ) * (((2 * M : ℕ)) : ℤ) < (p : ℤ) := by
          have h8 : 2 * (2 * M) < p := by omega
          exact_mod_cast h8
        simp only [sub_zero]
        exact hcastZ)
    exact h
  have hNbound : (p : ℝ) ≤ 8 * (p : ℝ) ^ 4 * (X''.card : ℝ) + 1 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 0 < p := hpprime.pos
      exact_mod_cast this
    have hs1 : (1 : ℝ) ≤ (X''.card : ℝ) := by
      rw [hXcardN]
      push_cast
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      linarith
    have hppow : (p : ℝ) ≤ (p : ℝ) ^ 4 := le_self_pow₀ hp1 (by norm_num)
    have hmul : (p : ℝ) * 1 ≤ (p : ℝ) ^ 4 * (X''.card : ℝ) :=
      mul_le_mul hppow hs1 zero_le_one (by positivity)
    linarith
  have hExt := h X'' (p : ℝ) p X'' f hXne hdouble (Finset.Subset.refl _)
    (by have hnn : (0 : ℝ) ≤ (X''.card : ℝ) := Nat.cast_nonneg _; linarith)
    hf hNbound hodd
  set Sp : Finset (ZMod p) :=
    (Finset.Icc 0 (2 * M)).image (fun n : ℕ => (n : ZMod p)) with hSpdef
  have himg : X''.image f = Sp := image_cast184
  rw [himg] at hExt
  have hSpcardN : Sp.card = 2 * M + 1 := by
    rw [hSpdef, Sub56PairEnergyDirect.card_image_natCast
      (fun x hx => by rw [Finset.mem_Icc] at hx; omega), Nat.card_Icc]
    omega
  have hSppos : 0 < Sp.card := by omega
  have hτle : Sub57FinalAssembly.tau1Canon Sp ≤
      ((Sub38ExtensionEnergy.extSet38 Sp 1 (fun _ => 0)).card : ℝ) := by
    have h1 := tau1Canon_le_half_card184 hSppos (S := Sp)
    rw [extSet38_evens184 hp4M] 
    have hcard : (((Finset.Icc 0 (2 * M)).filter (fun n => Even n)).image
        (fun n : ℕ => (n : ZMod p))).card = M + 1 := by
      rw [Sub56PairEnergyDirect.card_image_natCast
        (fun x hx => by
          rw [Finset.mem_filter, Finset.mem_Icc] at hx; omega), evens_card184]
    rw [hSpcardN] at h1
    push_cast at h1 ⊢
    rw [hcard]
    push_cast
    linarith
  have hgood : (fun _ : Fin 1 => (0 : ZMod p)) ∈
      goodPrefixes Sp
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon Sp) K) (0 + 1) := by
    rw [mem_goodPrefixes_succ]
    refine ⟨?_, ?_⟩
    · rw [mem_goodTuples_one_iff]
      refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
      simp
    · rw [Sub44Propagation.tau44_one,
        Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38]
      exact hτle
  have hgood' : (fun _ : Fin 1 => (0 : ZMod p)) ∈
      goodPrefixes (X''.image f)
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon Sp) K) (0 + 1) := by
    rw [himg]
    exact hgood
  have hext_eq : Sub38ExtensionEnergy.extSet38 Sp (0 + 1) (fun _ : Fin 1 => (0 : ZMod p))
      = ((Finset.Icc 0 (2 * M)).filter (fun n => Even n)).image
          (fun n : ℕ => (n : ZMod p)) :=
    extSet38_evens184 hp4M
  rcases hExt 0 (fun _ : Fin 1 => (0 : ZMod p)) hgood' with hsmall | hstage
  · rw [himg, hext_eq] at hsmall
    have hcard : (((Finset.Icc 0 (2 * M)).filter (fun n => Even n)).image
        (fun n : ℕ => (n : ZMod p))).card = M + 1 := by
      rw [Sub56PairEnergyDirect.card_image_natCast
        (fun x hx => by rw [Finset.mem_filter, Finset.mem_Icc] at hx; omega),
        evens_card184]
    rw [hcard] at hsmall
    push_cast at hsmall
    linarith
  · have h0mem : (0 : ℤ) ∈ X''.filter
        (fun x => f x ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) (0 + 1)
          (fun _ => 0)) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hXdef]
        exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩
      · rw [himg, hext_eq]
        refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
        · simp
        · rw [hfdef]
          simp
    have hge := stageUnion_one_le184 hstage h0mem
    omega

/-! ## §6. Produced tuples: definition, existence, and the corrected final bound

Assembly production path (verbatim from `Sub166AssemblyScale.final_interval_bound166`
lines 835–885, which replicates `TuranConflict.final_interval_bound`):
Sub80 discharge at `A = Icc 1 ⌊exp x⌋₊` → `exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`
(single stage failure `i`, `Sfail`, `X = stageCandidate Z i Sfail`, `Y = Z i`)
→ `ssv87_of_thresholdData` (`Y0,Xp`) → `exists_odd_N_and_embedding`
(`N,X'',f` via Beker/Ruzsa half-interval subset).  The produced `X''` is
therefore a half-interval subset of `Xp ⊆ Y0 ∩ stageCandidate Z i Sfail`
at ONE stage `i` — not a union over `2 ≤ i ≤ t`, and no stage equality is
exported by `exists_odd_N_and_embedding`/`ssv87_of_thresholdData`.
`ProducedTuple184` is exactly this retained-witness package (components
only from the produced-package hypotheses), and
`final_conditional_produced184_exp` is the weakest correct replacement:
`hP1`/`hRep` assumed only for `ProducedTuple184` tuples (the assembly
applies them only there), with `ExtStageOrSmall181` bypassed. -/

def ProducedTuple184 {x : ℝ} {N : ℕ} [NeZero N] (Xp X'' : Finset ℤ)
    (f : ℤ → ZMod N) : Prop :=
  ∃ (t : ℕ) (Z : ℕ → Finset ℤ) (i : ℕ) (Sfail Y0 : Finset ℤ) (d : ℕ),
    Sub42PrefixBridge.PrefixFamily
        (Finset.Icc 1 (((Nat.floor (Real.exp x)) : ℕ) : ℤ)) Z ∧
    (∀ j, 0 < j → j ≤ t →
      (Z j).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
        * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ j) ∧
    0 < i ∧ Sfail ⊆ Z (i - 1) ∧
    Sub42PrefixBridge.SumFreeWrt Sfail
      (Finset.Icc 1 (((Nat.floor (Real.exp x)) : ℕ) : ℤ)) ∧
    Sub39FinalAssembly.ThresholdData (Nat.floor (oneThirteenthScale x))
      (Sub42PrefixBridge.stageCandidate Z i Sfail) (Z i) d ∧
    oneThirteenthThreshold (1 / 1024) (Nat.floor (oneThirteenthScale x))
      ≤ ((Sub42PrefixBridge.stageCandidate Z i Sfail).card : ℝ) ∧
    Y0 ⊆ Z i ∧ (∀ y ∈ Y0, y + y ∉ Z i) ∧
    Xp ⊆ Y0 ∩ Sub42PrefixBridge.stageCandidate Z i Sfail ∧
    ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) * (Xp.card : ℝ) ∧
    (∀ a ∈ Xp, a + a ∉ Z i) ∧ Xp.Nonempty ∧
    oneThirteenthThreshold (1 / 1024) (Nat.floor (oneThirteenthScale x))
      ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 29 * (Xp.card : ℝ) ∧
    (∀ K ⊆ Sub42PrefixBridge.stageCandidate Z i Sfail,
      K.card = Nat.floor (oneThirteenthScale x) →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z i) ∧
    Odd N ∧ 4 * (2 • Xp - 2 • Xp).card < N ∧ N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
    X'' ⊆ Xp ∧ ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
    ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4
      * (Xp.card : ℝ) + 1) ∧
    ∃ (q : ℕ) (lam : ZMod q) (lo hi : ℕ), lo ≤ hi ∧ hi - lo ≤ (q - 1) / 2 ∧
      ∀ a ∈ X'', lo ≤ (lam * (a : ZMod q)).val ∧ (lam * (a : ZMod q)).val ≤ hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem produced_package184 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      * (x / Real.log x))) :
    ∃ (t : ℕ) (Z : ℕ → Finset ℤ) (Xp : Finset ℤ) (N : ℕ) (_inst : NeZero N)
        (X'' : Finset ℤ) (f : ℤ → ZMod N),
      @ProducedTuple184 x N _inst Xp X'' f := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  obtain ⟨t, Z, hApos, hZpref, _hMbound, hA1, hA2, hkbig60, hDthr, _hk2,
    _htle, _htgt, hZcard, _hZstep⟩ :=
    Sub80HHostDischarge.sub80_hhost_discharge_interval hx hx61 hc0 hc hMboundReal
  -- Stage-failure data at a single stage (replication of
  -- `exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`, retaining i,Sfail).
  have hfree_empty : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ)
      (Finset.Icc 1 (((Nat.floor (Real.exp x)) : ℕ) : ℤ)) := by
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  have hMr_nonneg : (0 : ℝ) ≤ Mr := by
    have h0 := hMboundReal ∅ (Finset.empty_subset _) hfree_empty
    simpa using h0
  set Mnat : ℕ := Nat.floor Mr with hMnatdef
  have hMboundNat : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      S.card ≤ Mnat := by
    intro S hS hfree
    exact Nat.le_floor (hMboundReal S hS hfree)
  have hlt_nat : (Mnat : ℝ)
      < c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x)) :=
    lt_of_le_of_lt (Nat.floor_le hMr_nonneg) hlt
  have hstage := Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold
    (M := Mnat) hApos hZpref hMboundNat hA1 hA2 hlt_nat
  obtain ⟨i, Sfail, X, Y, hi0, hSfailsub, hSfree, hXeq, hYeq, hDX, hnearX, hnoX,
    _hfail⟩ := hstage
  subst hXeq
  subst hYeq
  obtain ⟨d, hdata⟩ :=
    Sub47StageToThreshold.sub47_exists_thresholdData_of_stageData
      hApos (hZpref.1 i) hkbig60 hDthr rfl rfl hDX hnearX hnoX
  have hthrX : oneThirteenthThreshold (1 / 1024) kf
      ≤ ((Sub42PrefixBridge.stageCandidate Z i Sfail).card : ℝ) :=
    le_trans hDthr (by exact_mod_cast hDX)
  obtain ⟨Y0, Xp, hY0sub, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne, hthrXp⟩ :=
    Sub87IntervalFinal.ssv87_of_thresholdData hdata hthrX
  -- Odd modulus (Beker/Ruzsa range).
  obtain ⟨N, hNodd, hNgt, hNle⟩ :=
    Sub29Pullback.exists_odd_N_twice (2 • Xp - 2 • Xp).card
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  haveI : NeZero N := ⟨hNpos.ne'⟩
  -- Beker/Ruzsa construction, replicated from
  -- `Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod` retaining q,lam,lo,hi.
  set D : Finset ℤ := 2 • Xp - 2 • Xp with hDdef
  obtain ⟨m, hmX, hm⟩ := Xp.exists_min_image id hXpne
  obtain ⟨M, hMX, hM⟩ := Xp.exists_max_image id hXpne
  have hmle : ∀ a ∈ Xp, m ≤ a := fun a ha => hm a ha
  have hMle : ∀ a ∈ Xp, a ≤ M := fun a ha => hM a ha
  have hmM : m ≤ M := hmle M hMX
  set R : ℕ := (M - m).toNat with hRdef
  have hRcast : ((R : ℤ)) = M - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hmM)
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (2 * R + 3)
  haveI : Fact q.Prime := ⟨hqprime⟩
  haveI : NeZero q := ⟨hqprime.pos.ne'⟩
  have hq2 : 2 ≤ q := hqprime.two_le
  have hqpos : 0 < q := hqprime.pos
  have hdiamD : ∀ d ∈ D, |d| < (q : ℤ) := by
    intro d hd
    rw [hDdef, two_nsmul] at hd
    obtain ⟨piz, hpiz, s, hs, hps⟩ := Finset.mem_sub.mp hd
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hpiz
    obtain ⟨c, hc, e, he, hce⟩ := Finset.mem_add.mp hs
    have hd_eq : d = (a + b) - (c + e) := by linarith
    have hqlt0 : 2 * (M - m) < (q : ℤ) := by
      have hnat : 2 * R < q := by omega
      have h1 : (2 : ℤ) * (R : ℤ) < (q : ℤ) := by exact_mod_cast hnat
      rwa [hRcast] at h1
    rw [hd_eq, abs_lt]
    have h1 := hmle a ha
    have h2 := hMle a ha
    have h3 := hmle b hb
    have h4 := hMle b hb
    have h5 := hmle c hc
    have h6 := hMle c hc
    have h7 := hmle e he
    have h8 := hMle e he
    constructor <;> linarith
  have hdcast : ∀ d ∈ D, d ≠ 0 → (d : ZMod q) ≠ 0 := by
    intro d hd hd0 hcast
    exact hd0 (Sub26FreimanEmb.eq_zero_of_natCast_dvd_of_abs_lt
      ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp hcast) (hdiamD d hd))
  obtain ⟨lam, hlam0, hlamgood⟩ :=
    Sub26FreimanEmb.exists_good_dilation (D := D) (N := N) (q := q)
      hqprime hNgt hdiamD
  set v : ℤ → ℕ := fun a => (lam * (a : ZMod q)).val with hvdef
  have hvlt : ∀ a ∈ Xp, v a < q := fun a _ => ZMod.val_lt _
  have hvgcast : ∀ a, ((v a : ℕ) : ZMod q) = lam * (a : ZMod q) := by
    intro a
    simp only [hvdef]
    exact ZMod.natCast_zmod_val _
  obtain ⟨X'', hX''sub, hX''card, lo, hi, hlohi, hlen, hSbound⟩ :=
    Sub26FreimanEmb.exists_subset_half_and_interval_of_val_lt
      (X' := Xp) (v := v) (q := q) hq2 hvlt
  set f : ℤ → ZMod N := fun a => (((v a : ℤ)) : ZMod N) with hfdef
  have hiff : ∀ a ∈ X'', ∀ b ∈ X'', ∀ c ∈ X'', ∀ d ∈ X'',
      (f a + f b = f c + f d ↔ a + b = c + d) := by
    intro a ha b hb c hc d hd
    have haX : a ∈ Xp := hX''sub ha
    have hbX : b ∈ Xp := hX''sub hb
    have hcX : c ∈ Xp := hX''sub hc
    have hdX : d ∈ Xp := hX''sub hd
    have hbnd : ∀ x ∈ X'', (lo : ℤ) ≤ ((v x : ℤ)) ∧ ((v x : ℤ)) ≤ (hi : ℤ) :=
      fun x hx => ⟨by exact_mod_cast (hSbound x hx).1,
        by exact_mod_cast (hSbound x hx).2⟩
    have hlen_int : 2 * ((hi : ℤ) - (lo : ℤ)) ≤ (q : ℤ) - 1 := by
      have hnat : 2 * (hi - lo) ≤ q - 1 := by omega
      zify [hlohi, show 1 ≤ q by omega] at hnat
      exact hnat
    set Δ : ℤ := ((v a : ℤ) + (v b : ℤ)) - ((v c : ℤ) + (v d : ℤ)) with hΔdef
    have hΔabs : |Δ| < (q : ℤ) := by
      have h1 := hbnd a ha
      have h2 := hbnd b hb
      have h3 := hbnd c hc
      have h4 := hbnd d hd
      rw [hΔdef, abs_lt]
      constructor <;>
        linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hlen_int]
    set d0 : ℤ := (a + b) - (c + d) with hd0def
    have hd0D : d0 ∈ D :=
      Sub26FreimanEmb.sub_mem_two_nsmul_sub_two_nsmul haX hbX hcX hdX
    have hd0abs : |d0| < (q : ℤ) := hdiamD d0 hd0D
    have hcastqΔ : ((Δ : ℤ) : ZMod q) = lam * ((d0 : ℤ) : ZMod q) := by
      rw [hΔdef, hd0def]
      push_cast
      rw [hvgcast a, hvgcast b, hvgcast c, hvgcast d]
      ring
    have hcastNΔ : ((Δ : ℤ) : ZMod N) = f a + f b - (f c + f d) := by
      rw [hΔdef]
      simp only [hfdef]
      push_cast
      ring
    constructor
    · intro hsumf
      have hΔ0cast : ((Δ : ℤ) : ZMod N) = 0 := by
        rw [hcastNΔ, hsumf, sub_self]
      have hNdvd : (N : ℤ) ∣ Δ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hΔ0cast
      by_cases hd0z : d0 = 0
      · linarith
      · exfalso
        have hd0cast : (d0 : ZMod q) ≠ 0 := hdcast d0 hd0D hd0z
        have hΔne : Δ ≠ 0 := by
          intro hΔz
          have hzz : lam * ((d0 : ℤ) : ZMod q) = 0 := by
            rw [← hcastqΔ, hΔz]
            simp
          rcases mul_eq_zero.mp hzz with h | h
          · exact hlam0 h
          · exact hd0cast h
        set r : ℕ := (lam * ((d0 : ℤ) : ZMod q)).val with hrdef
        have hprod0 : lam * ((d0 : ℤ) : ZMod q) ≠ 0 :=
          mul_ne_zero hlam0 hd0cast
        have hrpos : 0 < r :=
          Nat.pos_of_ne_zero (fun hv => hprod0 ((ZMod.val_eq_zero _).mp hv))
        have hrlt : r < q := ZMod.val_lt _
        have hcastΔr : ((Δ : ℤ) : ZMod q) = ((r : ℤ) : ZMod q) := by
          rw [hcastqΔ, Int.cast_natCast]
          exact (ZMod.natCast_zmod_val _).symm
        have hdvdq : (q : ℤ) ∣ ((r : ℤ) - Δ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub Δ (r : ℤ) q).mp hcastΔr
        have hcases : Δ = (r : ℤ) ∨ Δ = (r : ℤ) - (q : ℤ) :=
          Sub26FreimanEmb.eq_or_eq_sub_of_dvd_sub_of_abs_lt hqpos hdvdq hΔabs hrlt
        have hrBad : N ∣ r ∨ N ∣ (q - r) := by
          rcases hcases with hΔr | hΔr
          · left
            have hNdvd' : (N : ℤ) ∣ ((r : ℤ)) := hΔr ▸ hNdvd
            exact_mod_cast hNdvd'
          · right
            have h1 : (N : ℤ) ∣ ((q : ℤ) - (r : ℤ)) := by
              rw [hΔr] at hNdvd
              have h2 := dvd_neg.mpr hNdvd
              simpa using h2
            have hqr : (((q - r : ℕ)) : ℤ) = (q : ℤ) - (r : ℤ) := by
              rw [Nat.cast_sub hrlt.le]
            rw [← hqr] at h1
            exact_mod_cast h1
        exact hlamgood d0 hd0D hd0z hrBad
    · intro hℤsum
      have hΔz : Δ = 0 := by
        apply Sub26FreimanEmb.eq_zero_of_natCast_dvd_of_abs_lt _ hΔabs
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd Δ q, hcastqΔ]
        have hd0z2 : d0 = 0 := sub_eq_zero.mpr hℤsum
        rw [hd0z2]
        simp
      have h0 : ((Δ : ℤ) : ZMod N) = 0 := by
        rw [hΔz]
        simp
      rw [hcastNΔ] at h0
      exact sub_eq_zero.mp h0
  have hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f :=
    Sub26FreimanEmb.isAddFreimanIso_of_pairwise_zmod hiff
  have hhalf : ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) := by
    have hcast : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by exact_mod_cast hX''card
    linarith
  have hNbound : (N : ℝ)
      ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
    have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
        = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  refine ⟨t, Z, Xp, N, inferInstance, X'', f, t, Z, i, Sfail, Y0, d,
    hZpref, hZcard, hi0, hSfailsub, hSfree, hdata, hthrX, hY0sub, hY0diag,
    hXpsub, hXpdouble, hXpdiag, hXpne, hthrXp, hnoX, hNodd, hNgt, hNle,
    hX''sub, hhalf, hf, hNbound, q, lam, lo, hi, hlohi, hlen, hSbound⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem final_conditional_produced184_exp {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hP1prod : ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      ProducedTuple184 (x := x) Xp X'' f →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)))
    (hRepprod : ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      ProducedTuple184 (x := x) Xp X'' f →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk2 : 2 ≤ kf := Nat.le_floor hx61.2.1
  have hk1 : 1 ≤ kf := by omega
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) := hx61.1
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one hMdbl1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  have hxpos : (0 : ℝ) < x := by linarith
  have hy : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hxbig : 2 ≤ oneThirteenthScale x := hx61.2.1
  have hfloor : c * ((kf : ℝ) * (x / Real.log x)) ≤ Mr := by
    by_contra hlt
    simp only [not_le] at hlt
    obtain ⟨_t0, _Z0, Xp, N, hNZinst, X'', f, hProd⟩ :=
      produced_package184 hx hx61 hc0 hc hMboundReal hlt
    haveI := hNZinst
    have hP1S := @hP1prod N hNZinst Xp X'' f hProd
    have hRepS := @hRepprod N hNZinst Xp X'' f hProd
    obtain ⟨_t2, Z, i, Sfail, Y0, _d, _hZpref, _hZcard, _hi0, _hSfailsub,
      _hSfree, _hdata, _hthrStage, _hY0sub, hY0diag, hXpsub, hXpdouble,
      _hXpdiag, hXpne, hthrXp, hno, hNodd, _hNgt, _hNle, hX''sub, hX''half,
      hf, hNbound, _hinterval⟩ := hProd
    have havoid : ∀ y ∈ Y0 ∩ Sub42PrefixBridge.stageCandidate Z i Sfail,
        y + y ∉ Z i :=
      fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
    have hNposNat : 0 < N := by
      obtain ⟨m, hm⟩ := hNodd
      omega
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
    obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
      hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
      _hAlePkg, _hAeqsumPkg⟩ :=
      Sub51EmbeddingPackage.embedding_package_of_Nle_real
        hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
        hX''sub hX''half hf
    have hDdLeMdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
      have h1 := Sub69MdblBound.one_le_Dd hk1
      have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
      rw [heq]
      linarith
    have hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
        ≤ ((X''.image f).card : ℝ) :=
      sub81_density_M_of_density_D (Sub69MdblBound.one_le_Dd hk1)
        hDdLeMdbl hdensityDd
    have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
    have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
        Real.one_le_exp (by positivity)
      linarith
    have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
          / (2 * (8 * Real.exp (363 * (kf : ℝ))))
        ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
      le_trans ((div_le_div_iff_of_pos_right
          (mul_pos (by norm_num) hKpos166)).mpr hdensity)
        (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166 hP1S)
    have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
      sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
        hX''half hf hthrXp
    have hthresh_raw := Sub166AssemblyScale.sigma44_collision166 (k := kf) (Nnat := N)
      (M := Sub69MdblBound.Mdbl kf) (K := 8 * Real.exp (363 * (kf : ℝ)))
      (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
      (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
      hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
      (Sub166AssemblyScale.log_two_mul_eight_exp_le (t := (kf : ℝ)))
    have hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
        < (∏ r ∈ Finset.range kf,
            Sub44Propagation.sigma44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) N r)
          * (N : ℝ) ^ kf := by
      simpa [pow_two] using hthresh_raw
    have hKpos : (0 : ℝ) < (8 * Real.exp (363 * (kf : ℝ))) * 1 ^ 0 := by
      simp only [pow_zero, mul_one]
      positivity
    obtain ⟨τ, σ, _hτeq, _hσeq, hσnn, hpos, htauavg, hsigmaavg, hthresh2,
      _hτ1, _hclosed⟩ :=
      Sub59MidAvgExt.exists_tau_sigma_of_midAvgExtRep44
        (S := X''.image f) (k := kf)
        hNodd hSpos hKpos (Sub57FinalAssembly.tau1Canon_pos hSpos)
        (Sub57FinalAssembly.midRepSum44_eq_sum_midpointExt1 hNodd _).le
        rfl hRepS (by simpa only [pow_zero, mul_one] using hthresh)
    classical
    have hStep : ∀ r, r < kf → ∀ y ∈ goodPrefixes (X''.image f) τ r,
        σ r * (N : ℝ) ≤
          (((Finset.univ.filter
            (fun (a : ZMod N) =>
              Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
              ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f) τ (r + 1))).card
            : ℝ)) :=
      fun r hr y hy =>
        Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall
          (fun y' hy' => hpos r hr y' hy')
          (fun y' hy' => htauavg r hr y' hy')
          (fun y' hy' => hsigmaavg r hr y' hy') y hy
    obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
      exists_injective_midpoint_config_of_good_prefixes
        (S := X''.image f) (τ := τ) (σ := σ) (k := kf)
        hσnn hStep hthresh2
    refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
      ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
      (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
    obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
    exact ⟨c0, hc0mem, hcEq⟩
  exact sub3_scaled_lower_bound_of_at_floor (c := c) (x := x) (M := Mr)
    (C := 1 / 1024) hc0 hxpos hy hxbig (by norm_num) le_rfl hfloor

end Erdos787Analytic.Sub184StageProd

#print axioms Erdos787Analytic.Sub184StageProd.not_stageProdExp184
#print axioms Erdos787Analytic.Sub184StageProd.not_stageProdMdbl184
#print axioms Erdos787Analytic.Sub184StageProd.not_hP1_171_184
#print axioms Erdos787Analytic.Sub184StageProd.not_hRep171_184
#print axioms Erdos787Analytic.Sub184StageProd.not_extStageOrSmall_forall184
#print axioms Erdos787Analytic.Sub184StageProd.produced_package184
#print axioms Erdos787Analytic.Sub184StageProd.final_conditional_produced184_exp
