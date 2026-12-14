import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub171Hp1Int
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.MidpointCount

/-!
# Sub181: `ht` from Sub80, and the `hRep171` tuple-quantification clash

Scratch only: `C:\Temp\opencode\sub181_ht_hrep.lean`.  No `sorry`/`native_decide`.

## (1) `ht`: both needed forms are proved from Sub80 + A1-scale inputs

For `kf := Nat.floor (oneThirteenthScale x)` and the Sub80 stage count `t`
(`Sub80HHostDischarge.sub80_hhost_discharge_interval`), this file proves,
unconditionally from Sub80's hypotheses (`hx`, `hx61`, `hc0`, `hc`,
`hMboundReal`):

* `kf ≤ t` — the exact `ht` consumed by
  `Sub165BlocksBridge.config_with_blocks165` / `blocks_bridge165_fin`
  (`MidpointCount.lean`, `namespace Sub165BlocksBridge`).  Proof: the
  stage-count upper bound `n < 2*D*Q^(t+1)` (`htgt`, a Sub80 component),
  `log (2*D) ≤ x/2+2` and `log Q ≤ 100*log x` (`Sub63QDChoice.qd63_all`,
  the same A1 inputs Sub80 uses), `x-1 ≤ log n`
  (`Sub80HHostDischarge.log_floor_exp_bounds`), giving
  `x/2-3 < (t+1)*(100*log x)`; and `200*(kf+1)*(log x)+6 ≤ x` from
  `kf^13*(log x)^9 ≤ x` (`thirteen_power_mul_le`, the scale/A1 input).
  Hence `kf+1 < t+1`.
* `(t:ℝ) ≤ (kf:ℝ)^300` — from `2*D*Q^t ≤ n ≤ exp x` (`htle`, a Sub80
  component), `log Q ≥ 1`, so `t ≤ x`, together with `x ≤ kf^300`
  (`x_le_kf_pow300_181`):  `scale < kf+1` gives
  `exp(log x) = x ≤ 8192*(kf+1)^13*(log x)^9`, taking logs gives
  `log x ≤ 70*(kf+1)` (`log_le_seventy_181`, via `9*log L ≤ 9L/32+36`),
  and `kf ≥ 2` absorbs all constants into `kf^300`.
* `5*(t:ℝ) ≤ (Sub69MdblBound.Mdbl kf)^2` — from the previous item by
  Sub171's `five_mul_le_Mdbl_sq171` (which uses `pow181_lt_Mdbl`).
  This is the `htMdbl` hypothesis of `Sub171Hp1Int.hp1_171`.

`sub80_with_ht181` packages these with the Sub80 components
(`PrefixFamily`, A2, card formula `(Z i).card = 2*D63 kf*(Q63 kf x)^i`,
`htle`, `htgt`) and the `Sub165BlocksBridge` ZMod blocks, i.e. it is
`blocks_bridge165_of_sub80` strengthened by `kf ≤ t`, `(t:ℝ) ≤ kf^300`
and `5t ≤ (Mdbl kf)^2`.  No Sub80 component is missing for `ht`.

## (2) `hRep171`: proved for stage-or-small extension sets; the precise clash

`hRep171` (in `Sub171Hp1Int.final_conditional171`) and its
`8·exp(363·kf)` analogue `hRep166` (in
`Sub166AssemblyScale.final_interval_bound166` /
`Sub169Hp1Midpoint.final_conditional169`) quantify over **arbitrary**
tuples `(Xp, Dr, N, X'', f)` and demand, for every good prefix `y`
(match `MidAvgExtRep44`, successor levels only), the midpoint bound
`|Ext(y)|^2/K ≤ midRepSum44 (Ext(y))` with `K = (Mdbl kf)^2` resp.
`K = 8·exp(363·kf)`.

What the interval route actually proves (`hp1_171`/`hp1_171_exp`):
the bound for an ℤ-set that is a **stage union**
`X'' = ⋃_{2≤i≤t} stageCandidate Z i (Sseq i)` (and its Freiman image).
Extension sets `Ext(y) ⊆ X''.image f` have preimages
`X''.filter (· ∈ Ext(y))` which are arbitrary subsets of `X''`, not
stage unions; Sub171's `density_obstruction171` shows arbitrary
subset tuples fail the interval-density hypothesis outright.

Proved here (`midAvgExtRep44_core181`, `hRep166_stage181`,
`hRep171_stage181`): `MidAvgExtRep44` at both denominators under the
explicit per-extension hypothesis `ExtStageOrSmall181`: for every
good `y`, either `|Ext(y)| ≤ K` (diagonal case, `hp1_diag_166`) or the
preimage of `Ext(y)` is a stage union (`StageUnion181`, whence
`hp1_171` resp. `hp1_171_exp`, using that Freiman iso restricts to
subsets, `freiman_restrict181`, and `(X''.filter ·∈Ext).image f = Ext`).

Stage-restricted assemblies proved here (`final_conditional_stage181_exp`,
`final_conditional_stage181_Mdbl`): Sub166's / Sub171's final theorems
with `hP1`/`hRep` derived from `hp1_171(_exp)` + the stage-or-small
`hRep`, **conditional on one remaining hypothesis**
`StageProdExp181` resp. `StageProdMdbl181`: every tuple satisfying
the Sub87 tuple hypotheses has `X''` a stage union and all its
extension preimages stage-or-small.  This is exactly the missing
reconciliation, and it is *not* supplied by the in-tree production
lemmas: `exists_odd_N_and_embedding` (`TuranConflict.lean:9802`) and
`ssv87_of_thresholdData` (`TuranConflict.lean:26977`) only export
`X'' ⊆ Xp`, `|Xp|/2 ≤ |X''|`, doubling on `Xp`, Freiman iso —
no stage equality, no density retention.  (Also `stageUnion_card_ge181`:
a stage union in Sub171's sense has card `≥ 1620`, so small/sparse
`X''` can never satisfy `StageProd`.)

The alternative reconciliation in-tree is the Sub169 route
(`hp1_exp_tuple_of_169_181`, `final_conditional181_via169`): `hP1` at
`8·exp(363·kf)` for **arbitrary** tuples from `hp1_169`, conditional
on the flagged `Mid167Hyp`, the ∀-tuple bound `hBnd169`
(`∀ x ∈ X'', |x| ≤ N`) and the ∀-tuple density `hdensity169`
(`(1/(17*(Dd kf)^4))*N ≤ |X''.image f|`); `hRep166` then remains
∀-tuple assumed.  Neither route discharges `hRep` for arbitrary
extension sets from `hp1_171/hp1_171_exp` + diagonal alone: the
diagonal covers only `|Ext(y)| ≤ K`, and extension preimages are
arbitrary subsets of the stage union.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub181HtHrep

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

/-- Freiman order-2 iso restricts to subsets (image = subset's image). -/
theorem freiman_restrict181 {N : ℕ} [NeZero N] {X'' Xext : Finset ℤ}
    {f : ℤ → ZMod N} (hsub : Xext ⊆ X'')
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f) :
    IsAddFreimanIso 2 (↑Xext : Set ℤ) (↑(Xext.image f) : Set (ZMod N)) f := by
  have hsubSet : (↑Xext : Set ℤ) ⊆ (↑X'' : Set ℤ) :=
    Finset.coe_subset.mpr hsub
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem f (Finset.mem_coe.mp hx))
  · exact hf.bijOn.injOn.mono hsubSet
  · intro b hb
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact ⟨x, Finset.mem_coe.mpr hx, hfx⟩
  · intro s t hs ht hscard tcard
    exact hf.map_sum_eq_map_sum (fun x hx => hsubSet (hs hx))
      (fun x hx => hsubSet (ht hx)) hscard tcard

/-- The preimage filter of `E ⊆ X''.image f` maps back onto `E`. -/
theorem image_filter_of_subset181 {N : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} {E : Finset (ZMod N)} (hE : E ⊆ X''.image f) :
    (X''.filter (fun x => f x ∈ E)).image f = E := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨_hxX, hxE⟩, rfl⟩
    exact hxE
  · intro ha
    obtain ⟨x, hxX, hfx⟩ := Finset.mem_image.mp (hE ha)
    exact ⟨x, ⟨hxX, by rw [hfx]; exact ha⟩, hfx⟩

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

/-- Core `MidAvgExtRep44` lemma at denominator `K` (in `(K,1,0)` form),
from a stage-union midpoint bound at `K` plus `ExtStageOrSmall181`. -/
theorem midAvgExtRep44_core181 {N kf : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} {τ1 K : ℝ} (hK : 0 < K)
    (hstageBound : ∀ (Xext : Finset ℤ), StageUnion181 kf Xext →
      IsAddFreimanIso 2 (↑Xext : Set ℤ) (↑(Xext.image f) : Set (ZMod N)) f →
      (((Xext.image f).card : ℝ)) ^ 2 / K
        ≤ Sub44Propagation.midRepSum44 (Xext.image f))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hExt : ExtStageOrSmall181 kf X'' f τ1 K) :
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f) τ1 K 1 0 := by
  intro s y hy
  simp only [pow_zero, mul_one] at hy ⊢
  rcases hExt s y hy with hsmall | hstage
  · exact Sub166AssemblyScale.hp1_diag_166 hK hsmall
  · have hEsub := Sub38ExtensionEnergy.extSet38_subset (X''.image f) (s + 1) y
    have himg := image_filter_of_subset181 (X'' := X'') (f := f)
      (E := Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y) hEsub
    have hsubx : (X''.filter
        (fun x => f x ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) (s + 1) y))
        ⊆ X'' := Finset.filter_subset _ _
    have hfext := freiman_restrict181 hsubx hf
    have hb := hstageBound _ hstage hfext
    rwa [himg] at hb

/-- `hRep` at `8·exp(363·kf)` denominator, for stage-or-small extensions. -/
theorem hRep166_stage181 {N kf : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ))
    (hExt : ExtStageOrSmall181 kf X'' f
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ)))) :
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0 :=
  midAvgExtRep44_core181 (by positivity)
    (fun Xext hstage hfext => hp1_exp_of_stageUnion181 hstage hfext hk2 hkbig)
    hf hExt

/-- `hRep171` at `(Mdbl kf)^2` denominator (verbatim conclusion shape of
`Sub171Hp1Int.final_conditional171`'s `hRep171`), for stage-or-small
extensions. -/
theorem hRep171_stage181 {N kf : ℕ} [NeZero N] {X'' : Finset ℤ}
    {f : ℤ → ZMod N} (hk1 : 1 ≤ kf)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hExt : ExtStageOrSmall181 kf X'' f
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      ((Sub69MdblBound.Mdbl kf) ^ 2)) :
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f)) 1
      (Sub69MdblBound.Mdbl kf) 2 := by
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Mdbl hk1)
  have hcore := midAvgExtRep44_core181 (K := (Sub69MdblBound.Mdbl kf) ^ 2)
    (pow_pos hMdblpos 2)
    (fun Xext hstage hfext => hp1_Mdbl_of_stageUnion181 hstage hfext)
    hf hExt
  unfold Sub59MidAvgExt.MidAvgExtRep44 at hcore ⊢
  simpa using hcore

/-! ## Part 2b: stage-restricted assemblies; the exact missing hypothesis -/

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

/-- **Stage-restricted final bound (exp denominator).**
Sub166's `final_interval_bound166`, with `hP1exp166`/`hRep166`
discharged by `hp1_171_exp` / `hRep166_stage181`, conditional on
`StageProdExp181` (verbatim above). -/
theorem final_conditional_stage181_exp {x c Mr : ℝ}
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
    (hProd : StageProdExp181 (x := x)) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  have hk2 : 2 ≤ Nat.floor (oneThirteenthScale x) :=
    Nat.le_floor hx61.2.1
  have hkbig : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) := hx61.1
  apply Sub166AssemblyScale.final_interval_bound166 hx hx61 hc0 hc
    hMboundReal
  · intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    obtain ⟨hstage, _hext⟩ :=
      hProd Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    exact hp1_exp_of_stageUnion181 hstage hf hk2 hkbig
  · intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    obtain ⟨_hstage, hext⟩ :=
      hProd Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    exact hRep166_stage181 hf hk2 hkbig hext

/-- **Stage-restricted final bound (Mdbl² denominator).**
Sub171's `final_conditional171`, with `hP1_171`/`hRep171` discharged
by `hp1_171` / `hRep171_stage181`, conditional on `StageProdMdbl181`. -/
theorem final_conditional_stage181_Mdbl {x c Mr : ℝ}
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
    (hProd : StageProdMdbl181 (x := x)) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr := by
  have hk2 : 2 ≤ Nat.floor (oneThirteenthScale x) :=
    Nat.le_floor hx61.2.1
  apply Sub171Hp1Int.final_conditional171 hx hx61 hc0 hc hMboundReal
  · intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    obtain ⟨hstage, _hext⟩ :=
      hProd Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    exact hp1_Mdbl_of_stageUnion181 hstage hf
  · intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    obtain ⟨_hstage, hext⟩ :=
      hProd Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
    exact hRep171_stage181 (by omega) hf hext

/-! ## Part 2c: the Sub169 (∀-tuple) route, for comparison -/

/-- **Sub169 route to `hP1`.** For arbitrary Sub87 tuples, the
`8·exp(363·kf)` bound from `Sub169Hp1Midpoint.hp1_169`, conditional
on the flagged `Mid167Hyp`, `hBnd` (`∀ x ∈ X'', |x| ≤ N`) and
`hdensityDd` (`(1/(17*(Dd kf)^4))*N ≤ |X''.image f|`) at that tuple.
This discharges `hP1exp166` ∀-tuple; `hRep166` remains ∀-tuple. -/
theorem hp1_exp_tuple_of_169_181 {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ}
    {Dr : ℝ} {f : ℤ → ZMod N}
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensityDd : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ)) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) :=
  Sub169Hp1Midpoint.hp1_169 hMid167 hk88 hk2 hXpne hdouble hXsub hhalf hf
    hNbound hNodd hBnd hdensityDd

/-- **Sub169-route final conditional** (alias of
`Sub169Hp1Midpoint.final_conditional169`): `hP1exp166` is proved
∀-tuple from `hMid167` + `hBnd169` + `hdensity169`; `hRep166`
(∀-tuple `MidAvgExtRep44` at `8·exp(363·kf)`) is still assumed. -/
theorem final_conditional181_via169 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hMid167 : Sub169Hp1Midpoint.Mid167Hyp)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hk2_169 : 2 ≤ Nat.floor (oneThirteenthScale x))
    (hBnd169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensity169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (1 / (17 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4))
        * (N : ℝ) ≤ ((X''.image f).card : ℝ))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
  Sub169Hp1Midpoint.final_conditional169 hx hx61 hc0 hc800 hMboundReal
    hMid167 hk88_169 hk2_169 hBnd169 hdensity169 hRep166

end Erdos787Analytic.Sub181HtHrep

#print axioms Erdos787Analytic.Sub181HtHrep.sub80_with_ht181
#print axioms Erdos787Analytic.Sub181HtHrep.hRep166_stage181
#print axioms Erdos787Analytic.Sub181HtHrep.hRep171_stage181
#print axioms Erdos787Analytic.Sub181HtHrep.final_conditional_stage181_exp
#print axioms Erdos787Analytic.Sub181HtHrep.final_conditional_stage181_Mdbl
#print axioms Erdos787Analytic.Sub181HtHrep.final_conditional181_via169
