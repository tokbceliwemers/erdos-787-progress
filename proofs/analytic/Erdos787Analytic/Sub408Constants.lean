import Erdos787Analytic.Sub302KmAssembly
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub338PrimeStrong
import Erdos787Analytic.Sub347Red810
import Erdos787Analytic.Sub405Local403
import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub399Capstone13

/-!
# Sub407: explicit-constant arithmetic for Handoff403 §§2-3

Scratch only: `C:\Temp\opencode\sub407_constants.lean` (+ report
`C:\Temp\opencode\sub407_constants.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.

Verbatim in-tree forms used (see report for file:line):
* `Sub302KmAssembly.KMInput230le265 C`: `∀ M T, T ⊆ Icc 0 M → 0 < T.card →
  T.card ≤ M → (T.card:ℝ)^2 * Real.exp (-(C * (Real.log (2*(M:ℝ)/(T.card:ℝ)))^12))
  ≤ midRepInt T` — natural `Real.log` (ln), antecedent `T.card ≤ M`.
* `Sub302KmAssembly.Cstep265 = Real.log 2 / Real.log (1 + 1/1024)`.
* `Sub335Exponent.Acoef272 K = 1 + Cstep265*(K:ℝ)`,
  `Rmax272 K D = Acoef272 K * D^9`,
  `Lb272 K = (Acoef272 K + 9)/Real.log 2`,
  `logb2_Rmax272_le : Real.logb 2 (Rmax272 K D) ≤ Lb272 K * D` (for `1 ≤ D`).
* `Sub338PrimeStrong.log_T271Strong273_le273 : Real.log (T271Strong273 r)
  ≤ 40 * Real.log ((r:ℝ)+2)` (natural log, all `r`).
* `Sub347Red810.Cp272_512_eq : Cp272_512 R r' = 28 + 2*Real.logb 2 ((R:ℝ)/(r':ℝ))`,
  `Cs272_512_eq : Cs272_512 R r' = (33 + Real.logb 2 24) + 2*Real.logb 2 ((R:ℝ)/(r':ℝ))`,
  `logb2_24_le5 : Real.logb 2 24 ≤ 5`.
* `Sub405Local403.Local.localCoeff_eq : localCoeff = 5*Lb272 K63_278 + 324`.
* `Sub406Step403.loss d0 r = localCoeff*(K63_278:ℝ)*(d0+2)^10
  + localCoeff*(d0+2)^2*((r:ℝ)+1)`.

Handoff403 §2 candidate: `B = 2a(50+41b) + a(38+2b)b + Lc(K+a+1) + 140` with
`a = Acoef272 K63_278`, `b = Lb272 K63_278`, `Lc = localCoeff`, `K = K63_278`.
Handoff403 §3: `J = (2c+1)B+1`, `c = Cstep265`, `C = (ln 2) J (3/ln 2)^12`
in the natural-log exponent of `KMInput230le265`.
-/

open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong
open Erdos787Analytic.Sub347Red810
open Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub406Step403
open Erdos787Analytic.Sub399Capstone13

namespace Erdos787Analytic.Sub408Constants

/-! ## §0. Explicit constants (Handoff403 §§2-3) -/

/-- `a` of Handoff403 §2. -/
noncomputable def a407 : ℝ := Acoef272 K63_278

/-- `b` of Handoff403 §2. -/
noncomputable def b407 : ℝ := Lb272 K63_278

/-- `Lc` of Handoff403 §2: Sub405 `localCoeff` (verbatim). -/
noncomputable def Lc407 : ℝ := localCoeff

/-- `B` of Handoff403 §2: `2a(50+41b) + a(38+2b)b + Lc(K+a+1) + 140`
(the `140` is slack for the `62` and `78` of `rank_one_step`). -/
noncomputable def B407 : ℝ :=
  2 * a407 * (50 + 41 * b407) + a407 * (38 + 2 * b407) * b407
    + Lc407 * ((K63_278 : ℝ) + a407 + 1) + 140

/-- `J` of Handoff403 §3: `(2c+1)B + 1` with `c = Cstep265`. -/
noncomputable def J407 : ℝ := (2 * Cstep265 + 1) * B407 + 1

/-- `C` of Handoff403 §3, in the natural-log form of `KMInput230le265`:
`(ln 2) * J * (3/ln 2)^12`. -/
noncomputable def C407 : ℝ := Real.log 2 * J407 * (3 / Real.log 2) ^ 12

theorem Lc407_eq : Lc407 = 5 * b407 + 324 := localCoeff_eq

theorem Lc407_nonneg : (0 : ℝ) ≤ Lc407 := by
  rw [Lc407_eq]
  have hb := Lb272_nonneg K63_278
  unfold b407
  linarith

theorem B407_pos407 : (0 : ℝ) < B407 := by
  have ha1 : (1 : ℝ) ≤ a407 := Acoef272_ge_one K63_278
  have hb : (0 : ℝ) ≤ b407 := Lb272_nonneg K63_278
  have hLc : (0 : ℝ) ≤ Lc407 := Lc407_nonneg
  have hK : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have t1 : (0 : ℝ) ≤ 2 * a407 * (50 + 41 * b407) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (by linarith [hb])
  have t2 : (0 : ℝ) ≤ a407 * (38 + 2 * b407) * b407 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith [hb])) hb
  have t3 : (0 : ℝ) ≤ Lc407 * ((K63_278 : ℝ) + a407 + 1) :=
    mul_nonneg hLc (by linarith [hK])
  unfold B407
  linarith

theorem J407_pos407 : (0 : ℝ) < J407 := by
  have hc : (0 : ℝ) ≤ Cstep265 := Cstep265_nonneg
  have hB : (0 : ℝ) ≤ B407 := B407_pos407.le
  unfold J407
  have h := mul_nonneg (show (0 : ℝ) ≤ 2 * Cstep265 + 1 by linarith) hB
  linarith

theorem C407_pos407 : (0 : ℝ) < C407 := by
  have hln : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : (0 : ℝ) < J407 := J407_pos407
  unfold C407
  exact mul_pos (mul_pos hln hJ)
    (pow_pos (div_pos (by norm_num) hln) 12)

/-! ## §1. Handoff403 §2 components: log₂ bounds and the `P` bound -/

/-- `log₂ n ≤ Lb272 K * D` for a positive natural `n ≤ Rmax272 K D`
(from Sub335 `logb2_Rmax272_le` by `logb` monotonicity; nat→real cast). -/
theorem logb2_nat_le_Rmax407 {K : ℕ} {D : ℝ} {n : ℕ} (hD1 : (1 : ℝ) ≤ D)
    (hn : 0 < n) (hnle : (n : ℝ) ≤ Rmax272 K D) :
    Real.logb 2 (n : ℝ) ≤ Lb272 K * D := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 (Rmax272 K D) :=
        Real.logb_le_logb_of_le (by norm_num) hnpos hnle
    _ ≤ Lb272 K * D := logb2_Rmax272_le K hD1

/-- `log₂(R+2) ≤ 1 + log₂ R` for `R ≥ 2` (nat `R`, real cast):
`R+2 ≤ 2R`, and `log₂(2R) = 1 + log₂ R`. -/
theorem logb2_add_two_le407 {R : ℕ} (hR : 2 ≤ R) :
    Real.logb 2 ((R : ℝ) + 2) ≤ 1 + Real.logb 2 (R : ℝ) := by
  have hR2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hnpos : (0 : ℝ) < (R : ℝ) := by linarith
  have hle : (R : ℝ) + 2 ≤ 2 * (R : ℝ) := by linarith
  calc Real.logb 2 ((R : ℝ) + 2) ≤ Real.logb 2 (2 * (R : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hle
    _ = 1 + Real.logb 2 (R : ℝ) := by
        rw [Real.logb_mul (by norm_num) hnpos.ne',
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- `log₂ (T271Strong273 R) ≤ 40*(1 + Lb272 K * D)` for `2 ≤ R ≤ Rmax272 K D`:
Sub338 gives natural `log T ≤ 40 log(R+2)`; dividing by `ln 2` and using
`log₂(R+2) ≤ 1 + log₂ R ≤ 1 + Lb272 K * D`. -/
theorem logb2_Tstrong_le407 {K : ℕ} {D : ℝ} {R : ℕ} (hD : 2 ≤ D) (hR : 2 ≤ R)
    (hRle : (R : ℝ) ≤ Rmax272 K D) :
    Real.logb 2 (T271Strong273 R) ≤ 40 * (1 + Lb272 K * D) := by
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hlogR : Real.logb 2 (R : ℝ) ≤ Lb272 K * D :=
    logb2_nat_le_Rmax407 hD1 (by omega) hRle
  have hR2 : Real.logb 2 ((R : ℝ) + 2) ≤ 1 + Lb272 K * D :=
    le_trans (logb2_add_two_le407 hR) (by linarith)
  have hln2 : (0 : ℝ) ≤ Real.log 2 :=
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  calc Real.logb 2 (T271Strong273 R)
      = Real.log (T271Strong273 R) / Real.log 2 := rfl
    _ ≤ (40 * Real.log ((R : ℝ) + 2)) / Real.log 2 :=
        div_le_div_of_nonneg_right (log_T271Strong273_le273 R) hln2
    _ = 40 * Real.logb 2 ((R : ℝ) + 2) := by unfold Real.logb; ring
    _ ≤ 40 * (1 + Lb272 K * D) :=
        mul_le_mul_of_nonneg_left hR2 (by norm_num)

/-- `1 ≤ T271Strong273 R` (needed for `log₂(1024·R·T) ≥ 0`):
a single sum term `X0S273 0 + 1 ≥ 1` is `≤` the sum. -/
theorem Tstrong_ge_one407 (R : ℕ) : (1 : ℝ) ≤ T271Strong273 R := by
  have hterm : (X0S273 0 + 1 : ℝ) ≤ T271Strong273 R := by
    unfold T271Strong273
    exact Finset.single_le_sum (f := fun k => X0S273 k + 1)
      (fun k _ => by have h := X0S273_pos273 k; linarith)
      (Finset.mem_range.mpr (Nat.succ_pos R))
  have hX := X0S273_ge_16384273 0
  linarith

/-- `log₂(1024·R·T271Strong273 R) ≤ 50 + 41·Lb272 K·D`:
`10 + log₂R + log₂T ≤ 10 + bD + 40(1+bD) = 50 + 41bD`. -/
theorem logb2_1024RT_le407 {K : ℕ} {D : ℝ} {R : ℕ} (hD : 2 ≤ D) (hR : 2 ≤ R)
    (hRle : (R : ℝ) ≤ Rmax272 K D) :
    Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) ≤ 50 + 41 * Lb272 K * D := by
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hTpos : (0 : ℝ) < T271Strong273 R := T271Strong273_pos273 R
  have hlogR : Real.logb 2 (R : ℝ) ≤ Lb272 K * D :=
    logb2_nat_le_Rmax407 hD1 (by omega) hRle
  have hlogT : Real.logb 2 (T271Strong273 R) ≤ 40 * (1 + Lb272 K * D) :=
    logb2_Tstrong_le407 hD hR hRle
  have heq : Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R)
      = 10 + Real.logb 2 (R : ℝ) + Real.logb 2 (T271Strong273 R) := by
    calc Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R)
        = Real.logb 2 (1024 * (R : ℝ)) + Real.logb 2 (T271Strong273 R) :=
          Real.logb_mul (mul_ne_zero (by norm_num) hRpos.ne') hTpos.ne'
      _ = (Real.logb 2 1024 + Real.logb 2 (R : ℝ))
          + Real.logb 2 (T271Strong273 R) := by
          rw [Real.logb_mul (by norm_num) hRpos.ne']
      _ = 10 + Real.logb 2 (R : ℝ) + Real.logb 2 (T271Strong273 R) := by
          rw [logb2_1024_eq272]
  rw [heq]
  linarith [hlogR, hlogT]

/-- The `P` bound of Handoff403 §2:
`R * log₂(1024·R·T271Strong273 R) ≤ Acoef272 K * (50 + 41·Lb272 K) * D^10`.
Uses the in-tree form `Rmax272 K D = Acoef272 K * D^9` (Sub335 `Rmax272` def),
`log₂(1024RT) ≤ 50 + 41bD`, and `50·a·D^9 ≤ 50·a·D^10` (`D ≥ 1`). -/
theorem P_bound407 {K : ℕ} {D : ℝ} {R : ℕ} (hD : 2 ≤ D) (hR : 2 ≤ R)
    (hRle : (R : ℝ) ≤ Rmax272 K D) :
    (R : ℝ) * Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R)
      ≤ Acoef272 K * (50 + 41 * Lb272 K) * D ^ 10 := by
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have ha : (0 : ℝ) ≤ Acoef272 K := Acoef272_nonneg K
  have hb : (0 : ℝ) ≤ Lb272 K := Lb272_nonneg K
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hRleA : (R : ℝ) ≤ Acoef272 K * D ^ 9 := hRle
  have hLle := logb2_1024RT_le407 hD hR hRle
  have hRTge : (2 : ℝ) ≤ (R : ℝ) * T271Strong273 R :=
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ (R : ℝ) * T271Strong273 R :=
          mul_le_mul (by exact_mod_cast hR) (Tstrong_ge_one407 R)
            (by norm_num) (by linarith)
  have hL0 : (0 : ℝ) ≤ Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) := by
    apply Real.logb_nonneg (by norm_num)
    have harg : (1024 * (R : ℝ) * T271Strong273 R)
        = 1024 * ((R : ℝ) * T271Strong273 R) := by ring
    rw [harg]
    linarith [hRTge]
  have step1 : (R : ℝ) * Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R)
      ≤ (Acoef272 K * D ^ 9) * (50 + 41 * Lb272 K * D) :=
    mul_le_mul hRleA hLle hL0 (mul_nonneg ha (pow_nonneg hDpos.le 9))
  have hD9le10 : D ^ 9 ≤ D ^ 10 := pow_le_pow_right₀ hD1 (by norm_num)
  have step2 : (Acoef272 K * D ^ 9) * (50 + 41 * Lb272 K * D)
      ≤ Acoef272 K * (50 + 41 * Lb272 K) * D ^ 10 := by
    calc (Acoef272 K * D ^ 9) * (50 + 41 * Lb272 K * D)
        = (Acoef272 K * 50) * D ^ 9 + (Acoef272 K * (41 * Lb272 K)) * D ^ 10 := by ring
      _ ≤ (Acoef272 K * 50) * D ^ 10 + (Acoef272 K * (41 * Lb272 K)) * D ^ 10 :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left hD9le10 (mul_nonneg ha (by norm_num)))
            ((Acoef272 K * (41 * Lb272 K)) * D ^ 10)
      _ = Acoef272 K * (50 + 41 * Lb272 K) * D ^ 10 := by ring
  exact le_trans step1 step2

/-! ## §2. Handoff403 §2: `Cp272_512`/`Cs272_512` bounds and the `q`-term -/

/-- Helper: `log₂(R/q) ≤ Lb272 K * D` for `2 ≤ q ≤ R ≤ Rmax272 K D`
(`R/q ≤ R` since `q ≥ 1`). -/
theorem logb2_R_div_q_le407 {K : ℕ} {D : ℝ} {R q : ℕ} (hD : 2 ≤ D)
    (hq2 : 2 ≤ q) (hqR : q ≤ R) (hRle : (R : ℝ) ≤ Rmax272 K D) :
    Real.logb 2 ((R : ℝ) / (q : ℝ)) ≤ Lb272 K * D := by
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hdivle : (R : ℝ) / (q : ℝ) ≤ (R : ℝ) := by
    rw [div_le_iff₀ hqpos]
    calc (R : ℝ) = (R : ℝ) * 1 := by ring
      _ ≤ (R : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hq1 hRpos.le
  calc Real.logb 2 ((R : ℝ) / (q : ℝ)) ≤ Real.logb 2 (R : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (div_pos hRpos hqpos) hdivle
    _ ≤ Lb272 K * D := logb2_nat_le_Rmax407 hD1 (by omega) hRle

/-- `Cp272_512 R q ≤ 38 + 2·Lb272 K·D` (verbatim `Cp272_512_eq`:
`28 + 2·log₂(R/q) ≤ 28 + 2bD ≤ 38 + 2bD`). -/
theorem Cp_bound407 {K : ℕ} {D : ℝ} {R q : ℕ} (hD : 2 ≤ D)
    (hq2 : 2 ≤ q) (hqR : q ≤ R) (hRle : (R : ℝ) ≤ Rmax272 K D) :
    Cp272_512 R q ≤ 38 + 2 * Lb272 K * D := by
  have h := logb2_R_div_q_le407 hD hq2 hqR hRle
  rw [Cp272_512_eq]
  linarith

/-- `Cs272_512 R q ≤ 38 + 2·Lb272 K·D` (verbatim `Cs272_512_eq`:
`(33 + log₂24) + 2·log₂(R/q) ≤ 33+5+2bD = 38+2bD`, using `logb2_24_le5`). -/
theorem Cs_bound407 {K : ℕ} {D : ℝ} {R q : ℕ} (hD : 2 ≤ D)
    (hq2 : 2 ≤ q) (hqR : q ≤ R) (hRle : (R : ℝ) ≤ Rmax272 K D) :
    Cs272_512 R q ≤ 38 + 2 * Lb272 K * D := by
  have h := logb2_R_div_q_le407 hD hq2 hqR hRle
  have h24 := logb2_24_le5
  rw [Cs272_512_eq]
  linarith

/-- The `q`-term of Handoff403 §2 with the common bound `38+2bD`:
`q·(38+2bD)·log₂q ≤ a·(38+2b)·b·D^11` for `2 ≤ q ≤ R ≤ Rmax272 K D`.
Chain: `q·log₂q ≤ (aD^9)(bD) = abD^10`;
`38+2bD ≤ (38+2b)D` (`D ≥ 2`, so `38 ≤ 38D`); multiply. -/
theorem q_term407 {K : ℕ} {D : ℝ} {R q : ℕ} (hD : 2 ≤ D)
    (hq2 : 2 ≤ q) (hqR : q ≤ R) (hRle : (R : ℝ) ≤ Rmax272 K D) :
    (q : ℝ) * (38 + 2 * Lb272 K * D) * Real.logb 2 (q : ℝ)
      ≤ Acoef272 K * (38 + 2 * Lb272 K) * Lb272 K * D ^ 11 := by
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) ≤ D := by linarith
  have ha : (0 : ℝ) ≤ Acoef272 K := Acoef272_nonneg K
  have hb : (0 : ℝ) ≤ Lb272 K := Lb272_nonneg K
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqleA : (q : ℝ) ≤ Acoef272 K * D ^ 9 :=
    le_trans (by exact_mod_cast hqR) hRle
  have hqRmax : (q : ℝ) ≤ Rmax272 K D := le_trans (by exact_mod_cast hqR) hRle
  have hlogq : Real.logb 2 (q : ℝ) ≤ Lb272 K * D :=
    logb2_nat_le_Rmax407 hD1 (by omega) hqRmax
  have hlogqnn : (0 : ℝ) ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
  have hprod1 : (q : ℝ) * Real.logb 2 (q : ℝ)
      ≤ (Acoef272 K * Lb272 K) * D ^ 10 := by
    calc (q : ℝ) * Real.logb 2 (q : ℝ)
        ≤ (Acoef272 K * D ^ 9) * (Lb272 K * D) :=
          mul_le_mul hqleA hlogq hlogqnn (mul_nonneg ha (pow_nonneg hDpos 9))
      _ = (Acoef272 K * Lb272 K) * D ^ 10 := by ring
  have hfactor : 38 + 2 * Lb272 K * D ≤ (38 + 2 * Lb272 K) * D := by
    have h38 : (38 : ℝ) ≤ 38 * D := le_mul_of_one_le_right (by norm_num) hD1
    calc 38 + 2 * Lb272 K * D ≤ 38 * D + 2 * Lb272 K * D := by linarith
      _ = (38 + 2 * Lb272 K) * D := by ring
  have hfactornn : (0 : ℝ) ≤ (38 + 2 * Lb272 K) * D :=
    mul_nonneg (by linarith [hb]) hDpos
  have hprodnn : (0 : ℝ) ≤ (q : ℝ) * Real.logb 2 (q : ℝ) :=
    mul_nonneg hqpos.le hlogqnn
  calc (q : ℝ) * (38 + 2 * Lb272 K * D) * Real.logb 2 (q : ℝ)
      = (38 + 2 * Lb272 K * D) * ((q : ℝ) * Real.logb 2 (q : ℝ)) := by ring
    _ ≤ ((38 + 2 * Lb272 K) * D) * ((Acoef272 K * Lb272 K) * D ^ 10) :=
        mul_le_mul hfactor hprod1 hprodnn hfactornn
    _ = Acoef272 K * (38 + 2 * Lb272 K) * Lb272 K * D ^ 11 := by ring

/-- `q·Cp272_512 R q·log₂q ≤ a(38+2b)b·D^11` (via `Cp_bound407` + `q_term407`). -/
theorem Cp_term407 {K : ℕ} {D : ℝ} {R q : ℕ} (hD : 2 ≤ D)
    (hq2 : 2 ≤ q) (hqR : q ≤ R) (hRle : (R : ℝ) ≤ Rmax272 K D) :
    (q : ℝ) * Cp272_512 R q * Real.logb 2 (q : ℝ)
      ≤ Acoef272 K * (38 + 2 * Lb272 K) * Lb272 K * D ^ 11 := by
  have hCp := Cp_bound407 hD hq2 hqR hRle
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hlognn : (0 : ℝ) ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
  calc (q : ℝ) * Cp272_512 R q * Real.logb 2 (q : ℝ)
      ≤ (q : ℝ) * (38 + 2 * Lb272 K * D) * Real.logb 2 (q : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hCp (mul_nonneg hqnn hlognn)
        calc (q : ℝ) * Cp272_512 R q * Real.logb 2 (q : ℝ)
            = Cp272_512 R q * ((q : ℝ) * Real.logb 2 (q : ℝ)) := by ring
          _ ≤ (38 + 2 * Lb272 K * D) * ((q : ℝ) * Real.logb 2 (q : ℝ)) := h
          _ = (q : ℝ) * (38 + 2 * Lb272 K * D) * Real.logb 2 (q : ℝ) := by ring
    _ ≤ Acoef272 K * (38 + 2 * Lb272 K) * Lb272 K * D ^ 11 :=
        q_term407 hD hq2 hqR hRle

/-- `q·Cs272_512 R q·log₂q ≤ a(38+2b)b·D^11` (via `Cs_bound407` + `q_term407`). -/
theorem Cs_term407 {K : ℕ} {D : ℝ} {R q : ℕ} (hD : 2 ≤ D)
    (hq2 : 2 ≤ q) (hqR : q ≤ R) (hRle : (R : ℝ) ≤ Rmax272 K D) :
    (q : ℝ) * Cs272_512 R q * Real.logb 2 (q : ℝ)
      ≤ Acoef272 K * (38 + 2 * Lb272 K) * Lb272 K * D ^ 11 := by
  have hCs := Cs_bound407 hD hq2 hqR hRle
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hlognn : (0 : ℝ) ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ q by omega))
  calc (q : ℝ) * Cs272_512 R q * Real.logb 2 (q : ℝ)
      ≤ (q : ℝ) * (38 + 2 * Lb272 K * D) * Real.logb 2 (q : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hCs (mul_nonneg hqnn hlognn)
        calc (q : ℝ) * Cs272_512 R q * Real.logb 2 (q : ℝ)
            = Cs272_512 R q * ((q : ℝ) * Real.logb 2 (q : ℝ)) := by ring
          _ ≤ (38 + 2 * Lb272 K * D) * ((q : ℝ) * Real.logb 2 (q : ℝ)) := h
          _ = (q : ℝ) * (38 + 2 * Lb272 K * D) * Real.logb 2 (q : ℝ) := by ring
    _ ≤ Acoef272 K * (38 + 2 * Lb272 K) * Lb272 K * D ^ 11 :=
        q_term407 hD hq2 hqR hRle

/-! ## §3. Handoff403 §2: the `loss` bound -/

/-- Pure arithmetic: `Lc·K·D^10 + Lc·D^2·(q+1) ≤ Lc·(K+a+1)·D^11`
for `Lc,K ≥ 0`, `a ≥ 1`, `D ≥ 2`, `q ≤ a·D^9`.
Term 1: `D^10 ≤ D^11`. Term 2:
`D^2(q+1) ≤ D^2(aD^9+1) = aD^11 + D^2 ≤ (a+1)D^11` (`D^2 ≤ D^11`). -/
theorem loss_arith407 {Lc K a D qv : ℝ} (hLc : 0 ≤ Lc) (hK : 0 ≤ K)
    (_ha : 1 ≤ a) (hD : 2 ≤ D) (hq : qv ≤ a * D ^ 9) :
    Lc * K * D ^ 10 + Lc * D ^ 2 * (qv + 1) ≤ Lc * (K + a + 1) * D ^ 11 := by
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) ≤ D := by linarith
  have hD10le11 : D ^ 10 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
  have hD2le11 : D ^ 2 ≤ D ^ 11 := pow_le_pow_right₀ hD1 (by norm_num)
  have t1 : Lc * K * D ^ 10 ≤ Lc * K * D ^ 11 :=
    mul_le_mul_of_nonneg_left hD10le11 (mul_nonneg hLc hK)
  have t2a : Lc * D ^ 2 * (qv + 1) ≤ Lc * D ^ 2 * (a * D ^ 9 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hLc (pow_nonneg hDpos 2))
  have hpow : D ^ 2 * D ^ 9 = D ^ 11 := by rw [← pow_add]
  have t2b : Lc * D ^ 2 * (a * D ^ 9 + 1) = Lc * (a * D ^ 11 + D ^ 2) := by
    calc Lc * D ^ 2 * (a * D ^ 9 + 1)
        = Lc * (a * (D ^ 2 * D ^ 9) + D ^ 2) := by ring
      _ = Lc * (a * D ^ 11 + D ^ 2) := by rw [hpow]
  have t2c : Lc * (a * D ^ 11 + D ^ 2) ≤ Lc * (a + 1) * D ^ 11 := by
    calc Lc * (a * D ^ 11 + D ^ 2)
        ≤ Lc * (a * D ^ 11 + D ^ 11) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hD2le11 _) hLc
      _ = Lc * (a + 1) * D ^ 11 := by ring
  calc Lc * K * D ^ 10 + Lc * D ^ 2 * (qv + 1)
      ≤ Lc * K * D ^ 11 + Lc * (a + 1) * D ^ 11 :=
        add_le_add t1 (le_trans t2a (le_trans (le_of_eq t2b) t2c))
    _ = Lc * (K + a + 1) * D ^ 11 := by ring

/-- `Sub406Step403.loss d0 q ≤ Lc·(K+a+1)·(d0+2)^11` for `q ≤ R ≤ Rmax272 K63_278 (d0+2)`,
with `Lc = localCoeff` (Sub405, `= 5b+324`), `K = (K63_278:ℝ)`, `a = Acoef272 K63_278`.
This is the third summand of `B407`. -/
theorem loss_le407 {d0 : ℝ} {R q : ℕ} (hd0 : 0 ≤ d0) (hqR : q ≤ R)
    (hRle : (R : ℝ) ≤ Rmax272 K63_278 (d0 + 2)) :
    loss d0 q ≤ Lc407 * ((K63_278 : ℝ) + a407 + 1) * (d0 + 2) ^ 11 := by
  have hD : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hqA : (q : ℝ) ≤ a407 * (d0 + 2) ^ 9 :=
    le_trans (by exact_mod_cast hqR) hRle
  have h := loss_arith407 (Lc := localCoeff) (K := (K63_278 : ℝ))
    (a := Acoef272 K63_278) (D := d0 + 2) (qv := (q : ℝ))
    Lc407_nonneg (Nat.cast_nonneg _) (Acoef272_ge_one K63_278) hD hqA
  unfold loss
  exact h

/-- Formula form of `loss_le407` with `Lc = 5·b407 + 324`
(Sub405 `localCoeff_eq`). -/
theorem loss_le_formula407 {d0 : ℝ} {R q : ℕ} (hd0 : 0 ≤ d0) (hqR : q ≤ R)
    (hRle : (R : ℝ) ≤ Rmax272 K63_278 (d0 + 2)) :
    loss d0 q ≤ (5 * b407 + 324) * ((K63_278 : ℝ) + a407 + 1) * (d0 + 2) ^ 11 := by
  have h := loss_le407 hd0 hqR hRle
  rwa [Lc407_eq] at h

/-! ## §4. Handoff403 §3 conversions: `D ≤ 3·log₂(2M/|T|)`, `J`, `C`

`KMInput230le265` uses the **natural** log `ℓ = Real.log (2M/|T|)`.
In log₂ units `ℓ₂ = Real.logb 2 (2M/|T|) = ℓ/ln 2`, the conversion is
`D = d0+2 ≤ 3ℓ₂` (needs `ℓ₂ ≥ 1`, from `2M/|T| ≥ 2`). In natural units
this is `D ≤ 3ℓ/ln 2`; then `2^{-J D^12} = exp(-J D^12 ln 2) ≥ exp(-C ℓ^12)`
for `C = J·ln2·(3/ln 2)^12` (`J407`/`C407` above). -/

/-- `D = d0+2 ≤ 3·log₂(2M/t)` in log₂ units, for `0 < t ≤ M` (nats):
`(M+1)/t ≤ 2M/t` gives `d0 ≤ log₂(2M/t)`, and `2M/t ≥ 2` gives
`log₂(2M/t) ≥ 1`, so `d0+2 ≤ ℓ₂+2 ≤ 3ℓ₂`. -/
theorem D_le_three_logb407 {M t : ℕ} (ht : 0 < t) (hle : t ≤ M) :
    Real.logb 2 (((M : ℝ) + 1) / (t : ℝ)) + 2
      ≤ 3 * Real.logb 2 (2 * (M : ℝ) / (t : ℝ)) := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have htM : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
  have hratio : ((M : ℝ) + 1) / (t : ℝ) ≤ 2 * (M : ℝ) / (t : ℝ) := by
    apply (div_le_div_iff_of_pos_right htR).mpr
    linarith
  have hd0le : Real.logb 2 (((M : ℝ) + 1) / (t : ℝ))
      ≤ Real.logb 2 (2 * (M : ℝ) / (t : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (div_pos (by have hnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _; linarith) htR)
      hratio
  have h2le : (2 : ℝ) ≤ 2 * (M : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ htR]
    linarith
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 (2 * (M : ℝ) / (t : ℝ)) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (2 * (M : ℝ) / (t : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  linarith

/-- `ln 2 ≤ ℓ = Real.log (2M/t)` for `0 < t ≤ M` (so `ℓ > 0`). -/
theorem log_nat_ge407 {M t : ℕ} (ht : 0 < t) (hle : t ≤ M) :
    Real.log 2 ≤ Real.log (2 * (M : ℝ) / (t : ℝ)) := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have htM : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
  have h2le : (2 : ℝ) ≤ 2 * (M : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ htR]
    linarith
  exact Real.log_le_log (by norm_num) h2le

/-- `D ≤ 3ℓ/ln 2` in natural-log units (`ℓ = Real.log (2M/t)`):
the `D_le_three_logb407` form rewritten by `logb 2 x = log x / log 2`. -/
theorem D_le_three_log_nat407 {M t : ℕ} (ht : 0 < t) (hle : t ≤ M) :
    Real.logb 2 (((M : ℝ) + 1) / (t : ℝ)) + 2
      ≤ 3 * Real.log (2 * (M : ℝ) / (t : ℝ)) / Real.log 2 := by
  have h := D_le_three_logb407 ht hle
  have heq : 3 * Real.logb 2 (2 * (M : ℝ) / (t : ℝ))
      = 3 * Real.log (2 * (M : ℝ) / (t : ℝ)) / Real.log 2 := by
    unfold Real.logb; ring
  rwa [heq] at h

/-- Terminal-exponent arithmetic of Handoff403 §3:
`(2j+1)·(B·D^11) + d0 ≤ ((2c+1)B+1)·D^12` for `j ≤ c·d0`, `c,B,d0 ≥ 0`,
`D = d0+2` (so `d0 ≤ D`, `D ≥ 1`). -/
theorem terminal_exponent_le407 {B c d0 : ℝ} {j : ℕ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hd0 : 0 ≤ d0) (hj : (j : ℝ) ≤ c * d0) :
    (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0
      ≤ ((2 * c + 1) * B + 1) * (d0 + 2) ^ 12 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hd0D : d0 ≤ d0 + 2 := by linarith
  have hcoef : (0 : ℝ) ≤ 2 * c * B := by positivity
  have hterm1 : (2 * c * B * d0) * (d0 + 2) ^ 11 ≤ (2 * c * B) * (d0 + 2) ^ 12 := by
    calc (2 * c * B * d0) * (d0 + 2) ^ 11
        ≤ ((2 * c * B) * (d0 + 2)) * (d0 + 2) ^ 11 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) 11)
          calc 2 * c * B * d0 = (2 * c * B) * d0 := by ring
            _ ≤ (2 * c * B) * (d0 + 2) := mul_le_mul_of_nonneg_left hd0D hcoef
      _ = (2 * c * B) * (d0 + 2) ^ 12 := by ring
  have hterm2 : B * (d0 + 2) ^ 11 ≤ B * (d0 + 2) ^ 12 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) hB
  have hterm3 : d0 ≤ (d0 + 2) ^ 12 := by
    calc d0 ≤ d0 + 2 := by linarith
      _ = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 12 := pow_le_pow_right₀ hD1 (by norm_num)
  have hstep1 : (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11)
      ≤ (2 * c * d0 + 1) * (B * (d0 + 2) ^ 11) :=
    mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg hB (pow_nonneg (by linarith) 11))
  calc (2 * (j : ℝ) + 1) * (B * (d0 + 2) ^ 11) + d0
      ≤ (2 * c * d0 + 1) * (B * (d0 + 2) ^ 11) + d0 :=
        add_le_add_left hstep1 _
    _ = (2 * c * B * d0) * (d0 + 2) ^ 11 + B * (d0 + 2) ^ 11 + d0 := by ring
    _ ≤ (2 * c * B) * (d0 + 2) ^ 12 + B * (d0 + 2) ^ 12 + (d0 + 2) ^ 12 :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ((2 * c + 1) * B + 1) * (d0 + 2) ^ 12 := by ring

/-- Exponent conversion (natural-log form matching `KMInput230le265`):
if `D ≤ 3ℓ/ln 2` then
`exp(-((ln2·J·(3/ln2)^12)·ℓ^12)) ≤ 2^{-J·D^12}`.
Proof: `J·D^12·ln2 ≤ J·ln2·(3ℓ/ln2)^12 = (ln2·J·(3/ln2)^12)·ℓ^12`,
then `Real.exp_le_exp` after rewriting `2^{-x}` as `exp(-x·ln 2)`. -/
theorem exp_le_rpow_of_D_le407 {J D ℓ : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (_hℓ : 0 ≤ ℓ) (hDle : D ≤ 3 * ℓ / Real.log 2) :
    Real.exp (-((Real.log 2 * J * (3 / Real.log 2) ^ 12) * ℓ ^ 12))
      ≤ (2 : ℝ) ^ (-(J * D ^ 12)) := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpowle : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
    pow_le_pow_left₀ hD hDle 12
  have hkey : J * D ^ 12 * Real.log 2
      ≤ (Real.log 2 * J * (3 / Real.log 2) ^ 12) * ℓ ^ 12 := by
    calc J * D ^ 12 * Real.log 2
        = (J * Real.log 2) * D ^ 12 := by ring
      _ ≤ (J * Real.log 2) * (3 * ℓ / Real.log 2) ^ 12 :=
          mul_le_mul_of_nonneg_left hpowle (mul_nonneg hJ hln2.le)
      _ = (Real.log 2 * J * (3 / Real.log 2) ^ 12) * ℓ ^ 12 := by
          rw [show (3 * ℓ / Real.log 2) = (3 / Real.log 2) * ℓ by ring, mul_pow]
          ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  linarith [hkey]

/-- Specific `C407` form: for `0 < t ≤ M`, `D := logb2((M+1)/t)+2`,
`ℓ := Real.log (2M/t)`,
`exp(-(C407·ℓ^12)) ≤ 2^{-J407·D^12}` — the exact factor shape needed
to feed a `2^{-J D^12}` bound into `KMInput230le265 C407`. -/
theorem exp_C407_le_rpow407 {M t : ℕ} (ht : 0 < t) (hle : t ≤ M) :
    Real.exp (-(C407 * (Real.log (2 * (M : ℝ) / (t : ℝ))) ^ 12))
      ≤ (2 : ℝ) ^ (-(J407
          * (Real.logb 2 (((M : ℝ) + 1) / (t : ℝ)) + 2) ^ 12)) := by
  have hDle := D_le_three_log_nat407 ht hle
  have hℓnn : (0 : ℝ) ≤ Real.log (2 * (M : ℝ) / (t : ℝ)) :=
    le_trans (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      (log_nat_ge407 ht hle)
  have hd0nn : (0 : ℝ) ≤ Real.logb 2 (((M : ℝ) + 1) / (t : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have htM : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    rw [le_div_iff₀ htR]
    linarith
  have hDnn : (0 : ℝ)
      ≤ Real.logb 2 (((M : ℝ) + 1) / (t : ℝ)) + 2 := by linarith
  unfold C407
  exact exp_le_rpow_of_D_le407 J407_pos407.le hDnn hℓnn hDle

/-! ## §5. Step-count bound `j ≤ c·d0` and the floor choice -/

/-- `j ≤ Cstep265·d0` from `μ_j ≤ 1` and `μ_j ≥ (1+1/1024)^j·2^{-d0}`:
the product is `≤ 1`, so `(1+1/1024)^j ≤ 2^{d0}` (cancel via
`2^{d0}·2^{-d0} = 1`); taking logs,
`j·ln(1+1/1024) ≤ d0·ln 2`; divide by `ln(1+1/1024) > 0` and use
`Cstep265 = ln 2/ln(1+1/1024)`. -/
theorem j_le_c_mul_d0_407 {j : ℕ} {d0 μ : ℝ}
    (hμ1 : μ ≤ 1)
    (hμge : (1 + 1 / 1024 : ℝ) ^ j * (2 : ℝ) ^ (-d0) ≤ μ) :
    (j : ℝ) ≤ Cstep265 * d0 := by
  have hgpos : (0 : ℝ) < 1 + 1 / 1024 := by norm_num
  have hprod1 : (1 + 1 / 1024 : ℝ) ^ j * (2 : ℝ) ^ (-d0) ≤ 1 :=
    le_trans hμge hμ1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have heq1 : ((2 : ℝ) ^ d0) * ((2 : ℝ) ^ (-d0)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hgpowle : (1 + 1 / 1024 : ℝ) ^ j ≤ (2 : ℝ) ^ d0 := by
    have hmul : ((1 + 1 / 1024 : ℝ) ^ j) * ((2 : ℝ) ^ (-d0))
        ≤ ((2 : ℝ) ^ d0) * ((2 : ℝ) ^ (-d0)) := by
      rw [heq1]; exact hprod1
    have hmul2 : ((2 : ℝ) ^ (-d0)) * ((1 + 1 / 1024 : ℝ) ^ j)
        ≤ ((2 : ℝ) ^ (-d0)) * ((2 : ℝ) ^ d0) := by
      calc ((2 : ℝ) ^ (-d0)) * ((1 + 1 / 1024 : ℝ) ^ j)
          = ((1 + 1 / 1024 : ℝ) ^ j) * ((2 : ℝ) ^ (-d0)) := by ring
        _ ≤ ((2 : ℝ) ^ d0) * ((2 : ℝ) ^ (-d0)) := hmul
        _ = ((2 : ℝ) ^ (-d0)) * ((2 : ℝ) ^ d0) := by ring
    exact (mul_le_mul_iff_right₀ h2pos).mp hmul2
  have hlogle : (j : ℝ) * Real.log (1 + 1 / 1024) ≤ d0 * Real.log 2 := by
    have h := Real.log_le_log (pow_pos hgpos j) hgpowle
    rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
    push_cast at h
    exact h
  have hlogg : (0 : ℝ) < Real.log (1 + 1 / 1024) :=
    Real.log_pos (by norm_num)
  have heqc : Cstep265 * d0 = (d0 * Real.log 2) / Real.log (1 + 1 / 1024) := by
    unfold Cstep265; ring
  rw [heqc]
  rw [le_div_iff₀ hlogg]
  exact hlogle

/-- Floor: `c·d0 < ⌊c·d0⌋₊ + 1` (`Nat.lt_floor_add_one`). -/
theorem floor_add_one_gt407 {c d0 : ℝ} :
    c * d0 < ((Nat.floor (c * d0) + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one (c * d0)
  push_cast at h ⊢
  exact h

/-- The choice `j = ⌊c·d0⌋₊+1` violates `j ≤ c·d0`
(so the existence branch at that `j` is excluded in Handoff403 §3). -/
theorem floor_j_not_le407 {c d0 : ℝ} :
    ¬ (((Nat.floor (c * d0) + 1 : ℕ) : ℝ) ≤ c * d0) :=
  not_le.mpr (floor_add_one_gt407)

end Erdos787Analytic.Sub408Constants
