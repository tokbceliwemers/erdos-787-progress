import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub331Prop810V3

/-!
# Sub272: final exponent accounting with enlarged Prop810 constants

Scratch only: `C:\Temp\opencode\sub272_exponent.lean`
(+ report `C:\Temp\opencode\sub272_exponent.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub272_exponent.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim inputs audited

* Sub294 `rank_bound_c8_810`: `rn ≤ r0 + Cd*K*d^9` from
  `rn ≤ r0 + n*(K*d^8)` and `n ≤ Cd*d`; `steps_le_log_div810`:
  `n*log(1+γ) ≤ d*log 2 → n ≤ (d*log 2)/log(1+γ)`.
  Sub322 identification: `r0 = 1`, `d = D = d0+2`, `K = K63`, `c = 8`,
  `γ = 1/1024`, `Cd = Cstep265 = log 2 / log (1+1/1024)` (Sub302).
  Hence `Rmax272 K63 D = (1 + Cstep265*K63) * D^9 = Rbound269 h D`.
* Sub331: `Cp271 r T = Cp810 (1/512) + 2*logb 2 (1024*r*T) + 1`
  with `Cp810 (1/512) = 28` (Sub322 `cp512_eq`), i.e. `Cp271 = 29 +
  2*logb 2 (1024*r*T)`; `Cs271 r T = Cs810 (1/512) + logb 2 (1024*r*T) + 1`
  with `Cs810 (1/512) = 33 + logb 2 24` (Sub322 `cs512_eq`).
  `T271 r = ∑_{k∈range(r+1)} (X0fam271 k + 1)`, `X0fam271 k ≥ 128`.
* Sub322 `KmInputs269`: fields `hCprog_ge : Cp810 (1/512) ≤ Cprog`,
  `hCsize_ge : Cs810 (1/512) ≤ Csize` are FIXED record reals;
  `C0total269 h = Cprog*(1+Cstep265*K63)*(logb 2 (1+Cstep265*K63) +
  9/log 2) + 2 + 2*Cstep265*Closs269 h`;
  `Cexpl269 h = C0total269 h * 531441 / (log 2)^11`;
  `final_arith269` exponent is `C0total269 h * D^12` with
  `D = d0+2`, using `hn : n ≤ Cstep265*D` and
  `hrn : rn ≤ Rbound269 h D`.
* Sub331 `hProp810_v3_of_le271` consumption condition:
  `(hCp : ∀ r, Cp271 r (T271 r) ≤ CpR)`, `(hCs : ∀ r, Cs271 r (T271 r) ≤ CsR)`
  for FIXED record constants `CpR, CsR`.

## Findings (degree count is decisive)

Hypothesis hTbound (weak, as assigned):
`∀ r, Real.log (T271 r) ≤ C_T * (r+2) * Real.log (r+2)`.
Then `logb 2 (T271 r) = O(r log r)`, so at `r ≍ Rmax ≍ D^9`:
`Cp271 ≍ R log R ≍ D^9 log D`, per-step loss
`Cp271 * r * logb 2 r ≍ D^18 (log D)^2`, times `n ≍ D` gives
scale `D^19 (log D)^2` for the size term. **Exponent 12 does NOT
follow from the weak hTbound** (proved formally below for the
upper-bound loss expression `totalLoss272`: it is not `O(D^12)`).
With crude `logb 2 x ≤ x / log 2` bounds (Sub302 `logb2_le265`)
the proved bound is `totalLoss272 ≤ Ctotal272 * D^21` for all
`d0 ≥ 0` (`final_arith271_weak`), `Ctotal272` explicit in
`K63` (through `Acoef272`) and `C_T`.

Exponent 12 IS recovered (`final_arith271_strong12`) under the
stronger effective hypothesis
`hTboundS : ∀ r, Real.log (T271 r) ≤ C_T * Real.log (r+2)`
(i.e. `log T271 r = O(log r)`, the scale of an effective
`X₀(r) = O(r log r)` threshold): then `Cp271 = O(log r)`,
per-step loss `O(D^10)` crudely, total `O(D^12)`. The sibling
effective-threshold work should target this strong form.

Record compatibility: NO fixed `CpR` satisfies
`∀ r, Cp271 r (T271 r) ≤ CpR` (proved: `cp271_unbounded272`,
using `T271 r ≥ 129*(r+1)`), and likewise for `Cs271`. So the
Sub322 record-constant route (`hCprog_ge`/`hCsize_ge` fixed
reals, `C0total269` fixed given the record) cannot absorb
`Cp271(Rmax(d0))` for all `d0`. The correct modification is
exactly the one formalized here: `d0`-dependent Prop810
constants bounded by `cpUB272/csUB272` at `R = Rmax272(d0)` and
absorbed into the `(d0+2)^21` (weak) resp. `(d0+2)^12` (strong)
exponent with an absolute coefficient.
-/

open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub331Prop810V3

namespace Erdos787Analytic.Sub335Exponent

/-! ## §1. Rank growth audit (Sub294 → Sub322 identification) -/

/-- Rank-bound coefficient: `1 + Cstep265 * K63` (so that
`Rmax272 K63 D = Acoef272 K63 * D^9`). -/
noncomputable def Acoef272 (K63 : ℕ) : ℝ :=
  1 + Cstep265 * (K63 : ℝ)

theorem Acoef272_ge_one (K63 : ℕ) : (1 : ℝ) ≤ Acoef272 K63 := by
  unfold Acoef272
  have h := mul_nonneg Cstep265_nonneg (Nat.cast_nonneg K63)
  linarith

theorem Acoef272_nonneg (K63 : ℕ) : (0 : ℝ) ≤ Acoef272 K63 :=
  le_trans (by norm_num) (Acoef272_ge_one K63)

/-- Terminal rank bound `Rmax(d0)` at `D = d0+2`:
`(1 + Cstep265*K63) * D^9`. -/
noncomputable def Rmax272 (K63 : ℕ) (D : ℝ) : ℝ :=
  Acoef272 K63 * D ^ 9

theorem Rmax272_ge_one (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    (1 : ℝ) ≤ Rmax272 K63 D := by
  unfold Rmax272
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ Acoef272 K63 * D ^ 9 :=
        mul_le_mul (Acoef272_ge_one K63) (one_le_pow₀ hD1) (by norm_num)
          (Acoef272_nonneg K63)

theorem Rmax272_nonneg (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    (0 : ℝ) ≤ Rmax272 K63 D :=
  le_trans (by norm_num) (Rmax272_ge_one K63 hD1)

/-- `Rmax272` is exactly Sub322's `Rbound269 h D`. -/
theorem Rmax272_eq_Rbound269 {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : Erdos787Analytic.Sub322KmRecord2.KmInputs269 K63 Cprog Csize C10 Cd2 Cr Css)
    (D : ℝ) :
    Rmax272 K63 D = Erdos787Analytic.Sub322KmRecord2.Rbound269 h D := by
  unfold Rmax272 Acoef272 Erdos787Analytic.Sub322KmRecord2.Rbound269
  ring

/-- Step count at `γ = 1/1024` (Sub294 `steps_le_log_div810`):
`n * log (1+1/1024) ≤ D * log 2 → n ≤ Cstep265 * D`. -/
theorem steps_bound272 {n : ℕ} {D : ℝ}
    (h : (n : ℝ) * Real.log (1 + 1 / 1024) ≤ D * Real.log 2) :
    (n : ℝ) ≤ Cstep265 * D := by
  have h1 := steps_le_log_div810 (show (0 : ℝ) < 1 / 1024 by norm_num) h
  have heq : Cstep265 * D = (D * Real.log 2) / Real.log (1 + 1 / 1024) := by
    unfold Cstep265
    ring
  rw [heq]
  exact h1

/-- Terminal rank (Sub294 `rank_bound_c8_810` at `r0 = 1`, `c = 8`,
`Cd = Cstep265`, `K = K63`, `d = D`): per-step rank growth
`≤ K63 * D^8` and `n ≤ Cstep265 * D` give `rn ≤ Rmax272 K63 D`. -/
theorem rankGrowth272 {K63 : ℕ} {D : ℝ} (hD1 : (1 : ℝ) ≤ D) {rn n : ℕ}
    (hstep : (rn : ℝ) ≤ (1 : ℝ) + (n : ℝ) * ((K63 : ℝ) * D ^ 8))
    (hn : (n : ℝ) ≤ Cstep265 * D) :
    (rn : ℝ) ≤ Rmax272 K63 D := by
  have hrb := rank_bound_c8_810 (r0 := 1) (K := (K63 : ℝ)) (d := D)
    (Cd := Cstep265) (Nat.cast_nonneg K63) (by linarith)
    (by simpa using hstep) hn
  have hD9 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
  calc (rn : ℝ) ≤ (1 : ℝ) + Cstep265 * (K63 : ℝ) * D ^ 9 := by
        simpa using hrb
    _ ≤ Acoef272 K63 * D ^ 9 := by
        unfold Acoef272
        have heq : (1 + Cstep265 * (K63 : ℝ)) * D ^ 9
            = D ^ 9 + Cstep265 * (K63 : ℝ) * D ^ 9 := by ring
        rw [heq]
        linarith [hD9]
    _ = Rmax272 K63 D := rfl

/-! ## §2. Crude `log₂` bounds at `Rmax` -/

/-- `log₂`-slope constant `(A + 9) / log 2`. -/
noncomputable def Lb272 (K63 : ℕ) : ℝ :=
  (Acoef272 K63 + 9) / Real.log 2

theorem Lb272_nonneg (K63 : ℕ) : (0 : ℝ) ≤ Lb272 K63 := by
  unfold Lb272
  exact div_nonneg (by linarith [Acoef272_nonneg K63])
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le

theorem Lb272_pos (K63 : ℕ) : (0 : ℝ) < Lb272 K63 := by
  unfold Lb272
  exact div_pos (by linarith [Acoef272_ge_one K63])
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num))

theorem logb2_Rmax272_le (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    Real.logb 2 (Rmax272 K63 D) ≤ Lb272 K63 * D := by
  have hA1 := Acoef272_ge_one K63
  have hDpos : (0 : ℝ) < D := by linarith
  have hlogbA : Real.logb 2 (Acoef272 K63) ≤ Acoef272 K63 / Real.log 2 :=
    logb2_le265 hA1
  have hlogbD : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have heq : Real.logb 2 (Rmax272 K63 D)
      = Real.logb 2 (Acoef272 K63) + 9 * Real.logb 2 D := by
    unfold Rmax272
    rw [Real.logb_mul (by linarith [Acoef272_nonneg K63] : Acoef272 K63 ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    push_cast
    ring
  have h1 : Real.logb 2 (Acoef272 K63) + 9 * Real.logb 2 D
      ≤ (Acoef272 K63 + 9 * D) / Real.log 2 := by
    have h9 := mul_le_mul_of_nonneg_left hlogbD (show (0 : ℝ) ≤ 9 by norm_num)
    have heq2 : Acoef272 K63 / Real.log 2 + 9 * (D / Real.log 2)
        = (Acoef272 K63 + 9 * D) / Real.log 2 := by ring
    linarith [hlogbA, h9, heq2.le]
  have h2 : (Acoef272 K63 + 9 * D) / Real.log 2 ≤ Lb272 K63 * D := by
    have hAD : Acoef272 K63 ≤ Acoef272 K63 * D :=
      le_mul_of_one_le_right (Acoef272_nonneg K63) hD1
    have hnum : Acoef272 K63 + 9 * D ≤ (Acoef272 K63 + 9) * D := by
      have heq3 : (Acoef272 K63 + 9) * D = Acoef272 K63 * D + 9 * D := by ring
      linarith [hAD, heq3.le]
    calc (Acoef272 K63 + 9 * D) / Real.log 2
        ≤ ((Acoef272 K63 + 9) * D) / Real.log 2 :=
          div_le_div_of_nonneg_right hnum
            (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
      _ = Lb272 K63 * D := by unfold Lb272; ring
  rw [heq]
  exact le_trans h1 h2

theorem logb2_Rmax272_nonneg (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    (0 : ℝ) ≤ Real.logb 2 (Rmax272 K63 D) :=
  Real.logb_nonneg (by norm_num) (Rmax272_ge_one K63 hD1)

theorem Rmax272_add_two_le (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    Rmax272 K63 D + 2 ≤ (Acoef272 K63 + 2) * D ^ 9 := by
  have hD9 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
  unfold Rmax272
  have heq : (Acoef272 K63 + 2) * D ^ 9
      = Acoef272 K63 * D ^ 9 + 2 * D ^ 9 := by ring
  rw [heq]
  linarith [hD9]

theorem log_Rmax272_add_two_le (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    Real.log (Rmax272 K63 D + 2) ≤ (Acoef272 K63 + 11) * D := by
  have hDpos : (0 : ℝ) < D := by linarith
  have hA2 : (0 : ℝ) < Acoef272 K63 + 2 := by
    linarith [Acoef272_ge_one K63]
  have hlogA2 : Real.log (Acoef272 K63 + 2) ≤ Acoef272 K63 + 2 := by
    have h := Real.log_le_sub_one_of_pos hA2
    linarith
  have hlogD : Real.log D ≤ D := by
    have h := Real.log_le_sub_one_of_pos hDpos
    linarith
  calc Real.log (Rmax272 K63 D + 2)
      ≤ Real.log ((Acoef272 K63 + 2) * D ^ 9) :=
        Real.log_le_log (by linarith [Rmax272_nonneg K63 hD1])
          (Rmax272_add_two_le K63 hD1)
    _ = Real.log (Acoef272 K63 + 2) + 9 * Real.log D := by
        rw [Real.log_mul hA2.ne' (pow_ne_zero 9 hDpos.ne'), Real.log_pow]
        push_cast
        ring
    _ ≤ (Acoef272 K63 + 2) + 9 * D := by linarith [hlogA2, hlogD]
    _ ≤ (Acoef272 K63 + 11) * D := by
        have hAD : Acoef272 K63 + 2 ≤ (Acoef272 K63 + 2) * D :=
          le_mul_of_one_le_right (by linarith [Acoef272_nonneg K63]) hD1
        have heq : (Acoef272 K63 + 11) * D
            = (Acoef272 K63 + 2) * D + 9 * D := by ring
        linarith [hAD, heq.le]

theorem Rmax272_add_two_mul_log_le (K63 : ℕ) {D : ℝ} (hD1 : (1 : ℝ) ≤ D) :
    (Rmax272 K63 D + 2) * Real.log (Rmax272 K63 D + 2)
      ≤ (Acoef272 K63 + 2) * (Acoef272 K63 + 11) * D ^ 10 := by
  calc (Rmax272 K63 D + 2) * Real.log (Rmax272 K63 D + 2)
      ≤ ((Acoef272 K63 + 2) * D ^ 9) * ((Acoef272 K63 + 11) * D) :=
        mul_le_mul (Rmax272_add_two_le K63 hD1) (log_Rmax272_add_two_le K63 hD1)
          (Real.log_nonneg (by linarith [Rmax272_ge_one K63 hD1]))
            (mul_nonneg (by linarith [Acoef272_nonneg K63])
              (pow_nonneg (by linarith) 9))
    _ = (Acoef272 K63 + 2) * (Acoef272 K63 + 11) * D ^ 10 := by ring

/-! ## §3. Upper-bound constants from `hTbound` -/

/-- Weak upper bound for `Cp271`: `49 + 2*logb 2 R +
(2*C_T/log 2)*(R+2)*log(R+2)` (from `logb 2 (1024*r*T271 r) =
10 + logb 2 r + logb 2 (T271 r)` and weak `hTbound`). -/
noncomputable def cpUB272 (C_T R : ℝ) : ℝ :=
  49 + 2 * Real.logb 2 R + (2 * C_T / Real.log 2) * (R + 2) * Real.log (R + 2)

/-- Weak upper bound for `Cs271`. -/
noncomputable def csUB272 (C_T R : ℝ) : ℝ :=
  44 + Real.logb 2 24 + Real.logb 2 R
    + (C_T / Real.log 2) * (R + 2) * Real.log (R + 2)

/-- Strong upper bound for `Cp271` (strong `hTboundS`). -/
noncomputable def cpUBS272 (C_T R : ℝ) : ℝ :=
  49 + 2 * Real.logb 2 R + (2 * C_T / Real.log 2) * Real.log (R + 2)

/-- Strong upper bound for `Cs271`. -/
noncomputable def csUBS272 (C_T R : ℝ) : ℝ :=
  44 + Real.logb 2 24 + Real.logb 2 R
    + (C_T / Real.log 2) * Real.log (R + 2)

theorem cpUB272_nonneg {C_T R : ℝ} (hC_T : (0 : ℝ) ≤ C_T) (hR1 : (1 : ℝ) ≤ R) :
    (0 : ℝ) ≤ cpUB272 C_T R := by
  unfold cpUB272
  have hlogb : (0 : ℝ) ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR1
  have hlog : (0 : ℝ) ≤ Real.log (R + 2) :=
    Real.log_nonneg (by linarith)
  have hterm : (0 : ℝ) ≤ (2 * C_T / Real.log 2) * (R + 2) * Real.log (R + 2) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hC_T)
        (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le) (by linarith)) hlog
  linarith [hlogb, hterm]

theorem csUB272_nonneg {C_T R : ℝ} (hC_T : (0 : ℝ) ≤ C_T) (hR1 : (1 : ℝ) ≤ R) :
    (0 : ℝ) ≤ csUB272 C_T R := by
  unfold csUB272
  have hlogb : (0 : ℝ) ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR1
  have hlogb24 : (0 : ℝ) ≤ Real.logb 2 24 :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  have hlog : (0 : ℝ) ≤ Real.log (R + 2) :=
    Real.log_nonneg (by linarith)
  have hterm : (0 : ℝ) ≤ (C_T / Real.log 2) * (R + 2) * Real.log (R + 2) :=
    mul_nonneg (mul_nonneg
      (div_nonneg hC_T (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le)
      (by linarith)) hlog
  linarith [hlogb, hlogb24, hterm]

theorem cpUBS272_nonneg {C_T R : ℝ} (hC_T : (0 : ℝ) ≤ C_T) (hR1 : (1 : ℝ) ≤ R) :
    (0 : ℝ) ≤ cpUBS272 C_T R := by
  unfold cpUBS272
  have hlogb : (0 : ℝ) ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR1
  have hlog : (0 : ℝ) ≤ Real.log (R + 2) :=
    Real.log_nonneg (by linarith)
  have hterm : (0 : ℝ) ≤ (2 * C_T / Real.log 2) * Real.log (R + 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le) hlog
  linarith [hlogb, hterm]

theorem csUBS272_nonneg {C_T R : ℝ} (hC_T : (0 : ℝ) ≤ C_T) (hR1 : (1 : ℝ) ≤ R) :
    (0 : ℝ) ≤ csUBS272 C_T R := by
  unfold csUBS272
  have hlogb : (0 : ℝ) ≤ Real.logb 2 R := Real.logb_nonneg (by norm_num) hR1
  have hlogb24 : (0 : ℝ) ≤ Real.logb 2 24 :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  have hlog : (0 : ℝ) ≤ Real.log (R + 2) :=
    Real.log_nonneg (by linarith)
  have hterm : (0 : ℝ) ≤ (C_T / Real.log 2) * Real.log (R + 2) :=
    mul_nonneg (div_nonneg hC_T
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le) hlog
  linarith [hlogb, hlogb24, hterm]

/-- Coefficient of `D^10` bounding weak `cpUB272` at `D`. -/
noncomputable def CpCoef272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  49 + 2 * Lb272 K63
    + (2 * C_T / Real.log 2) * (Acoef272 K63 + 2) * (Acoef272 K63 + 11)

/-- Coefficient of `D^10` bounding weak `csUB272` at `D`. -/
noncomputable def CsCoef272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  44 + 24 / Real.log 2 + Lb272 K63
    + (C_T / Real.log 2) * (Acoef272 K63 + 2) * (Acoef272 K63 + 11)

/-- Coefficient of `D^1` bounding strong `cpUBS272` at `D`. -/
noncomputable def CpCoefS272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  49 + 2 * Lb272 K63 + (2 * C_T / Real.log 2) * (Acoef272 K63 + 11)

/-- Coefficient of `D^1` bounding strong `csUBS272` at `D`. -/
noncomputable def CsCoefS272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  44 + 24 / Real.log 2 + Lb272 K63
    + (C_T / Real.log 2) * (Acoef272 K63 + 11)

theorem CpCoef272_nonneg {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T) :
    (0 : ℝ) ≤ CpCoef272 K63 C_T := by
  unfold CpCoef272
  have hterm : (0 : ℝ) ≤ (2 * C_T / Real.log 2) * (Acoef272 K63 + 2)
      * (Acoef272 K63 + 11) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hC_T)
        (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le)
      (by linarith [Acoef272_nonneg K63]))
      (by linarith [Acoef272_nonneg K63])
  have hLb : (0 : ℝ) ≤ 2 * Lb272 K63 :=
    mul_nonneg (by norm_num) (Lb272_nonneg K63)
  linarith [hterm, hLb]

theorem CsCoef272_nonneg {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T) :
    (0 : ℝ) ≤ CsCoef272 K63 C_T := by
  unfold CsCoef272
  have hterm : (0 : ℝ) ≤ (C_T / Real.log 2) * (Acoef272 K63 + 2)
      * (Acoef272 K63 + 11) :=
    mul_nonneg (mul_nonneg
      (div_nonneg hC_T (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le)
      (by linarith [Acoef272_nonneg K63]))
      (by linarith [Acoef272_nonneg K63])
  have h24 : (0 : ℝ) ≤ 24 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hLb := Lb272_nonneg K63
  linarith [hterm, h24, hLb]

theorem CpCoefS272_nonneg {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T) :
    (0 : ℝ) ≤ CpCoefS272 K63 C_T := by
  unfold CpCoefS272
  have hterm : (0 : ℝ) ≤ (2 * C_T / Real.log 2) * (Acoef272 K63 + 11) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hC_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le)
      (by linarith [Acoef272_nonneg K63])
  have hLb : (0 : ℝ) ≤ 2 * Lb272 K63 :=
    mul_nonneg (by norm_num) (Lb272_nonneg K63)
  linarith [hterm, hLb]

theorem CsCoefS272_nonneg {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T) :
    (0 : ℝ) ≤ CsCoefS272 K63 C_T := by
  unfold CsCoefS272
  have hterm : (0 : ℝ) ≤ (C_T / Real.log 2) * (Acoef272 K63 + 11) :=
    mul_nonneg (div_nonneg hC_T
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le)
      (by linarith [Acoef272_nonneg K63])
  have h24 : (0 : ℝ) ≤ 24 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hLb := Lb272_nonneg K63
  linarith [hterm, h24, hLb]

theorem cpUB272_le {K63 : ℕ} {C_T D : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hD1 : (1 : ℝ) ≤ D) :
    cpUB272 C_T (Rmax272 K63 D) ≤ CpCoef272 K63 C_T * D ^ 10 := by
  have hlogbR := logb2_Rmax272_le K63 hD1
  have hprod := Rmax272_add_two_mul_log_le K63 hD1
  have hcoefnn : (0 : ℝ) ≤ 2 * C_T / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) hC_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have htermle : (2 * C_T / Real.log 2) * (Rmax272 K63 D + 2)
        * Real.log (Rmax272 K63 D + 2)
      ≤ ((2 * C_T / Real.log 2) * (Acoef272 K63 + 2) * (Acoef272 K63 + 11))
        * D ^ 10 := by
    calc (2 * C_T / Real.log 2) * (Rmax272 K63 D + 2)
          * Real.log (Rmax272 K63 D + 2)
        = (2 * C_T / Real.log 2)
          * ((Rmax272 K63 D + 2) * Real.log (Rmax272 K63 D + 2)) := by ring
      _ ≤ (2 * C_T / Real.log 2)
          * ((Acoef272 K63 + 2) * (Acoef272 K63 + 11) * D ^ 10) :=
          mul_le_mul_of_nonneg_left hprod hcoefnn
      _ = ((2 * C_T / Real.log 2) * (Acoef272 K63 + 2) * (Acoef272 K63 + 11))
          * D ^ 10 := by ring
  have hDle10 : D ≤ D ^ 10 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 10 := pow_le_pow_right₀ hD1 (by norm_num)
  have h1le10 : (1 : ℝ) ≤ D ^ 10 := one_le_pow₀ hD1
  have h49 : (49 : ℝ) ≤ 49 * D ^ 10 :=
    le_mul_of_one_le_right (by norm_num) h1le10
  have h2logb : 2 * Real.logb 2 (Rmax272 K63 D) ≤ (2 * Lb272 K63) * D ^ 10 := by
    calc 2 * Real.logb 2 (Rmax272 K63 D) ≤ 2 * (Lb272 K63 * D) :=
          mul_le_mul_of_nonneg_left hlogbR (by norm_num)
      _ ≤ 2 * (Lb272 K63 * D ^ 10) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hDle10 (Lb272_nonneg K63)) (by norm_num)
      _ = (2 * Lb272 K63) * D ^ 10 := by ring
  unfold cpUB272 CpCoef272
  calc 49 + 2 * Real.logb 2 (Rmax272 K63 D)
        + (2 * C_T / Real.log 2) * (Rmax272 K63 D + 2)
          * Real.log (Rmax272 K63 D + 2)
      ≤ 49 * D ^ 10 + (2 * Lb272 K63) * D ^ 10
        + ((2 * C_T / Real.log 2) * (Acoef272 K63 + 2)
          * (Acoef272 K63 + 11)) * D ^ 10 :=
        add_le_add (add_le_add h49 h2logb) htermle
    _ = (49 + 2 * Lb272 K63
        + (2 * C_T / Real.log 2) * (Acoef272 K63 + 2)
          * (Acoef272 K63 + 11)) * D ^ 10 := by ring

theorem csUB272_le {K63 : ℕ} {C_T D : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hD1 : (1 : ℝ) ≤ D) :
    csUB272 C_T (Rmax272 K63 D) ≤ CsCoef272 K63 C_T * D ^ 10 := by
  have hlogbR := logb2_Rmax272_le K63 hD1
  have hprod := Rmax272_add_two_mul_log_le K63 hD1
  have hcoefnn : (0 : ℝ) ≤ C_T / Real.log 2 :=
    div_nonneg hC_T (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have htermle : (C_T / Real.log 2) * (Rmax272 K63 D + 2)
        * Real.log (Rmax272 K63 D + 2)
      ≤ ((C_T / Real.log 2) * (Acoef272 K63 + 2) * (Acoef272 K63 + 11))
        * D ^ 10 := by
    calc (C_T / Real.log 2) * (Rmax272 K63 D + 2)
          * Real.log (Rmax272 K63 D + 2)
        = (C_T / Real.log 2)
          * ((Rmax272 K63 D + 2) * Real.log (Rmax272 K63 D + 2)) := by ring
      _ ≤ (C_T / Real.log 2)
          * ((Acoef272 K63 + 2) * (Acoef272 K63 + 11) * D ^ 10) :=
          mul_le_mul_of_nonneg_left hprod hcoefnn
      _ = ((C_T / Real.log 2) * (Acoef272 K63 + 2) * (Acoef272 K63 + 11))
          * D ^ 10 := by ring
  have hDle10 : D ≤ D ^ 10 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 10 := pow_le_pow_right₀ hD1 (by norm_num)
  have h1le10 : (1 : ℝ) ≤ D ^ 10 := one_le_pow₀ hD1
  have h44 : (44 : ℝ) ≤ 44 * D ^ 10 :=
    le_mul_of_one_le_right (by norm_num) h1le10
  have h24nn : (0 : ℝ) ≤ 24 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have h24le : Real.logb 2 24 ≤ (24 / Real.log 2) * D ^ 10 := by
    have h1 : Real.logb 2 24 ≤ 24 / Real.log 2 :=
      logb2_le265 (by norm_num)
    have h2 : (24 : ℝ) / Real.log 2 ≤ (24 / Real.log 2) * D ^ 10 :=
      le_mul_of_one_le_right h24nn h1le10
    exact le_trans h1 h2
  have hlogble : Real.logb 2 (Rmax272 K63 D) ≤ Lb272 K63 * D ^ 10 :=
    le_trans hlogbR
      (mul_le_mul_of_nonneg_left hDle10 (Lb272_nonneg K63))
  unfold csUB272 CsCoef272
  calc 44 + Real.logb 2 24 + Real.logb 2 (Rmax272 K63 D)
        + (C_T / Real.log 2) * (Rmax272 K63 D + 2)
          * Real.log (Rmax272 K63 D + 2)
      ≤ 44 * D ^ 10 + (24 / Real.log 2) * D ^ 10 + Lb272 K63 * D ^ 10
        + ((C_T / Real.log 2) * (Acoef272 K63 + 2)
          * (Acoef272 K63 + 11)) * D ^ 10 :=
        add_le_add (add_le_add (add_le_add h44 h24le) hlogble) htermle
    _ = (44 + 24 / Real.log 2 + Lb272 K63
        + (C_T / Real.log 2) * (Acoef272 K63 + 2)
          * (Acoef272 K63 + 11)) * D ^ 10 := by ring

theorem cpUBS272_le {K63 : ℕ} {C_T D : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hD1 : (1 : ℝ) ≤ D) :
    cpUBS272 C_T (Rmax272 K63 D) ≤ CpCoefS272 K63 C_T * D ^ 1 := by
  have hlogbR := logb2_Rmax272_le K63 hD1
  have hlogR2 := log_Rmax272_add_two_le K63 hD1
  have hcoefnn : (0 : ℝ) ≤ 2 * C_T / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) hC_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have htermle : (2 * C_T / Real.log 2) * Real.log (Rmax272 K63 D + 2)
      ≤ ((2 * C_T / Real.log 2) * (Acoef272 K63 + 11)) * D := by
    calc (2 * C_T / Real.log 2) * Real.log (Rmax272 K63 D + 2)
        ≤ (2 * C_T / Real.log 2) * ((Acoef272 K63 + 11) * D) :=
          mul_le_mul_of_nonneg_left hlogR2 hcoefnn
      _ = ((2 * C_T / Real.log 2) * (Acoef272 K63 + 11)) * D := by ring
  have h49 : (49 : ℝ) ≤ 49 * D :=
    le_mul_of_one_le_right (by norm_num) hD1
  have h2logb : 2 * Real.logb 2 (Rmax272 K63 D) ≤ (2 * Lb272 K63) * D := by
    calc 2 * Real.logb 2 (Rmax272 K63 D) ≤ 2 * (Lb272 K63 * D) :=
          mul_le_mul_of_nonneg_left hlogbR (by norm_num)
      _ = (2 * Lb272 K63) * D := by ring
  unfold cpUBS272 CpCoefS272
  calc 49 + 2 * Real.logb 2 (Rmax272 K63 D)
        + (2 * C_T / Real.log 2) * Real.log (Rmax272 K63 D + 2)
      ≤ 49 * D + (2 * Lb272 K63) * D
        + ((2 * C_T / Real.log 2) * (Acoef272 K63 + 11)) * D :=
        add_le_add (add_le_add h49 h2logb) htermle
    _ = (49 + 2 * Lb272 K63
        + (2 * C_T / Real.log 2) * (Acoef272 K63 + 11)) * D ^ 1 := by ring

theorem csUBS272_le {K63 : ℕ} {C_T D : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hD1 : (1 : ℝ) ≤ D) :
    csUBS272 C_T (Rmax272 K63 D) ≤ CsCoefS272 K63 C_T * D ^ 1 := by
  have hlogbR := logb2_Rmax272_le K63 hD1
  have hlogR2 := log_Rmax272_add_two_le K63 hD1
  have hcoefnn : (0 : ℝ) ≤ C_T / Real.log 2 :=
    div_nonneg hC_T (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have htermle : (C_T / Real.log 2) * Real.log (Rmax272 K63 D + 2)
      ≤ ((C_T / Real.log 2) * (Acoef272 K63 + 11)) * D := by
    calc (C_T / Real.log 2) * Real.log (Rmax272 K63 D + 2)
        ≤ (C_T / Real.log 2) * ((Acoef272 K63 + 11) * D) :=
          mul_le_mul_of_nonneg_left hlogR2 hcoefnn
      _ = ((C_T / Real.log 2) * (Acoef272 K63 + 11)) * D := by ring
  have h44 : (44 : ℝ) ≤ 44 * D :=
    le_mul_of_one_le_right (by norm_num) hD1
  have h24nn : (0 : ℝ) ≤ 24 / Real.log 2 :=
    div_nonneg (by norm_num)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have h24le : Real.logb 2 24 ≤ (24 / Real.log 2) * D := by
    have h1 : Real.logb 2 24 ≤ 24 / Real.log 2 :=
      logb2_le265 (by norm_num)
    have h2 : (24 : ℝ) / Real.log 2 ≤ (24 / Real.log 2) * D :=
      le_mul_of_one_le_right h24nn hD1
    exact le_trans h1 h2
  unfold csUBS272 CsCoefS272
  calc 44 + Real.logb 2 24 + Real.logb 2 (Rmax272 K63 D)
        + (C_T / Real.log 2) * Real.log (Rmax272 K63 D + 2)
      ≤ 44 * D + (24 / Real.log 2) * D + Lb272 K63 * D
        + ((C_T / Real.log 2) * (Acoef272 K63 + 11)) * D :=
        add_le_add (add_le_add (add_le_add h44 h24le) hlogbR) htermle
    _ = (44 + 24 / Real.log 2 + Lb272 K63
        + (C_T / Real.log 2) * (Acoef272 K63 + 11)) * D ^ 1 := by ring

/-! ## §4. `Cp271`/`Cs271` dominated by the UBs -/

theorem logb2_1024_eq272 : Real.logb 2 (1024 : ℝ) = 10 := by
  have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem logb2_1024_mul_eq272 {r : ℕ} (hr1 : 1 ≤ r) :
    Real.logb 2 (1024 * (r : ℝ) * T271 r)
      = 10 + Real.logb 2 (r : ℝ) + Real.logb 2 (T271 r) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hTpos : (0 : ℝ) < T271 r := lt_of_lt_of_le (by norm_num) (T271_ge_128 r)
  calc Real.logb 2 (1024 * (r : ℝ) * T271 r)
      = Real.logb 2 (1024 * (r : ℝ)) + Real.logb 2 (T271 r) :=
        Real.logb_mul (mul_ne_zero (by norm_num) hrpos.ne') hTpos.ne'
    _ = (Real.logb 2 1024 + Real.logb 2 (r : ℝ)) + Real.logb 2 (T271 r) := by
        rw [Real.logb_mul (by norm_num) hrpos.ne']
    _ = 10 + Real.logb 2 (r : ℝ) + Real.logb 2 (T271 r) := by
        rw [logb2_1024_eq272]

/-- Generic domination: any bound `B` on `logb 2 (T271 r)` bounds
`Cp271 r (T271 r)` at ranks `r ≤ R`. -/
theorem cp271_le_of_logbT_le {r : ℕ} {R B : ℝ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R) (hB : Real.logb 2 (T271 r) ≤ B) :
    Cp271 r (T271 r) ≤ 49 + 2 * Real.logb 2 R + 2 * B := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlogbr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 R :=
    logb2_mono265 hrpos hrR
  unfold Cp271
  rw [Erdos787Analytic.Sub322KmRecord2.cp512_eq, logb2_1024_mul_eq272 hr1]
  linarith [hlogbr, hB]

/-- Generic domination for `Cs271`. -/
theorem cs271_le_of_logbT_le {r : ℕ} {R B : ℝ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R) (hB : Real.logb 2 (T271 r) ≤ B) :
    Cs271 r (T271 r) ≤ 44 + Real.logb 2 24 + Real.logb 2 R + B := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlogbr : Real.logb 2 (r : ℝ) ≤ Real.logb 2 R :=
    logb2_mono265 hrpos hrR
  unfold Cs271
  rw [Erdos787Analytic.Sub322KmRecord2.cs512_eq, logb2_1024_mul_eq272 hr1]
  linarith [hlogbr, hB]

/-- Weak `hTbound` in `logb 2` form, monotone in the rank bound `R`. -/
theorem logbT271_le_weak272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTbound : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2))
    (hrR : (r : ℝ) ≤ R) :
    Real.logb 2 (T271 r)
      ≤ (C_T / Real.log 2) * (R + 2) * Real.log (R + 2) := by
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hprodle : ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      ≤ (R + 2) * Real.log (R + 2) :=
    mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (by linarith)
  have h2 : C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
      ≤ C_T * ((R + 2) * Real.log (R + 2)) := by
    have h := mul_le_mul_of_nonneg_left hprodle hC_T
    have heq : C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)
        = C_T * (((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) := by ring
    rw [heq]
    exact h
  unfold Real.logb
  calc Real.log (T271 r) / Real.log 2
      ≤ (C_T * ((R + 2) * Real.log (R + 2))) / Real.log 2 :=
        div_le_div_of_nonneg_right (le_trans (hTbound r) h2)
          (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    _ = (C_T / Real.log 2) * (R + 2) * Real.log (R + 2) := by ring

/-- Strong `hTboundS` in `logb 2` form. -/
theorem logbT271_le_strong272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hrR : (r : ℝ) ≤ R) :
    Real.logb 2 (T271 r) ≤ (C_T / Real.log 2) * Real.log (R + 2) := by
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlogle : Real.log ((r : ℝ) + 2) ≤ Real.log (R + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hlogle hC_T
  unfold Real.logb
  calc Real.log (T271 r) / Real.log 2
      ≤ (C_T * Real.log (R + 2)) / Real.log 2 :=
        div_le_div_of_nonneg_right (le_trans (hTboundS r) h2)
          (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    _ = (C_T / Real.log 2) * Real.log (R + 2) := by ring

theorem cp271_le_cpUB272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTbound : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cp271 r (T271 r) ≤ cpUB272 C_T R := by
  have hB := logbT271_le_weak272 hC_T hTbound hrR
  calc Cp271 r (T271 r)
      ≤ 49 + 2 * Real.logb 2 R
        + 2 * ((C_T / Real.log 2) * (R + 2) * Real.log (R + 2)) :=
        cp271_le_of_logbT_le hr1 hrR hB
    _ = cpUB272 C_T R := by unfold cpUB272; ring

theorem cs271_le_csUB272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTbound : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cs271 r (T271 r) ≤ csUB272 C_T R := by
  have hB := logbT271_le_weak272 hC_T hTbound hrR
  calc Cs271 r (T271 r)
      ≤ 44 + Real.logb 2 24 + Real.logb 2 R
        + ((C_T / Real.log 2) * (R + 2) * Real.log (R + 2)) :=
        cs271_le_of_logbT_le hr1 hrR hB
    _ = csUB272 C_T R := by unfold csUB272; ring

theorem cp271_le_cpUBS272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cp271 r (T271 r) ≤ cpUBS272 C_T R := by
  have hB := logbT271_le_strong272 hC_T hTboundS hrR
  calc Cp271 r (T271 r)
      ≤ 49 + 2 * Real.logb 2 R
        + 2 * ((C_T / Real.log 2) * Real.log (R + 2)) :=
        cp271_le_of_logbT_le hr1 hrR hB
    _ = cpUBS272 C_T R := by unfold cpUBS272; ring

theorem cs271_le_csUBS272 {C_T R : ℝ} {r : ℕ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ R) :
    Cs271 r (T271 r) ≤ csUBS272 C_T R := by
  have hB := logbT271_le_strong272 hC_T hTboundS hrR
  calc Cs271 r (T271 r)
      ≤ 44 + Real.logb 2 24 + Real.logb 2 R
        + ((C_T / Real.log 2) * Real.log (R + 2)) :=
        cs271_le_of_logbT_le hr1 hrR hB
    _ = csUBS272 C_T R := by unfold csUBS272; ring

/-! ## §5. Per-application losses at rank `r ≤ R` -/

/-- Many-progressions `log₂`-loss at rank `r`: `Cp271 * r * logb 2 r`
(`r^{-(Cp271*r)} = 2^{-(Cp271*r*logb 2 r)}`). -/
noncomputable def progLoss272 (r : ℕ) : ℝ :=
  Cp271 r (T271 r) * (r : ℝ) * Real.logb 2 (r : ℝ)

/-- Size `log₂`-loss at rank `r`: `Cs271 * r * logb 2 r`. -/
noncomputable def sizeLoss272 (r : ℕ) : ℝ :=
  Cs271 r (T271 r) * (r : ℝ) * Real.logb 2 (r : ℝ)

theorem progLoss272_le_of_le {r : ℕ} {R cpb : ℝ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R) (hR1 : (1 : ℝ) ≤ R) (hcpbnn : (0 : ℝ) ≤ cpb)
    (hcp : Cp271 r (T271 r) ≤ cpb) :
    progLoss272 r ≤ cpb * R * Real.logb 2 R := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hlogbrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) hr1R
  have hrr : (r : ℝ) * Real.logb 2 (r : ℝ) ≤ R * Real.logb 2 R :=
    mul_le_mul hrR (logb2_mono265 hrpos hrR) hlogbrnn (by linarith)
  unfold progLoss272
  calc Cp271 r (T271 r) * (r : ℝ) * Real.logb 2 (r : ℝ)
      = Cp271 r (T271 r) * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
    _ ≤ cpb * (R * Real.logb 2 R) :=
        mul_le_mul hcp hrr (mul_nonneg hrpos.le hlogbrnn) hcpbnn
    _ = cpb * R * Real.logb 2 R := by ring

theorem sizeLoss272_le_of_le {r : ℕ} {R csb : ℝ} (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R) (hR1 : (1 : ℝ) ≤ R) (hcsbnn : (0 : ℝ) ≤ csb)
    (hcs : Cs271 r (T271 r) ≤ csb) :
    sizeLoss272 r ≤ csb * R * Real.logb 2 R := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hlogbrnn : (0 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) hr1R
  have hrr : (r : ℝ) * Real.logb 2 (r : ℝ) ≤ R * Real.logb 2 R :=
    mul_le_mul hrR (logb2_mono265 hrpos hrR) hlogbrnn (by linarith)
  unfold sizeLoss272
  calc Cs271 r (T271 r) * (r : ℝ) * Real.logb 2 (r : ℝ)
      = Cs271 r (T271 r) * ((r : ℝ) * Real.logb 2 (r : ℝ)) := by ring
    _ ≤ csb * (R * Real.logb 2 R) :=
        mul_le_mul hcs hrr (mul_nonneg hrpos.le hlogbrnn) hcsbnn
    _ = csb * R * Real.logb 2 R := by ring

/-! ## §6. Total loss and the absorbed exponent -/

/-- One Prop810-derived monomial `cUB * R * logb 2 R` bounded by
`C * A * Lb * D^(p+10)` when `cUB ≤ C * D^p`. -/
theorem prop810Term_le272 {cUB C : ℝ} (K63 : ℕ) {D : ℝ} {p : ℕ}
    (hC : (0 : ℝ) ≤ C) (hcnn : (0 : ℝ) ≤ cUB) (hD1 : (1 : ℝ) ≤ D)
    (hc : cUB ≤ C * D ^ p) :
    cUB * Rmax272 K63 D * Real.logb 2 (Rmax272 K63 D)
      ≤ C * Acoef272 K63 * Lb272 K63 * D ^ (p + 10) := by
  have hR : Rmax272 K63 D = Acoef272 K63 * D ^ 9 := rfl
  have hRnn : (0 : ℝ) ≤ Rmax272 K63 D := Rmax272_nonneg K63 hD1
  have hCDpnn : (0 : ℝ) ≤ C * D ^ p :=
    mul_nonneg hC (pow_nonneg (by linarith) p)
  have hlogbRle := logb2_Rmax272_le K63 hD1
  have hlogbRnn := logb2_Rmax272_nonneg K63 hD1
  have hstep1 : cUB * Rmax272 K63 D ≤ (C * D ^ p) * (Acoef272 K63 * D ^ 9) :=
    mul_le_mul hc (le_of_eq hR) hRnn hCDpnn
  have hstep2 : cUB * Rmax272 K63 D * Real.logb 2 (Rmax272 K63 D)
      ≤ ((C * D ^ p) * (Acoef272 K63 * D ^ 9)) * (Lb272 K63 * D) :=
    mul_le_mul hstep1 hlogbRle hlogbRnn
      (mul_nonneg hCDpnn (mul_nonneg (Acoef272_nonneg K63)
        (pow_nonneg (by linarith) 9)))
  have hpow : D ^ p * D ^ 9 * D = D ^ (p + 10) := by
    calc D ^ p * D ^ 9 * D = D ^ (p + 9) * D := by rw [pow_add]
      _ = D ^ (p + 9) * D ^ 1 := by rw [pow_one]
      _ = D ^ (p + 10) := by rw [← pow_add]
  calc cUB * Rmax272 K63 D * Real.logb 2 (Rmax272 K63 D)
      ≤ ((C * D ^ p) * (Acoef272 K63 * D ^ 9)) * (Lb272 K63 * D) := hstep2
    _ = (C * Acoef272 K63 * Lb272 K63) * (D ^ p * D ^ 9 * D) := by ring
    _ = C * Acoef272 K63 * Lb272 K63 * D ^ (p + 10) := by rw [hpow]

/-- Total `log₂`-loss (Sub322 `final_arith269` exponent shape):
terminal many term `+ (D+1)` (density `D` + factor `1/2`)
`+ 2 * nB * (per-step size term)`, with `cpUB/csUB` the Prop810
upper-bound constants at `R = Rmax272 K63 (d0+2)`. -/
noncomputable def totalLossGen272 (cpUB csUB : ℝ) (K63 : ℕ) (d0 : ℝ) : ℝ :=
  cpUB * Rmax272 K63 (d0 + 2) * Real.logb 2 (Rmax272 K63 (d0 + 2))
    + ((d0 + 2) + 1)
    + 2 * (Cstep265 * (d0 + 2))
      * (csUB * Rmax272 K63 (d0 + 2) * Real.logb 2 (Rmax272 K63 (d0 + 2)))

/-- Absorbed-exponent bound: if `cpUB ≤ C1 * D^p` and
`csUB ≤ C2 * D^p` then total loss `≤ (C1*A*Lb +
2*Cstep*C2*A*Lb + 2) * D^(p+11)`. -/
theorem totalLossGen272_le {cpUB csUB C1 C2 : ℝ} {K63 : ℕ} {d0 : ℝ} {p : ℕ}
    (hC1 : (0 : ℝ) ≤ C1) (hC2 : (0 : ℝ) ≤ C2)
    (hcpnn : (0 : ℝ) ≤ cpUB) (hcsnn : (0 : ℝ) ≤ csUB) (hd0 : (0 : ℝ) ≤ d0)
    (hcp : cpUB ≤ C1 * (d0 + 2) ^ p) (hcs : csUB ≤ C2 * (d0 + 2) ^ p) :
    totalLossGen272 cpUB csUB K63 d0
      ≤ (C1 * Acoef272 K63 * Lb272 K63
        + 2 * Cstep265 * C2 * Acoef272 K63 * Lb272 K63 + 2) * (d0 + 2) ^ (p + 11) := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hprog := prop810Term_le272 K63 hC1 hcpnn hD1 hcp
  have hsizeStep := prop810Term_le272 K63 hC2 hcsnn hD1 hcs
  have hcoef1nn : (0 : ℝ) ≤ C1 * Acoef272 K63 * Lb272 K63 :=
    mul_nonneg (mul_nonneg hC1 (Acoef272_nonneg K63)) (Lb272_nonneg K63)
  have hprog11 : cpUB * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2))
      ≤ (C1 * Acoef272 K63 * Lb272 K63) * (d0 + 2) ^ (p + 11) := by
    calc cpUB * Rmax272 K63 (d0 + 2) * Real.logb 2 (Rmax272 K63 (d0 + 2))
        ≤ C1 * Acoef272 K63 * Lb272 K63 * (d0 + 2) ^ (p + 10) := hprog
      _ ≤ (C1 * Acoef272 K63 * Lb272 K63) * (d0 + 2) ^ (p + 11) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hD1 (by omega : p + 10 ≤ p + 11)) hcoef1nn
  have hsize : 2 * (Cstep265 * (d0 + 2))
        * (csUB * Rmax272 K63 (d0 + 2) * Real.logb 2 (Rmax272 K63 (d0 + 2)))
      ≤ (2 * Cstep265 * C2 * Acoef272 K63 * Lb272 K63) * (d0 + 2) ^ (p + 11) := by
    have hnn2 : (0 : ℝ) ≤ 2 * (Cstep265 * (d0 + 2)) :=
      mul_nonneg (by norm_num)
        (mul_nonneg Cstep265_nonneg (by linarith))
    have hpow : (d0 + 2) * (d0 + 2) ^ (p + 10) = (d0 + 2) ^ (p + 11) := by
      calc (d0 + 2) * (d0 + 2) ^ (p + 10)
          = (d0 + 2) ^ 1 * (d0 + 2) ^ (p + 10) := by rw [pow_one]
        _ = (d0 + 2) ^ (1 + (p + 10)) := by rw [← pow_add]
        _ = (d0 + 2) ^ (p + 11) := by congr 1; ring
    calc 2 * (Cstep265 * (d0 + 2))
          * (csUB * Rmax272 K63 (d0 + 2)
            * Real.logb 2 (Rmax272 K63 (d0 + 2)))
        ≤ 2 * (Cstep265 * (d0 + 2))
          * (C2 * Acoef272 K63 * Lb272 K63 * (d0 + 2) ^ (p + 10)) :=
          mul_le_mul_of_nonneg_left hsizeStep hnn2
      _ = (2 * Cstep265 * C2 * Acoef272 K63 * Lb272 K63)
          * ((d0 + 2) * (d0 + 2) ^ (p + 10)) := by ring
      _ = (2 * Cstep265 * C2 * Acoef272 K63 * Lb272 K63)
          * (d0 + 2) ^ (p + 11) := by rw [hpow]
  have hDterm : (d0 + 2) + 1 ≤ 2 * (d0 + 2) ^ (p + 11) := by
    have h1 : (d0 + 2) ≤ (d0 + 2) ^ (p + 11) := by
      calc (d0 + 2) = (d0 + 2) ^ 1 := (pow_one _).symm
        _ ≤ (d0 + 2) ^ (p + 11) :=
            pow_le_pow_right₀ hD1 (by omega : 1 ≤ p + 11)
    have h2 : (1 : ℝ) ≤ (d0 + 2) ^ (p + 11) := one_le_pow₀ hD1
    linarith
  unfold totalLossGen272
  calc cpUB * Rmax272 K63 (d0 + 2) * Real.logb 2 (Rmax272 K63 (d0 + 2))
        + ((d0 + 2) + 1)
        + 2 * (Cstep265 * (d0 + 2))
          * (csUB * Rmax272 K63 (d0 + 2)
            * Real.logb 2 (Rmax272 K63 (d0 + 2)))
      ≤ (C1 * Acoef272 K63 * Lb272 K63) * (d0 + 2) ^ (p + 11)
        + 2 * (d0 + 2) ^ (p + 11)
        + (2 * Cstep265 * C2 * Acoef272 K63 * Lb272 K63) * (d0 + 2) ^ (p + 11) :=
        add_le_add (add_le_add hprog11 hDterm) hsize
    _ = (C1 * Acoef272 K63 * Lb272 K63
        + 2 * Cstep265 * C2 * Acoef272 K63 * Lb272 K63 + 2)
        * (d0 + 2) ^ (p + 11) := by ring

/-- Weak total loss: upper-bound expression built from `cpUB272`/
`csUB272` at `Rmax272 K63 (d0+2)` (justified as a bound for the
actual per-rank losses by `cp271_le_cpUB272`/`cs271_le_csUB272`
under weak `hTbound`). -/
noncomputable def totalLoss272 (K63 : ℕ) (C_T d0 : ℝ) : ℝ :=
  totalLossGen272 (cpUB272 C_T (Rmax272 K63 (d0 + 2)))
    (csUB272 C_T (Rmax272 K63 (d0 + 2))) K63 d0

/-- Strong total loss (strong `hTboundS` upper bounds). -/
noncomputable def totalLossS272 (K63 : ℕ) (C_T d0 : ℝ) : ℝ :=
  totalLossGen272 (cpUBS272 C_T (Rmax272 K63 (d0 + 2)))
    (csUBS272 C_T (Rmax272 K63 (d0 + 2))) K63 d0

/-- Absolute coefficient in the weak `D^21` bound. -/
noncomputable def Ctotal272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  CpCoef272 K63 C_T * Acoef272 K63 * Lb272 K63
    + 2 * Cstep265 * CsCoef272 K63 C_T * Acoef272 K63 * Lb272 K63 + 2

/-- Absolute coefficient in the strong `D^12` bound. -/
noncomputable def CtotalS272 (K63 : ℕ) (C_T : ℝ) : ℝ :=
  CpCoefS272 K63 C_T * Acoef272 K63 * Lb272 K63
    + 2 * Cstep265 * CsCoefS272 K63 C_T * Acoef272 K63 * Lb272 K63 + 2

theorem Ctotal272_nonneg {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T) :
    (0 : ℝ) ≤ Ctotal272 K63 C_T := by
  unfold Ctotal272
  have t1 : (0 : ℝ) ≤ CpCoef272 K63 C_T * Acoef272 K63 * Lb272 K63 :=
    mul_nonneg (mul_nonneg (CpCoef272_nonneg hC_T) (Acoef272_nonneg K63))
      (Lb272_nonneg K63)
  have t2 : (0 : ℝ) ≤ 2 * Cstep265 * CsCoef272 K63 C_T * Acoef272 K63
      * Lb272 K63 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      Cstep265_nonneg) (CsCoef272_nonneg hC_T)) (Acoef272_nonneg K63))
      (Lb272_nonneg K63)
  linarith [t1, t2]

theorem CtotalS272_nonneg {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T) :
    (0 : ℝ) ≤ CtotalS272 K63 C_T := by
  unfold CtotalS272
  have t1 : (0 : ℝ) ≤ CpCoefS272 K63 C_T * Acoef272 K63 * Lb272 K63 :=
    mul_nonneg (mul_nonneg (CpCoefS272_nonneg hC_T) (Acoef272_nonneg K63))
      (Lb272_nonneg K63)
  have t2 : (0 : ℝ) ≤ 2 * Cstep265 * CsCoefS272 K63 C_T * Acoef272 K63
      * Lb272 K63 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      Cstep265_nonneg) (CsCoefS272_nonneg hC_T)) (Acoef272_nonneg K63))
      (Lb272_nonneg K63)
  linarith [t1, t2]

/-- **Weak final arithmetic** (`final_arith271`, weak form):
under weak `hTbound` (consumed via `cp271_le_cpUB272` /
`cs271_le_csUB272` to justify `totalLoss272` as an upper bound
for the actual losses; the inequality itself is pure), for all
`d0 ≥ 0`,
`totalLoss272 K63 C_T d0 ≤ Ctotal272 K63 C_T * (d0+2)^21`. -/
theorem final_arith271_weak {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTbound : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2))
    {d0 : ℝ} (hd0 : (0 : ℝ) ≤ d0) :
    totalLoss272 K63 C_T d0 ≤ Ctotal272 K63 C_T * (d0 + 2) ^ 21 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  unfold totalLoss272 Ctotal272
  exact totalLossGen272_le (CpCoef272_nonneg hC_T) (CsCoef272_nonneg hC_T)
    (cpUB272_nonneg hC_T hR1) (csUB272_nonneg hC_T hR1) hd0
    (cpUB272_le hC_T hD1) (csUB272_le hC_T hD1)

theorem final_arith271_weak_exists {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTbound : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * ((r : ℝ) + 2) * Real.log ((r : ℝ) + 2)) :
    ∃ C d0₀ : ℝ, (0 : ℝ) ≤ C ∧ ∀ d0 ≥ d0₀,
      totalLoss272 K63 C_T d0 ≤ C * (d0 + 2) ^ 21 :=
  ⟨Ctotal272 K63 C_T, 0, Ctotal272_nonneg hC_T,
    fun d0 hd0 => final_arith271_weak hC_T hTbound hd0⟩

/-- **Strong final arithmetic** (the `D^12` form): under strong
`hTboundS` (`log (T271 r) ≤ C_T * log (r+2)`), for all `d0 ≥ 0`,
`totalLossS272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0+2)^12`. -/
theorem final_arith271_strong12 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * Real.log ((r : ℝ) + 2))
    {d0 : ℝ} (hd0 : (0 : ℝ) ≤ d0) :
    totalLossS272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0 + 2) ^ 12 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  unfold totalLossS272 CtotalS272
  exact totalLossGen272_le (CpCoefS272_nonneg hC_T) (CsCoefS272_nonneg hC_T)
    (cpUBS272_nonneg hC_T hR1) (csUBS272_nonneg hC_T hR1) hd0
    (cpUBS272_le hC_T hD1) (csUBS272_le hC_T hD1)

theorem final_arith271_strong12_exists {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hTboundS : ∀ r : ℕ, Real.log (T271 r)
      ≤ C_T * Real.log ((r : ℝ) + 2)) :
    ∃ C d0₀ : ℝ, (0 : ℝ) ≤ C ∧ ∀ d0 ≥ d0₀,
      totalLossS272 K63 C_T d0 ≤ C * (d0 + 2) ^ 12 :=
  ⟨CtotalS272 K63 C_T, 0, CtotalS272_nonneg hC_T,
    fun d0 hd0 => final_arith271_strong12 hC_T hTboundS hd0⟩

/-! ## §7. Record incompatibility: no fixed dominating constant -/

theorem T271_ge_129_mul272 (r : ℕ) :
    129 * ((r : ℝ) + 1) ≤ T271 r := by
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (129 : ℝ) ≤ X0fam271 k + 1 := by
    intro k _
    have h := (X0fam271_spec k).1
    linarith
  calc 129 * ((r : ℝ) + 1) = ∑ _k ∈ Finset.range (r + 1), (129 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ k ∈ Finset.range (r + 1), (X0fam271 k + 1) :=
        Finset.sum_le_sum hterm
    _ = T271 r := rfl

theorem logb1024_T271_ge272 {r : ℕ} (hr1 : 1 ≤ r) :
    Real.logb 2 (129 * ((r : ℝ) + 1))
      ≤ Real.logb 2 (1024 * (r : ℝ) * T271 r) := by
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have h1024r : (1 : ℝ) ≤ 1024 * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hr1R (show (0 : ℝ) ≤ 1024 by norm_num)
    linarith
  have hTnn : (0 : ℝ) ≤ T271 r := by
    have h := T271_ge_128 r
    linarith
  apply logb2_mono265 (by positivity : (0 : ℝ) < 129 * ((r : ℝ) + 1))
  calc 129 * ((r : ℝ) + 1) ≤ T271 r := T271_ge_129_mul272 r
    _ = 1 * T271 r := by ring
    _ ≤ (1024 * (r : ℝ)) * T271 r :=
        mul_le_mul_of_nonneg_right h1024r hTnn
    _ = 1024 * (r : ℝ) * T271 r := rfl

theorem logb2_rpow_two272 (y : ℝ) :
    Real.logb 2 ((2 : ℝ) ^ y) = y := by
  unfold Real.logb
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_assoc,
    div_self (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne', mul_one]

theorem exists_r_logb129_ge272 (y : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ y ≤ Real.logb 2 (129 * ((r : ℝ) + 1)) := by
  obtain ⟨r, hr⟩ := exists_nat_gt ((2 : ℝ) ^ y / 129)
  have hYpos : (0 : ℝ) < (2 : ℝ) ^ y :=
    Real.rpow_pos_of_pos (by norm_num) y
  have hrposR : (0 : ℝ) < (r : ℝ) :=
    lt_trans (div_pos hYpos (by norm_num)) hr
  have hr1 : 1 ≤ r := by
    have h0 : 0 < r := by exact_mod_cast hrposR
    omega
  have h129Y : (2 : ℝ) ^ y ≤ 129 * ((r : ℝ) + 1) := by
    have h := (div_lt_iff₀ (show (0 : ℝ) < 129 by norm_num)).mp hr
    have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith [h, hrnn]
  refine ⟨r, hr1, ?_⟩
  calc y = Real.logb 2 ((2 : ℝ) ^ y) := (logb2_rpow_two272 y).symm
    _ ≤ Real.logb 2 (129 * ((r : ℝ) + 1)) :=
        logb2_mono265 hYpos h129Y

/-- `Cp271 r (T271 r)` is unbounded in `r`: no fixed record
constant can dominate it for all ranks (the `hCp` hypothesis of
Sub331 `hProp810_v3_of_le271` is unsatisfiable). -/
theorem cp271_unbounded272 (CpR : ℝ) :
    ∃ r : ℕ, CpR < Cp271 r (T271 r) := by
  obtain ⟨r, hr1, hlogb⟩ := exists_r_logb129_ge272 ((CpR - 28) / 2)
  refine ⟨r, ?_⟩
  have hge := logb1024_T271_ge272 hr1
  unfold Cp271
  rw [Erdos787Analytic.Sub322KmRecord2.cp512_eq]
  linarith [hlogb, hge]

/-- `Cs271 r (T271 r)` is likewise unbounded. -/
theorem cs271_unbounded272 (CsR : ℝ) :
    ∃ r : ℕ, CsR < Cs271 r (T271 r) := by
  obtain ⟨r, hr1, hlogb⟩ := exists_r_logb129_ge272 (CsR - 33)
  refine ⟨r, ?_⟩
  have hge := logb1024_T271_ge272 hr1
  have hlogb24nn : (0 : ℝ) ≤ Real.logb 2 24 :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  unfold Cs271
  rw [Erdos787Analytic.Sub322KmRecord2.cs512_eq]
  linarith [hlogb, hge, hlogb24nn]

theorem no_fixed_CpR272 :
    ¬ ∃ CpR : ℝ, ∀ r : ℕ, Cp271 r (T271 r) ≤ CpR := by
  rintro ⟨CpR, h⟩
  obtain ⟨r, hr⟩ := cp271_unbounded272 CpR
  exact absurd (h r) (not_le.mpr hr)

theorem no_fixed_CsR272 :
    ¬ ∃ CsR : ℝ, ∀ r : ℕ, Cs271 r (T271 r) ≤ CsR := by
  rintro ⟨CsR, h⟩
  obtain ⟨r, hr⟩ := cs271_unbounded272 CsR
  exact absurd (h r) (not_le.mpr hr)

/-! ## §8. Weak `hTbound` cannot give exponent 12 (for the UB loss) -/

theorem cpUB272_ge_term272 {C_T R : ℝ} (hC_T : (0 : ℝ) ≤ C_T)
    (hR1 : (1 : ℝ) ≤ R) :
    (2 * C_T / Real.log 2) * R * Real.log R ≤ cpUB272 C_T R := by
  have hcoefnn : (0 : ℝ) ≤ 2 * C_T / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) hC_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have htermle : (2 * C_T / Real.log 2) * R * Real.log R
      ≤ (2 * C_T / Real.log 2) * (R + 2) * Real.log (R + 2) := by
    calc (2 * C_T / Real.log 2) * R * Real.log R
        = (2 * C_T / Real.log 2) * (R * Real.log R) := by ring
      _ ≤ (2 * C_T / Real.log 2) * ((R + 2) * Real.log (R + 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
              (Real.log_nonneg hR1) (by linarith)) hcoefnn
      _ = (2 * C_T / Real.log 2) * (R + 2) * Real.log (R + 2) := by ring
  unfold cpUB272
  have hlogbnn : (0 : ℝ) ≤ Real.logb 2 R :=
    Real.logb_nonneg (by norm_num) hR1
  linarith [htermle, hlogbnn]

theorem totalLoss272_ge_prog272 (K63 : ℕ) {C_T d0 : ℝ}
    (hC_T : (0 : ℝ) ≤ C_T) (hd0 : (0 : ℝ) ≤ d0) :
    cpUB272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2))
      ≤ totalLoss272 K63 C_T d0 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  have hsizenn : (0 : ℝ) ≤ 2 * (Cstep265 * (d0 + 2))
      * (csUB272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2))) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg Cstep265_nonneg (by linarith)))
      (mul_nonneg (mul_nonneg (csUB272_nonneg hC_T hR1) (Rmax272_nonneg K63 hD1))
        (logb2_Rmax272_nonneg K63 hD1))
  unfold totalLoss272 totalLossGen272
  linarith [hsizenn]

theorem totalLoss272_ge_C1D18_272 (K63 : ℕ) {C_T d0 : ℝ}
    (hC_T : (0 : ℝ) ≤ C_T) (hd0 : (0 : ℝ) ≤ d0) :
    (2 * C_T) * (Acoef272 K63) ^ 2 * (d0 + 2) ^ 18
      ≤ totalLoss272 K63 C_T d0 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hD2 : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hR1 := Rmax272_ge_one K63 hD1
  have hRnn : (0 : ℝ) ≤ Rmax272 K63 (d0 + 2) := Rmax272_nonneg K63 hD1
  have hRgeD : (d0 + 2) ≤ Rmax272 K63 (d0 + 2) := by
    calc (d0 + 2) = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 9 := pow_le_pow_right₀ hD1 (by norm_num)
      _ = 1 * (d0 + 2) ^ 9 := by ring
      _ ≤ Acoef272 K63 * (d0 + 2) ^ 9 :=
          mul_le_mul_of_nonneg_right (Acoef272_ge_one K63)
            (pow_nonneg (by linarith) 9)
      _ = Rmax272 K63 (d0 + 2) := rfl
  have hR2 : (2 : ℝ) ≤ Rmax272 K63 (d0 + 2) := le_trans hD2 hRgeD
  have hlogbRge1 : (1 : ℝ) ≤ Real.logb 2 (Rmax272 K63 (d0 + 2)) := by
    calc (1 : ℝ) = Real.logb 2 2 :=
          (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (Rmax272 K63 (d0 + 2)) :=
          logb2_mono265 (by norm_num) hR2
  have hlogRge : Real.log 2 ≤ Real.log (Rmax272 K63 (d0 + 2)) :=
    Real.log_le_log (by norm_num) hR2
  have hcoefnn : (0 : ℝ) ≤ 2 * C_T / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) hC_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  have hcpge := cpUB272_ge_term272 hC_T hR1
  have hcpUBnn : (0 : ℝ) ≤ cpUB272 C_T (Rmax272 K63 (d0 + 2)) :=
    cpUB272_nonneg hC_T hR1
  have hprog1 : ((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2)
        * Real.log (Rmax272 K63 (d0 + 2))) * Rmax272 K63 (d0 + 2)
      ≤ cpUB272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2)
        * Real.logb 2 (Rmax272 K63 (d0 + 2)) := by
    have hs1 : ((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2)
          * Real.log (Rmax272 K63 (d0 + 2))) * Rmax272 K63 (d0 + 2)
        ≤ (cpUB272 C_T (Rmax272 K63 (d0 + 2))) * Rmax272 K63 (d0 + 2) :=
      mul_le_mul_of_nonneg_right hcpge hRnn
    have hs2 : (((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2)
          * Real.log (Rmax272 K63 (d0 + 2))) * Rmax272 K63 (d0 + 2)) * 1
        ≤ (cpUB272 C_T (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2))
          * Real.logb 2 (Rmax272 K63 (d0 + 2)) :=
      mul_le_mul hs1 hlogbRge1 (by norm_num) (mul_nonneg hcpUBnn hRnn)
    simpa using hs2
  have hcoef2 : (2 * C_T / Real.log 2) * Real.log 2 = 2 * C_T :=
    div_mul_cancel₀ (2 * C_T)
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  have hprog2 : (2 * C_T) * (Acoef272 K63) ^ 2 * (d0 + 2) ^ 18
      ≤ ((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2)
        * Real.log (Rmax272 K63 (d0 + 2))) * Rmax272 K63 (d0 + 2) := by
    have hR : Rmax272 K63 (d0 + 2) = Acoef272 K63 * (d0 + 2) ^ 9 := rfl
    have hcoefRnn : (0 : ℝ) ≤ (2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2) :=
      mul_nonneg hcoefnn hRnn
    calc (2 * C_T) * (Acoef272 K63) ^ 2 * (d0 + 2) ^ 18
        = (2 * C_T) * (Rmax272 K63 (d0 + 2)) ^ 2 := by rw [hR]; ring
      _ = ((2 * C_T / Real.log 2) * Real.log 2) * (Rmax272 K63 (d0 + 2)) ^ 2 := by
          rw [hcoef2]
      _ = (2 * C_T / Real.log 2) * (Rmax272 K63 (d0 + 2) ^ 2 * Real.log 2) := by
          ring
      _ = ((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2)) * Real.log 2
          * Rmax272 K63 (d0 + 2) := by ring
      _ ≤ ((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2))
          * Real.log (Rmax272 K63 (d0 + 2)) * Rmax272 K63 (d0 + 2) := by
          apply mul_le_mul_of_nonneg_right _ hRnn
          exact mul_le_mul_of_nonneg_left hlogRge hcoefRnn
      _ = ((2 * C_T / Real.log 2) * Rmax272 K63 (d0 + 2)
          * Real.log (Rmax272 K63 (d0 + 2))) * Rmax272 K63 (d0 + 2) := by ring
  have hprog := totalLoss272_ge_prog272 K63 hC_T hd0
  linarith [hprog2, hprog1, hprog]

/-- The weak upper-bound loss is NOT `O((d0+2)^12)`: its terminal
term is `≥ 2*C_T*A^2*(d0+2)^18`. Hence exponent 12 cannot be
obtained from weak `hTbound` via the `cpUB272` upper bounds;
the strong `hTboundS` (or a sharper effective threshold) is
necessary for the `D^12` shape. -/
theorem totalLoss272_not_O12_272 {K63 : ℕ} {C_T : ℝ} (hC_T : (0 : ℝ) < C_T) :
    ¬ ∃ C d0₀ : ℝ, ∀ d0 ≥ d0₀,
      totalLoss272 K63 C_T d0 ≤ C * (d0 + 2) ^ 12 := by
  rintro ⟨C, d0₀, hC⟩
  set c1 : ℝ := (2 * C_T) * (Acoef272 K63) ^ 2 with hc1def
  have hc1pos : (0 : ℝ) < c1 := by
    rw [hc1def]
    exact mul_pos (mul_pos (by norm_num) hC_T)
      (pow_pos (lt_of_lt_of_le (by norm_num) (Acoef272_ge_one K63)) 2)
  set D : ℝ := max (max (d0₀ + 2) 2) (|C| / c1 + 1) with hDdef
  have hDge : d0₀ + 2 ≤ D :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hD2 : (2 : ℝ) ≤ D :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hDgt : |C| / c1 < D :=
    lt_of_lt_of_le (by linarith : |C| / c1 < |C| / c1 + 1) (le_max_right _ _)
  have hd0ge : d0₀ ≤ D - 2 := by linarith [hDge]
  have hd0nn : (0 : ℝ) ≤ D - 2 := by linarith [hD2]
  have heqD : (D - 2) + 2 = D := by ring
  have hle := hC (D - 2) hd0ge
  rw [heqD] at hle
  have hge := totalLoss272_ge_C1D18_272 K63 hC_T.le hd0nn
  rw [heqD] at hge
  have hle2 : c1 * D ^ 18 ≤ C * D ^ 12 := le_trans hge hle
  have hDpos : (0 : ℝ) < D := by linarith [hD2]
  have h6 : c1 * D ^ 6 ≤ C := by
    have heq : c1 * D ^ 18 = (c1 * D ^ 6) * D ^ 12 := by ring
    rw [heq] at hle2
    exact le_of_mul_le_mul_right hle2 (pow_pos hDpos 12)
  have hD6ge : D ≤ D ^ 6 := by
    calc D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 6 := pow_le_pow_right₀ (by linarith [hD2] : (1 : ℝ) ≤ D)
          (by norm_num)
  have hc1D : |C| < c1 * D := by
    have h := (div_lt_iff₀ hc1pos).mp hDgt
    have hcomm : D * c1 = c1 * D := mul_comm D c1
    linarith [h, hcomm.le]
  have hc1D6 : |C| < c1 * D ^ 6 :=
    lt_of_lt_of_le hc1D (mul_le_mul_of_nonneg_left hD6ge hc1pos.le)
  have hCle : C ≤ |C| := le_abs_self C
  linarith [h6, hc1D6, hCle]

end Erdos787Analytic.Sub335Exponent

#print axioms Erdos787Analytic.Sub335Exponent.rankGrowth272
#print axioms Erdos787Analytic.Sub335Exponent.final_arith271_weak
#print axioms Erdos787Analytic.Sub335Exponent.final_arith271_strong12
#print axioms Erdos787Analytic.Sub335Exponent.no_fixed_CpR272
#print axioms Erdos787Analytic.Sub335Exponent.totalLoss272_not_O12_272
