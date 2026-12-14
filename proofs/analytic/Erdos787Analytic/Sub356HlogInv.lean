import Erdos787Analytic.Sub355DblEta2
import Erdos787Analytic.Sub330M1aResid
import Erdos787Analytic.Sub323H77Weak
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub352Capstone3

/-!
# Sub277: `ρ`-floor invariant + `hlog` repair (degree `(d0+2)^3`)

Scratch only: `C:\Temp\opencode\sub277_hloginv.lean` (+ report
`C:\Temp\opencode\sub277_hloginv.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub277_hloginv.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub356HlogInv`.

## Verdicts consumed (verbatim, see report for line citations)

* Sub355 `hlog_of_floor_explicit276` / `hlog_le_of_floor276`: from one
  floor step, `logb₂(2πR/ρ') ≤ logb₂(2πR) + logb₂(Den) + logb₂(1/ρ)
  + (Dpar/2 + 9)`, and `≤ 268·(d0+2)²` modulo three log inputs and
  `Dpar ≤ 525·(d0+2)²` (`Dpar_le_of_pow4_le276`). The verbatim
  `(d0+2)²` hlog is **not** derivable: `Dpar/2` alone reaches
  `262.5·(d0+2)²`, and `logb₂(1/ρ)` is not in the field hypotheses.
* Sub330 `rho'_floor_uniform271` (exact uniform floor):
  `ρ0·ν0/(8·10⁶·Γcard²·(1+D263)) ≤ ρ'` from
  `((ρ0·ν·(1/2)²)/(10⁶·Γcard²·(1+D263))) ≤ 2ρ'` and `ν0 ≤ ν`;
  `exists_params271`: `ν = min 1 (√η/512)`, `k = Dpar+10`,
  `√(2^{-Dpar})/512 ≤ ν`.
* Sub323 `record_sbound_le4π270`, `exponent_domination4π270`,
  `sbound_le_of_exponent_domination4π270`: the `sbound` chain at
  hlog `≤ (d0+2)²`, exponent `C10·(d0+2)^10 + Cd2·(d0+2)²·(r'+1) + …`.
* Sub316 `stage3_core268` / `sbound_le_of_exponent_domination268`:
  the original `(d0+2)²` hlog clause form.

## What is proved here

* §1 Per-step `ρ` loss audit (exact Sub330 uniform floor form):
  `logb₂(1/ρ') ≤ logb₂(1/ρ) + (Dpar/2 + 9) + logb₂(Den)`
  (`rhoLog_succ_le_of_floor277`), `logb₂(Den) ≤ 23 + 2·logb₂r + logb₂(1+D)`
  (`logb2_Den277`; `23` since `8·10⁶ < 2²³`), hence per-step loss
  `≤ 285·(d0+2)²` (`rhoLog_step_le277`) under the `^4` budget
  `((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8` and the two explicit log inputs
  `logb₂r, logb₂(1+D) ≤ (d0+2)²`. Coefficient check:
  `262.5 (Dpar/2) + 2.25 (9/(d0+2)²) + 5.75 (23/(d0+2)²) + 3 ≤ 273.5 ≤ 285`.
* §1 Invariant (`rhoLog_invariant277`, by induction on `j`, abstract
  `ρ` sequence): `logb₂(1/ρ_j) ≤ logb₂(1/ρ_0) + j·285·(d0+2)²`; with
  `j ≤ n ≤ Cstep265·(d0+2)` (`steps277` = Sub335 `steps_bound272`)
  and the remaining initial-radius hypothesis
  `hρ0 : logb₂(1/ρ_0) ≤ C_ρ·(d0+2)³`:
  `logb₂(1/ρ_j) ≤ C_ρ·(d0+2)³ + 285·Cstep265·(d0+2)³`
  (`rhoLog_le_of_steps277`). So `logb₂(1/ρ) ≤ (d0+2)²` is **not**
  preserved by the floor chain: the accumulated loss is `O((d0+2)³)`.
* §2 Repaired hlog: `logb₂(2πR) ≤ (Lb272 K63 + 1)·(d0+2)³` for
  `R ≤ Rmax272 K63 (d0+2)` (= Sub352 `Rbound270 K63 (d0+2)`,
  `(1+Cstep265·K63)·(d0+2)^9`; Sub335 `logb2_Rmax272_le` gives
  `logb₂R ≤ Lb272·(d0+2)`), and the log-supply lemma
  `logb₂r ≤ (d0+2)²` from `r ≤ Rbound270` when `Lb272 K63 ≤ d0+2`
  (`logb_le_Xsq_of_Rbound270_277`). Hence
  `logb₂(2πR/ρ_j) ≤ Chlog277 C_ρ K63 · (d0+2)³` with
  `Chlog277 C_ρ K63 := C_ρ + 285·Cstep265 + (Lb272 K63 + 1)`.
* §3 `sbound` consumption at the repaired hlog (**degree correction**):
  `exponent_domination277` / `sbound_le_of_hlog277` — the Sub323 chain
  with `hlog ≤ Chlog·(d0+2)³` gives exponent
  `C10·(d0+2)^11 + Cd2·(d0+2)³·(r'+1) + Cr·(r'+1)·logb₂(r'+1)`.
  The verbatim record exponent `C10·(d0+2)^10` (a fortiori
  `C10·(d0+2)^8`) **cannot** absorb `R·logb₂(2πR/ρ')` at rank
  `R ≍ K63·(d0+2)^8` with `logb₂ ≍ (d0+2)³`: the product is
  `≍ (d0+2)^11`, and enlarging the fixed constant `C10` does not
  change the degree. The record exponent must be amended
  `10 → 11`, `2 → 3` in the `Cd2` term (per-step; times
  `n ≲ (d0+2)` this is the usual total `(d0+2)^12`).
  Enlarged constants are available from any record:
  `exists_sbound_constants277` (Sub316 `exists_kmInputs268_ge268`
  at `L = max ((Chlog+1)·K63) (Chlog+1)`).
* §4 Assembly `hlog277_discharge`: under `hρ0` (exact form in §1)
  and the per-step floors/log inputs, every `j ≤ n` satisfies the
  repaired hlog, the exponent domination, and the record `sbound`
  in the amended `^11` form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub323H77Weak
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub355DblEta2

namespace Erdos787Analytic.Sub356HlogInv

/-! ## §0. The repaired hlog constant -/

/-- `Chlog277 C_ρ K63 = C_ρ + 285·Cstep265 + (Lb272 K63 + 1)`:
initial-radius coefficient `C_ρ`, accumulated floor-chain loss
`285·Cstep265`, and `logb₂(2πR)` coefficient `Lb272 K63 + 1`
(Sub335 `Lb272`). -/
noncomputable def Chlog277 (Cρ : ℝ) (K63 : ℕ) : ℝ :=
  Cρ + 285 * Cstep265 + (Lb272 K63 + 1)

theorem Chlog277_nonneg277 {Cρ : ℝ} (hCρ : 0 ≤ Cρ) (K63 : ℕ) :
    0 ≤ Chlog277 Cρ K63 := by
  unfold Chlog277
  have h1 : (0 : ℝ) ≤ 285 * Cstep265 :=
    mul_nonneg (by norm_num) Cstep265_nonneg
  have h2 : (0 : ℝ) ≤ Lb272 K63 := Lb272_nonneg K63
  linarith

/-! ## §1. Per-step `ρ` loss audit and the floor invariant -/

/-- **Per-step loss, explicit form** (the `ρ`-only core of Sub355
`hlog_of_floor_explicit276`, at the exact Sub330 uniform floor
`rho'_floor_uniform271`): from
`ρ·(√(2^{-Dpar})/512)/Den ≤ ρ'` with
`Den = 8·10⁶·r²·(1+D)`,
`logb₂(1/ρ') ≤ logb₂(1/ρ) + (Dpar/2 + 9) + logb₂(Den)`.
The `Dpar/2 + 9` is `logb₂(1/ν₀)` for `ν₀ = √(2^{-Dpar})/512`
(Sub355 `logb2_sqrt_div512_276`; `ν₀ ≤ ν` is Sub330
`exists_params271`). -/
theorem rhoLog_succ_le_of_floor277 {ρ ρ' r D : ℝ} {Dpar : ℕ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr : 0 < r) (hD : 0 ≤ D)
    (hfloor : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * r ^ 2 * (1 + D)) ≤ ρ') :
    Real.logb 2 (1 / ρ') ≤ Real.logb 2 (1 / ρ) + ((Dpar : ℝ) / 2 + 9)
      + Real.logb 2 (8000000 * r ^ 2 * (1 + D)) := by
  set ν0 : ℝ := Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512 with hνdef
  set Den : ℝ := 8000000 * r ^ 2 * (1 + D) with hDendef
  have hu : (0 : ℝ) < 1 / (2 : ℝ) ^ Dpar := by positivity
  have hνpos : 0 < ν0 := by
    rw [hνdef]
    exact div_pos (Real.sqrt_pos.mpr hu) (by norm_num)
  have hDenpos : 0 < Den := by
    rw [hDendef]
    positivity
  have hfloorpos : 0 < ρ * ν0 / Den := by positivity
  have hle : 1 / ρ' ≤ Den / (ρ * ν0) := by
    have h1 : 1 / ρ' ≤ 1 / (ρ * ν0 / Den) :=
      one_div_le_one_div_of_le hfloorpos hfloor
    have e : (1 : ℝ) / (ρ * ν0 / Den) = Den / (ρ * ν0) := by
      field_simp
    rwa [e] at h1
  have hargpos : (0 : ℝ) < 1 / ρ' := by positivity
  have hlogle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    hargpos hle
  have hνlog : Real.logb 2 ν0 = -((Dpar : ℝ) / 2) - 9 := by
    rw [hνdef]
    exact logb2_sqrt_div512_276 Dpar
  have hsplit : Real.logb 2 (Den / (ρ * ν0))
      = Real.logb 2 (1 / ρ) + ((Dpar : ℝ) / 2 + 9) + Real.logb 2 Den := by
    rw [Real.logb_div hDenpos.ne' (mul_ne_zero hρ.ne' hνpos.ne'),
      Real.logb_mul hρ.ne' hνpos.ne', hνlog, one_div, Real.logb_inv]
    ring
  rw [hsplit] at hlogle
  exact hlogle

/-- `logb₂(8·10⁶) ≤ 23` since `8·10⁶ < 2²³ = 8388608`. -/
theorem logb2_eightMillion_le23_277 :
    Real.logb 2 (8000000 : ℝ) ≤ 23 := by
  calc Real.logb 2 (8000000 : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ 23) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _ = 23 := by
        rw [Real.logb_pow,
          Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
        norm_num

/-- **Denominator log audit**: `logb₂(8·10⁶·r²·(1+D)) ≤ 23 + 2·logb₂r
+ logb₂(1+D)`. (The `+20` of the sketch is `logb₂(10⁶) < 20`; at the
exact uniform-floor constant `8·10⁶` the rigorous bound is `23`.) -/
theorem logb2_Den277 {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    Real.logb 2 (8000000 * r ^ 2 * (1 + D))
      ≤ 23 + 2 * Real.logb 2 r + Real.logb 2 (1 + D) := by
  have h1D : (0 : ℝ) < 1 + D := by linarith
  have hsplit : Real.logb 2 (8000000 * r ^ 2 * (1 + D))
      = Real.logb 2 (8000000 : ℝ) + 2 * Real.logb 2 r
        + Real.logb 2 (1 + D) := by
    rw [Real.logb_mul
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.ne')) h1D.ne',
      Real.logb_mul (by norm_num) (pow_ne_zero 2 hr.ne'), Real.logb_pow]
    push_cast
    ring
  rw [hsplit]
  have h8 := logb2_eightMillion_le23_277
  linarith

/-- **Per-step loss `≤ 285·(d0+2)²`** (assignment (1) audit): under
the `^4` budget `((Dpar:ℝ)+2)^4 ≤ 525^4·(d0+2)^8`
(Sub344 `budget_fit274` / Sub355 `Dpar_le_of_pow4_le276`:
`Dpar ≤ 525·(d0+2)²`) and the explicit log inputs
`logb₂r ≤ (d0+2)²`, `logb₂(1+D) ≤ (d0+2)²`. Coefficient:
`Dpar/2 ≤ 262.5·X²`, `9 ≤ 2.25·X²`, `23 ≤ 5.75·X²`, Den logs `≤ 3·X²`;
total `≤ 273.5·X² ≤ 285·X²` (`X = d0+2 ≥ 2`). -/
theorem rhoLog_step_le277 {ρ ρ' r D d0 : ℝ} {Dpar : ℕ}
    (hd0 : 0 ≤ d0)
    (hDparpow4 : ((Dpar : ℝ) + 2) ^ 4 ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hrlog : Real.logb 2 r ≤ (d0 + 2) ^ 2)
    (hDlog : Real.logb 2 (1 + D) ≤ (d0 + 2) ^ 2)
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hr : 0 < r) (hD : 0 ≤ D)
    (hfloor : ρ * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ Dpar) / 512)
        / (8000000 * r ^ 2 * (1 + D)) ≤ ρ') :
    Real.logb 2 (1 / ρ') ≤ Real.logb 2 (1 / ρ) + 285 * (d0 + 2) ^ 2 := by
  have hexplicit := rhoLog_succ_le_of_floor277 hρ hρ' hr hD hfloor
  have hDparle := Dpar_le_of_pow4_le276 hd0 hDparpow4
  have hDen := logb2_Den277 hr hD
  have hX2ge4 : (4 : ℝ) ≤ (d0 + 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ d0 + 2 by linarith) 2
    norm_num at h1
    exact h1
  linarith [hexplicit, hDparle, hDen, hrlog, hDlog, hX2ge4]

/-- **Per-step sequence form**: the uniform floor at every step
(Sub330 `rho'_floor_uniform271` shape, `ν₀ⱼ = √(2^{-Dparⱼ})/512 ≤ νⱼ`
from `exists_params271`) gives the abstract per-step log inequality. -/
theorem rhoStep_seq277 {ρseq rseq Dseq : ℕ → ℝ} {Dparseq : ℕ → ℕ} {d0 : ℝ}
    (hd0 : 0 ≤ d0)
    (hρpos : ∀ j, 0 < ρseq j) (hrpos : ∀ j, 0 < rseq j)
    (hDnn : ∀ j, 0 ≤ Dseq j)
    (hDparpow4 : ∀ j, ((Dparseq j : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hrlog : ∀ j, Real.logb 2 (rseq j) ≤ (d0 + 2) ^ 2)
    (hDlog : ∀ j, Real.logb 2 (1 + Dseq j) ≤ (d0 + 2) ^ 2)
    (hfloor : ∀ j, ρseq j
        * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ (Dparseq j)) / 512)
        / (8000000 * (rseq j) ^ 2 * (1 + Dseq j)) ≤ ρseq (j + 1)) :
    ∀ j, Real.logb 2 (1 / ρseq (j + 1))
      ≤ Real.logb 2 (1 / ρseq j) + 285 * (d0 + 2) ^ 2 :=
  fun j => rhoLog_step_le277 hd0 (hDparpow4 j) (hrlog j) (hDlog j)
    (hρpos j) (hρpos (j + 1)) (hrpos j) (hDnn j) (hfloor j)

/-- **The ρ-floor invariant** (induction on `j`, abstract `ρ`
sequence): `logb₂(1/ρ_j) ≤ logb₂(1/ρ_0) + j·285·(d0+2)²`. In
particular `logb₂(1/ρ) ≤ (d0+2)²` is not preserved: each step may
lose `≈262.5·(d0+2)²` (the `Dpar/2` term alone). -/
theorem rhoLog_invariant277 {ρseq : ℕ → ℝ} {d0 : ℝ}
    (hstep : ∀ j, Real.logb 2 (1 / ρseq (j + 1))
      ≤ Real.logb 2 (1 / ρseq j) + 285 * (d0 + 2) ^ 2) :
    ∀ j, Real.logb 2 (1 / ρseq j)
      ≤ Real.logb 2 (1 / ρseq 0) + (j : ℝ) * (285 * (d0 + 2) ^ 2) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      have h := hstep j
      push_cast
      linarith [ih, h]

/-- Step count (Sub335 `steps_bound272` verbatim form):
`n·log(1+1/1024) ≤ D·log2 → n ≤ Cstep265·D` at `D = d0+2`. -/
theorem steps277 {n : ℕ} {d0 : ℝ}
    (h : (n : ℝ) * Real.log (1 + 1 / 1024) ≤ (d0 + 2) * Real.log 2) :
    (n : ℝ) ≤ Cstep265 * (d0 + 2) :=
  steps_bound272 h

/-- **Invariant at `j ≤ n`**, with the initial-radius hypothesis
`hρ0 : logb₂(1/ρ_0) ≤ C_ρ·(d0+2)³` kept explicit (the remaining
input; see report §hρ0 for where the assembly must supply it):
`logb₂(1/ρ_j) ≤ C_ρ·(d0+2)³ + 285·Cstep265·(d0+2)³`. -/
theorem rhoLog_le_of_steps277 {ρseq : ℕ → ℝ} {Cρ d0 : ℝ} {n : ℕ}
    (hd0 : 0 ≤ d0)
    (hstep : ∀ j, Real.logb 2 (1 / ρseq (j + 1))
      ≤ Real.logb 2 (1 / ρseq j) + 285 * (d0 + 2) ^ 2)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hρ0 : Real.logb 2 (1 / ρseq 0) ≤ Cρ * (d0 + 2) ^ 3)
    {j : ℕ} (hj : j ≤ n) :
    Real.logb 2 (1 / ρseq j)
      ≤ Cρ * (d0 + 2) ^ 3 + 285 * Cstep265 * (d0 + 2) ^ 3 := by
  have hinv := rhoLog_invariant277 hstep j
  have hjR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  have hcoefnn : (0 : ℝ) ≤ 285 * (d0 + 2) ^ 2 := by positivity
  calc Real.logb 2 (1 / ρseq j)
      ≤ Real.logb 2 (1 / ρseq 0) + (n : ℝ) * (285 * (d0 + 2) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hjR hcoefnn
        linarith [hinv, hmul]
    _ ≤ Cρ * (d0 + 2) ^ 3 + (Cstep265 * (d0 + 2)) * (285 * (d0 + 2) ^ 2) :=
        add_le_add hρ0 (mul_le_mul_of_nonneg_right hn hcoefnn)
    _ = Cρ * (d0 + 2) ^ 3 + 285 * Cstep265 * (d0 + 2) ^ 3 := by ring

/-! ## §2. Repaired hlog from the invariant -/

/-- Supply lemma for the per-step log input `logb₂r ≤ (d0+2)²`:
`r ≤ Rbound270 K63 (d0+2)` (Sub352:147-148, body
`(1+Cstep265·K63)·(d0+2)^9` = Sub335 `Rmax272`, Sub352
`Rbound275_eq_Rmax272`) and the explicit threshold
`Lb272 K63 ≤ d0+2` give `logb₂r ≤ Lb272·(d0+2) ≤ (d0+2)²`
(Sub335 `logb2_Rmax272_le`). -/
theorem logb_le_Xsq_of_Rbound270_277 {r d0 : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hrpos : 0 < r)
    (hrbound : r ≤ Erdos787Analytic.Sub352Capstone3.Rbound270 K63 (d0 + 2))
    (hLb : Lb272 K63 ≤ d0 + 2) :
    Real.logb 2 r ≤ (d0 + 2) ^ 2 := by
  rw [Erdos787Analytic.Sub352Capstone3.Rbound275_eq_Rmax272] at hrbound
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have h1 : Real.logb 2 r ≤ Real.logb 2 (Rmax272 K63 (d0 + 2)) :=
    logb2_mono265 hrpos hrbound
  have h2 := logb2_Rmax272_le K63 hD1
  have h3 : Lb272 K63 * (d0 + 2) ≤ (d0 + 2) * (d0 + 2) :=
    mul_le_mul_of_nonneg_right hLb (by linarith)
  have heq : (d0 + 2) * (d0 + 2) = (d0 + 2) ^ 2 := by ring
  linarith [h1, h2, h3, heq.le]

/-- `logb₂(2πR/ρ) = logb₂(2πR) + logb₂(1/ρ)`. -/
theorem logb_twoPi_div277 {Rr ρ : ℝ} (hR : 0 < Rr) (hρ : 0 < ρ) :
    Real.logb 2 (2 * Real.pi * Rr / ρ)
      = Real.logb 2 (2 * Real.pi * Rr) + Real.logb 2 (1 / ρ) := by
  have h2piR : (2 * Real.pi * Rr) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hR.ne'
  rw [Real.logb_div h2piR hρ.ne', one_div, Real.logb_inv, sub_eq_add_neg]

/-- `logb₂(2π) ≤ 3` since `2π ≤ 8 = 2³` (`Real.pi_lt_four`). -/
theorem logb2_twoPi_le3_277 : Real.logb 2 (2 * Real.pi) ≤ 3 := by
  have hpi : 2 * Real.pi ≤ (2 : ℝ) ^ 3 := by
    have h := Real.pi_lt_four.le
    norm_num
    linarith
  calc Real.logb 2 (2 * Real.pi)
      ≤ Real.logb 2 ((2 : ℝ) ^ 3) :=
        Real.logb_le_logb_of_le (by norm_num)
          (mul_pos (by norm_num) Real.pi_pos) hpi
    _ = 3 := by
        rw [Real.logb_pow,
          Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
        norm_num

/-- **`logb₂(2πR)` audit**: `R ≤ Rmax272 K63 (d0+2)` gives
`logb₂(2πR) ≤ (Lb272 K63 + 1)·(d0+2)³` (Sub335
`logb2_Rmax272_le`: `logb₂R ≤ Lb272·(d0+2)`; `3 ≤ (d0+2)³`,
`(d0+2) ≤ (d0+2)³`). No `d0` threshold beyond `0 ≤ d0`. -/
theorem logb_twoPi_R_le277 {Rr d0 : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hRpos : 0 < Rr)
    (hRbound : Rr ≤ Rmax272 K63 (d0 + 2)) :
    Real.logb 2 (2 * Real.pi * Rr) ≤ (Lb272 K63 + 1) * (d0 + 2) ^ 3 := by
  have hD1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hlogR : Real.logb 2 Rr ≤ Lb272 K63 * (d0 + 2) :=
    le_trans (logb2_mono265 hRpos hRbound) (logb2_Rmax272_le K63 hD1)
  have hsplit : Real.logb 2 (2 * Real.pi * Rr)
      = Real.logb 2 (2 * Real.pi) + Real.logb 2 Rr :=
    Real.logb_mul (mul_ne_zero (by norm_num) Real.pi_pos.ne') hRpos.ne'
  have hLbnn : (0 : ℝ) ≤ Lb272 K63 := Lb272_nonneg K63
  have hXleX3 : d0 + 2 ≤ (d0 + 2) ^ 3 := by
    calc d0 + 2 = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
  have hX3ge3 : (3 : ℝ) ≤ (d0 + 2) ^ 3 := by
    have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show (2 : ℝ) ≤ d0 + 2 by linarith) 3
    norm_num at h1
    linarith
  have hLbX : Lb272 K63 * (d0 + 2) ≤ Lb272 K63 * (d0 + 2) ^ 3 :=
    mul_le_mul_of_nonneg_left hXleX3 hLbnn
  have h2pi := logb2_twoPi_le3_277
  calc Real.logb 2 (2 * Real.pi * Rr)
      = Real.logb 2 (2 * Real.pi) + Real.logb 2 Rr := hsplit
    _ ≤ (d0 + 2) ^ 3 + Lb272 K63 * (d0 + 2) ^ 3 := by linarith
    _ = (Lb272 K63 + 1) * (d0 + 2) ^ 3 := by ring

/-- **Repaired hlog at a step**: invariant bound on `logb₂(1/ρ_j)`
plus `R ≤ Rbound270` gives
`logb₂(2πR/ρ_j) ≤ Chlog277 C_ρ K63 · (d0+2)³`. -/
theorem hlog277_of_invariant {ρj Rr Cρ d0 : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hRpos : 0 < Rr) (hρpos : 0 < ρj)
    (hRbound : Rr ≤ Rmax272 K63 (d0 + 2))
    (hinvbound : Real.logb 2 (1 / ρj)
      ≤ Cρ * (d0 + 2) ^ 3 + 285 * Cstep265 * (d0 + 2) ^ 3) :
    Real.logb 2 (2 * Real.pi * Rr / ρj)
      ≤ Chlog277 Cρ K63 * (d0 + 2) ^ 3 := by
  have h1 := logb_twoPi_R_le277 hd0 hRpos hRbound
  rw [logb_twoPi_div277 hRpos hρpos]
  unfold Chlog277
  calc Real.logb 2 (2 * Real.pi * Rr) + Real.logb 2 (1 / ρj)
      ≤ (Lb272 K63 + 1) * (d0 + 2) ^ 3
        + (Cρ * (d0 + 2) ^ 3 + 285 * Cstep265 * (d0 + 2) ^ 3) :=
        add_le_add h1 hinvbound
    _ = (Cρ + 285 * Cstep265 + (Lb272 K63 + 1)) * (d0 + 2) ^ 3 := by ring

/-! ## §3. `sbound` consumption at the repaired hlog (degree `^11`) -/

/-- **Exponent domination at hlog `≤ Chlog·(d0+2)³`** (Sub355
`exponent_domination276` with `^2 → ^3`, hence `^10 → ^11`):
`R·logb₂(4πR/ρ') ≤ C10·(d0+2)^11 + Cd2·(d0+2)³·(r'+1)
+ Cr·(r'+1)·logb₂(r'+1)` under `(Chlog+1)·K63 ≤ C10`,
`Chlog+1 ≤ Cd2`, `R ≤ (r'+1) + K63·(d0+2)^8`. -/
theorem exponent_domination277 {C10 Cd2 Cr Chlog d0 ρ' : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hd0 : 0 ≤ d0) (hChlog : 0 ≤ Chlog)
    (hC10 : (Chlog + 1) * (K63 : ℝ) ≤ C10) (hCd2 : Chlog + 1 ≤ Cd2)
    (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hρ' : 0 < ρ') (hRpos : 0 < R)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ Chlog * (d0 + 2) ^ 3) :
    (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ C10 * (d0 + 2) ^ 11 + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
  classical
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have hX3nn : (0 : ℝ) ≤ (d0 + 2) ^ 3 := by positivity
  have hX3ge1 : (1 : ℝ) ≤ (d0 + 2) ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) ≤ d0 + 2 by linarith) 3
    simpa using h
  have hseg : Chlog * (d0 + 2) ^ 3 + 1 ≤ (Chlog + 1) * (d0 + 2) ^ 3 := by
    linarith [hX3ge1]
  have hlog4 : Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ Chlog * (d0 + 2) ^ 3 + 1 := by
    rw [Erdos787Analytic.Sub323H77Weak.logb2_fourPi_eq270 hρ' hRpos]
    linarith [hlog]
  have hterm3 : (0 : ℝ)
      ≤ Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
    apply mul_nonneg (mul_nonneg hCr (by positivity))
    exact Real.logb_nonneg (by norm_num)
      (by have hnn := Nat.cast_nonneg (α := ℝ) r'; linarith)
  have hA1 : Chlog * (d0 + 2) ^ 3 + 1 ≤ Cd2 * (d0 + 2) ^ 3 :=
    le_trans hseg (mul_le_mul_of_nonneg_right hCd2 hX3nn)
  have hA : ((r' : ℝ) + 1) * (Chlog * (d0 + 2) ^ 3 + 1)
      ≤ Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1) := by
    calc ((r' : ℝ) + 1) * (Chlog * (d0 + 2) ^ 3 + 1)
        ≤ ((r' : ℝ) + 1) * (Cd2 * (d0 + 2) ^ 3) :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1) := by ring
  have hpow11 : (d0 + 2) ^ 8 * (d0 + 2) ^ 3 = (d0 + 2) ^ 11 := by
    rw [← pow_add]
  have hB : ((K63 : ℝ) * (d0 + 2) ^ 8) * (Chlog * (d0 + 2) ^ 3 + 1)
      ≤ C10 * (d0 + 2) ^ 11 := by
    calc ((K63 : ℝ) * (d0 + 2) ^ 8) * (Chlog * (d0 + 2) ^ 3 + 1)
        ≤ ((K63 : ℝ) * (d0 + 2) ^ 8) * ((Chlog + 1) * (d0 + 2) ^ 3) :=
          mul_le_mul_of_nonneg_left hseg (by positivity)
      _ = ((Chlog + 1) * (K63 : ℝ)) * ((d0 + 2) ^ 8 * (d0 + 2) ^ 3) := by ring
      _ = ((Chlog + 1) * (K63 : ℝ)) * (d0 + 2) ^ 11 := by rw [hpow11]
      _ ≤ C10 * (d0 + 2) ^ 11 :=
          mul_le_mul_of_nonneg_right hC10 (by positivity)
  calc (R : ℝ) * Real.logb 2 (4 * Real.pi * (R : ℝ) / ρ')
      ≤ (R : ℝ) * (Chlog * (d0 + 2) ^ 3 + 1) :=
        mul_le_mul_of_nonneg_left hlog4 hRnn
    _ ≤ (((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
          * (Chlog * (d0 + 2) ^ 3 + 1) :=
        mul_le_mul_of_nonneg_right hR (by
          have hnn : (0 : ℝ) ≤ Chlog * (d0 + 2) ^ 3 :=
            mul_nonneg hChlog hX3nn
          linarith)
    _ = ((r' : ℝ) + 1) * (Chlog * (d0 + 2) ^ 3 + 1)
        + ((K63 : ℝ) * (d0 + 2) ^ 8) * (Chlog * (d0 + 2) ^ 3 + 1) := by ring
    _ ≤ Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1) + C10 * (d0 + 2) ^ 11 :=
        add_le_add hA hB
    _ ≤ C10 * (d0 + 2) ^ 11 + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1) := by
        linarith [hterm3]

/-- **`sbound_le_of_hlog277`**: the record `sbound` at the repaired
hlog, in the amended exponent form (Sub323
`record_sbound_le4π270` composed with `exponent_domination277`):
`N·2^{-(C10·(d0+2)^11 + Cd2·(d0+2)³·(r'+1) + …)}
≤ (ρ'/(4πR))^R·N`. -/
theorem sbound_le_of_hlog277 {C10 Cd2 Cr Chlog d0 ρ' N : ℝ}
    {K63 : ℕ} {r' R : ℕ}
    (hρ' : 0 < ρ') (hRpos : 0 < R) (hN : 0 ≤ N) (hd0 : 0 ≤ d0)
    (hChlog : 0 ≤ Chlog)
    (hC10 : (Chlog + 1) * (K63 : ℝ) ≤ C10) (hCd2 : Chlog + 1 ≤ Cd2)
    (hCr : 0 ≤ Cr)
    (hR : (R : ℝ) ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hlog : Real.logb 2 (2 * Real.pi * (R : ℝ) / ρ')
      ≤ Chlog * (d0 + 2) ^ 3) :
    N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 11
        + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
        + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
      ≤ (ρ' / (4 * Real.pi * (R : ℝ))) ^ R * N :=
  Erdos787Analytic.Sub323H77Weak.record_sbound_le4π270 hρ' hRpos hN
    (exponent_domination277 hd0 hChlog hC10 hCd2 hCr hR hρ' hRpos hlog)

/-- Enlarged `sbound` constants at the repaired hlog are available
from any record (Sub316 `exists_kmInputs268_ge268` at
`L = max ((Chlog+1)·K63) (Chlog+1)`): `KmInputs268` with
`(Chlog+1)·K63 ≤ C10'`, `Chlog+1 ≤ Cd2'`, `0 ≤ Cr'`. -/
theorem exists_sbound_constants277
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ} {Chlog : ℝ}
    (h : KmInputs265 K63 Cprog Csize C10 Cd2 Cr Css)
    (_hChlog : 0 ≤ Chlog) :
    ∃ C10' Cd2' Cr' : ℝ,
      KmInputs268 K63 Cprog Csize C10' Cd2' Cr' Css
        ∧ (Chlog + 1) * (K63 : ℝ) ≤ C10' ∧ Chlog + 1 ≤ Cd2' ∧ 0 ≤ Cr' := by
  obtain ⟨C10', Cd2', Cr', hkm, _h1, hC10ge, _h2, hCd2ge, hCrge1, _h3⟩ :=
    exists_kmInputs268_ge268 h (max ((Chlog + 1) * (K63 : ℝ)) (Chlog + 1))
  exact ⟨C10', Cd2', Cr', hkm, le_trans (le_max_left _ _) hC10ge,
    le_trans (le_max_right _ _) hCd2ge, by linarith [hCrge1]⟩

/-! ## §4. Assembly: `hlog277_discharge` -/

/-- **`hlog277_discharge`**: stage-1 initial radius hypothesis
`hρ0 : logb₂(1/ρ_0) ≤ C_ρ·(d0+2)³` (the one remaining input, see
report) + the abstract floor chain (Sub330 uniform floors at every
step, `^4` `Dpar` budgets, per-step log inputs `logb₂rⱼ,
logb₂(1+Dⱼ) ≤ (d0+2)²`, step bound `n ≤ Cstep265·(d0+2)`) ⟹ for
every `j ≤ n`: the repaired hlog
`logb₂(2πR_j/ρ_j) ≤ Chlog277 C_ρ K63 · (d0+2)³`, the exponent
domination at degree `^11`, and the record `sbound` in the amended
form. `R_j ≤ Rbound270 K63 (d0+2)` is Sub352's terminal rank bound
(body `(1+Cstep265·K63)·(d0+2)^9`); the rank clause
`R_j ≤ (r'+1) + K63·(d0+2)^8` is the Sub323/Sub355 consumption form. -/
theorem hlog277_discharge {K63 : ℕ} {Cρ C10 Cd2 Cr N d0 : ℝ} {r' n : ℕ}
    {ρseq rseq Dseq : ℕ → ℝ} {Dparseq : ℕ → ℕ} {Rseq : ℕ → ℕ}
    (hd0 : 0 ≤ d0) (hCρ : 0 ≤ Cρ) (hN : 0 ≤ N)
    (hρ0 : Real.logb 2 (1 / ρseq 0) ≤ Cρ * (d0 + 2) ^ 3)
    (hρpos : ∀ j, 0 < ρseq j)
    (hfloor : ∀ j, ρseq j
        * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ (Dparseq j)) / 512)
        / (8000000 * (rseq j) ^ 2 * (1 + Dseq j)) ≤ ρseq (j + 1))
    (hrpos : ∀ j, 0 < rseq j) (hDnn : ∀ j, 0 ≤ Dseq j)
    (hDparpow4 : ∀ j, ((Dparseq j : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8)
    (hrlog : ∀ j, Real.logb 2 (rseq j) ≤ (d0 + 2) ^ 2)
    (hDlog : ∀ j, Real.logb 2 (1 + Dseq j) ≤ (d0 + 2) ^ 2)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hRpos : ∀ j, 0 < Rseq j)
    (hRmax : ∀ j, (Rseq j : ℝ)
      ≤ Erdos787Analytic.Sub352Capstone3.Rbound270 K63 (d0 + 2))
    (hRrank : ∀ j, (Rseq j : ℝ)
      ≤ ((r' : ℝ) + 1) + (K63 : ℝ) * (d0 + 2) ^ 8)
    (hC10 : (Chlog277 Cρ K63 + 1) * (K63 : ℝ) ≤ C10)
    (hCd2 : Chlog277 Cρ K63 + 1 ≤ Cd2) (hCr : 0 ≤ Cr) :
    ∀ j ≤ n,
      Real.logb 2 (2 * Real.pi * (Rseq j : ℝ) / ρseq j)
        ≤ Chlog277 Cρ K63 * (d0 + 2) ^ 3
      ∧ (Rseq j : ℝ) * Real.logb 2 (4 * Real.pi * (Rseq j : ℝ) / ρseq j)
        ≤ C10 * (d0 + 2) ^ 11 + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)
      ∧ N * (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 11
          + Cd2 * (d0 + 2) ^ 3 * ((r' : ℝ) + 1)
          + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
        ≤ (ρseq j / (4 * Real.pi * (Rseq j : ℝ))) ^ (Rseq j) * N := by
  intro j hj
  have hstep := rhoStep_seq277 hd0 hρpos hrpos hDnn hDparpow4 hrlog hDlog
    hfloor
  have hinvbound := rhoLog_le_of_steps277 hd0 hstep hn hρ0 hj
  have hRjposR : (0 : ℝ) < (Rseq j : ℝ) := by
    exact_mod_cast hRpos j
  have hRjmax : (Rseq j : ℝ) ≤ Rmax272 K63 (d0 + 2) := by
    have h := hRmax j
    rwa [Erdos787Analytic.Sub352Capstone3.Rbound275_eq_Rmax272] at h
  have hlog := hlog277_of_invariant hd0 hRjposR (hρpos j) hRjmax hinvbound
  have hexp := exponent_domination277 hd0 (Chlog277_nonneg277 hCρ K63)
    hC10 hCd2 hCr (hRrank j) (hρpos j) (hRpos j) hlog
  have hsb := Erdos787Analytic.Sub323H77Weak.record_sbound_le4π270
    (hρpos j) (hRpos j) hN hexp
  exact ⟨hlog, hexp, hsb⟩

end Erdos787Analytic.Sub356HlogInv

-- Upstream evidence checks (verbatim shapes consumed above).
#check @Erdos787Analytic.Sub355DblEta2.hlog_of_floor_explicit276
#check @Erdos787Analytic.Sub355DblEta2.hlog_le_of_floor276
#check @Erdos787Analytic.Sub355DblEta2.exponent_domination276
#check @Erdos787Analytic.Sub355DblEta2.pof_clause276
#check @Erdos787Analytic.Sub355DblEta2.Dpar_le_of_pow4_le276
#check @Erdos787Analytic.Sub355DblEta2.logb2_sqrt_div512_276
#check @Erdos787Analytic.Sub330M1aResid.rho'_floor_uniform271
#check @Erdos787Analytic.Sub330M1aResid.exists_params271
#check @Erdos787Analytic.Sub323H77Weak.record_sbound_le4π270
#check @Erdos787Analytic.Sub323H77Weak.exponent_domination4π270
#check @Erdos787Analytic.Sub323H77Weak.sbound_le_of_exponent_domination4π270
#check @Erdos787Analytic.Sub316B3.stage3_core268
#check @Erdos787Analytic.Sub316B3.sbound_le_of_exponent_domination268
#check @Erdos787Analytic.Sub316B3.exists_kmInputs268_ge268
#check @Erdos787Analytic.Sub335Exponent.steps_bound272
#check @Erdos787Analytic.Sub335Exponent.logb2_Rmax272_le
#check @Erdos787Analytic.Sub352Capstone3.Rbound270
#check @Erdos787Analytic.Sub352Capstone3.Rbound275_eq_Rmax272

#print axioms Erdos787Analytic.Sub356HlogInv.rhoLog_succ_le_of_floor277
#print axioms Erdos787Analytic.Sub356HlogInv.rhoLog_step_le277
#print axioms Erdos787Analytic.Sub356HlogInv.rhoLog_invariant277
#print axioms Erdos787Analytic.Sub356HlogInv.rhoLog_le_of_steps277
#print axioms Erdos787Analytic.Sub356HlogInv.logb_le_Xsq_of_Rbound270_277
#print axioms Erdos787Analytic.Sub356HlogInv.logb_twoPi_R_le277
#print axioms Erdos787Analytic.Sub356HlogInv.hlog277_of_invariant
#print axioms Erdos787Analytic.Sub356HlogInv.exponent_domination277
#print axioms Erdos787Analytic.Sub356HlogInv.sbound_le_of_hlog277
#print axioms Erdos787Analytic.Sub356HlogInv.exists_sbound_constants277
#print axioms Erdos787Analytic.Sub356HlogInv.hlog277_discharge
