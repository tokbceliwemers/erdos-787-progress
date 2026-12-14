import Erdos787Analytic.Sub341D12
import Erdos787Analytic.Sub338PrimeStrong
import Erdos787Analytic.Sub335Exponent
import Erdos787Analytic.Sub342Capstone2

/-!
# Sub274: unconditional `D^12` accounting at the Sub338 strong threshold

Scratch only: `C:\Temp\opencode\sub274_d12uncond.lean` (+ report
`C:\Temp\opencode\sub274_d12uncond.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub274_d12uncond.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Instantiation chain (verbatim audit)

* Sub335 `final_arith271_strong12` (Sub335Exponent.lean:918-928) has
  hypothesis `hTboundS : ∀ r, Real.log (T271 r) ≤ C_T * Real.log (r+2)`
  about Sub331's **fixed** `T271 r = ∑_{k≤r} (X0fam271 k + 1)`, and
  conclusion `totalLossS272 K63 C_T d0 ≤ CtotalS272 K63 C_T * (d0+2)^12`.
  Its proof does not use `hTboundS` (`totalLossS272` is a `T`-independent
  UB expression); the hypothesis only *justifies* the UBs for the actual
  `Cp271 r (T271 r)`. Hence it cannot be instantiated at a different
  threshold in Lean. Sub341 `final_arith272_gen`/`kmExponent12_272_gen`
  reprove the same arithmetic for an arbitrary `Tfun` and supply the
  per-rank justification (`cp271T_le_cpUBS272_gen273_at`); this file
  instantiates those at `Tfun := T271Strong273` (Sub338), `C_T := 40`.
* Sub338 `log_T271Strong273_le273` (Sub338PrimeStrong.lean:400-401):
  `∀ r, Real.log (T271Strong273 r) ≤ 40 * Real.log (r+2)` — for **all**
  `r`, no `+const`, no `r ≥ 2` restriction. So it satisfies Sub341's
  `_gen` hypothesis form (`∀ r`) verbatim with `C_T = 40`, and a fortiori
  the `∀ r ≥ 2` form. No constant adaptation is needed.
* Sub331 `Cp271 r T = Cp810 (1/512) + 2·log₂(1024·r·T) + 1` (likewise
  `Cs271`, once the log term). `Cp271S274 r := Cp271 r (T271Strong273 r)`
  below. Monotonicity in `T` is Sub341 `Cp271_mono273`/`Cs271_mono273`;
  this file proves both conditional comparisons against the old `T271`
  and records that **neither hypothesis is available**: no lemma in the
  tree compares `X0S273`/`T271Strong273` with `X0fam271`/`T271`
  (`X0fam271_spec` is upward-closed: `≥128` + supply). The strong route
  therefore *replaces* the threshold (partition, prime supply via
  Sub338 `X0S273_spec273`, rank-1 interface) instead of comparing.
* Sub331 `hProp810_v3` takes `Reduced810Form270`/`hSmooth270`/
  `hAlign270`/`hRank1` (old-`T271` rank-1) — **not** domination
  hypotheses; `hProp810_v3_of_le271` adds `∀ r, Cp271 r (T271 r) ≤ CpR`
  (unsatisfiable, Sub335 §7). The strong analogue below
  (`hProp810_strong274`) is Sub342 `hProp810_272`'s proof with
  `T271 r ↦ T271Strong273 r` throughout (the proof is already generic
  in the threshold argument except for `ns_le_of_small271`,
  `one_le_1024_mul_T271`, `X0fam271_spec`/`X0fam271_le_T271`, replaced
  here by `_gen274`/`_274` lemmas + Sub338's spec), modulo the same
  `Reduced810Form272` and the restated `Rank1FormStrong274`.
  `hProp810_v3_of_le271_strong274` then applies Sub313 `outcome_mono`
  at the instance rank — the exact consumption form needed by a
  patched `step270`, with `Cprog/Csize` replaced by the
  `d0`-dependent `Cprog274`/`Csize274`.
* Explicit constants at `C_T = 40` (Sub335, verbatim):
  `CpCoefS272 K63 40 = 49 + 2·Lb272 K63 + (80/log 2)·(Acoef272 K63 + 11)`,
  `CsCoefS272 K63 40 = 44 + 24/log 2 + Lb272 K63 + (40/log 2)·(Acoef272 K63 + 11)`,
  `CtotalS272 K63 40 = CpCoefS272·Acoef·Lb + 2·Cstep265·CsCoefS272·Acoef·Lb + 2`,
  `Acoef272 K63 = 1 + Cstep265·K63`, `Lb272 K63 = (Acoef272 K63 + 9)/log 2`,
  `Rmax272 K63 D = Acoef272 K63 · D^9 = Rbound270 K63 D` (proved below).
  Deliverable: `∃ C, ∀ d0 ≥ 0, totalLossS272 K63 40 d0 ≤ C·(d0+2)^12 ∧`
  per-rank `Cp271S274 r ≤ CpCoefS272 K63 40·(d0+2)` (resp. `Cs`) for
  `1 ≤ r ≤ Rbound270 K63 (d0+2)`, with `C = CtotalS272 K63 40`.
* Sub342 patch (§4): `KmInputs274` clones `KmInputs272` with
  `hCpDom270`/`hCsDom270` deleted and replaced by the single field
  `hTboundS270 : ∀ r ≥ 2, log (T271Strong273 r) ≤ 40·log (r+2)`
  (discharged by Sub338: `hTboundS270_discharged274`), and
  `hRank1Form272` restated at the strong threshold
  (`Rank1FormStrong274`). Fixed `Cprog`/`Csize` cannot dominate the
  strong constants for all `d0` (`Cp271S274_unbounded274`), so a
  patched `step270` must use `Cprog274`/`Csize274 (d0)`; its proof
  skeleton is otherwise unchanged, and final arithmetic consumes
  `CtotalS272 K63 40` in place of the `Cprog`-term of `C0total270`.
  Re-running `step270`/`final_arith270` with the `d0`-dependent
  constants is **not** done here (see report).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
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
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub308Mink2
open Erdos787Analytic.Sub307Prop810
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub318Ss51Forall
open Erdos787Analytic.Sub326DblEta
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub324PrimeSmall
open Erdos787Analytic.Sub315SmoothAlign
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub319SuccMinC
open Erdos787Analytic.Sub323H77Weak
open Erdos787Analytic.Sub304Ex73Exact
open Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub334IiivFix
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub337PrimeEff
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong
open Erdos787Analytic.Sub342Capstone2

namespace Erdos787Analytic.Sub343D12Uncond

/-! ## §1. Strong constants, threshold alignment, monotonicity -/

/-- Enlarged progression constant at Sub338's strong threshold:
`Cp271 r (T271Strong273 r)`. -/
noncomputable def Cp271S274 (r : ℕ) : ℝ := Cp271 r (T271Strong273 r)

/-- Enlarged size constant at Sub338's strong threshold. -/
noncomputable def Cs271S274 (r : ℕ) : ℝ := Cs271 r (T271Strong273 r)

/-- **(1) Alignment**: Sub338's bound is exactly Sub341's `_gen`
hypothesis form (`∀ r`, no `r ≥ 2`, no additive constant) at
`Tfun := T271Strong273`, `C_T := 40`. -/
theorem hTboundS274_all :
    ∀ r : ℕ, Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2) :=
  fun r => log_T271Strong273_le273 r

/-- The `∀ r ≥ 2` form assigned for the patched record field. -/
theorem hTboundS274_ge_two :
    ∀ r : ℕ, 2 ≤ r → Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2) :=
  fun r _ => log_T271Strong273_le273 r

/-- `X0S273 k ≤ T271Strong273 r` for `k ≤ r` (single term of a
nonnegative sum); replaces Sub331 `X0fam271_le_T271`. -/
theorem X0S273_le_T271Strong273_274 {k r : ℕ} (hk : k ≤ r) :
    X0S273 k ≤ T271Strong273 r := by
  have hterms : ∀ i ∈ Finset.range (r + 1), (0 : ℝ) ≤ X0S273 i + 1 := by
    intro i _
    have h := X0S273_pos273 i
    linarith
  have h := Finset.single_le_sum hterms
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  unfold T271Strong273
  linarith [h]

/-- `T271Strong273 r ≥ 16385·(r+1)` (each term `X0S273 k + 1 ≥ 16385`). -/
theorem T271Strong273_ge_16385_mul274 (r : ℕ) :
    16385 * ((r : ℝ) + 1) ≤ T271Strong273 r := by
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (16385 : ℝ) ≤ X0S273 k + 1 := by
    intro k _
    have h := X0S273_ge_16384273 k
    linarith
  calc 16385 * ((r : ℝ) + 1) = ∑ _k ∈ Finset.range (r + 1), (16385 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ k ∈ Finset.range (r + 1), (X0S273 k + 1) :=
        Finset.sum_le_sum hterm
    _ = T271Strong273 r := rfl

theorem T271Strong273_ge_128_274 (r : ℕ) : (128 : ℝ) ≤ T271Strong273 r := by
  have h := T271Strong273_ge_16385_mul274 r
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  calc (128 : ℝ) ≤ 16385 * 1 := by norm_num
    _ ≤ 16385 * ((r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ ≤ T271Strong273 r := h

/-- Generic `1 ≤ 1024·r·T271Strong273 r` (analogue of Sub331
`one_le_1024_mul_T271`). -/
theorem one_le_1024_mul_T271Strong274 {r : ℕ} (hr : 0 < r) :
    (1 : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r := by
  have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h := mul_le_mul h1r (T271Strong273_ge_128_274 r) (by norm_num) (by norm_num)
  nlinarith [h]

/-- Generic small-coordinate side bound (analogue of Sub331
`ns_le_of_small271`, for an arbitrary threshold value `T`). -/
theorem ns_le_of_small_gen274 {r : ℕ} {T : ℝ} {Ns : Fin r → ℕ} {i : Fin r}
    (hr : 0 < r) (h : delta269 r * (Ns i : ℝ) < T) :
    (Ns i : ℝ) ≤ 1024 * (r : ℝ) * T := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  unfold delta269 at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
    at h
  nlinarith [h]

/-- Conditional alignment, strong ≤ old: **if** `T271Strong273 r ≤ T271 r`
then the strong progression constant is dominated by the old one.
The hypothesis is not available in-tree (no comparison lemma exists);
see report. -/
theorem Cp271S274_le_Cp271_old_of_le274 {r : ℕ} (hr1 : 1 ≤ r)
    (hle : T271Strong273 r ≤ T271 r) :
    Cp271S274 r ≤ Cp271 r (T271 r) :=
  Erdos787Analytic.Sub341D12.Cp271_mono273 hr1 (T271Strong273_pos273 r) hle

/-- Conditional alignment, old ≤ strong (reverse direction). -/
theorem Cp271_old_le_Cp271S274_of_le274 {r : ℕ} (hr1 : 1 ≤ r)
    (hle : T271 r ≤ T271Strong273 r) :
    Cp271 r (T271 r) ≤ Cp271S274 r :=
  Erdos787Analytic.Sub341D12.Cp271_mono273 hr1
    (lt_of_lt_of_le (by norm_num) (T271_ge_128 r)) hle

theorem Cs271S274_le_Cs271_old_of_le274 {r : ℕ} (hr1 : 1 ≤ r)
    (hle : T271Strong273 r ≤ T271 r) :
    Cs271S274 r ≤ Cs271 r (T271 r) :=
  Erdos787Analytic.Sub341D12.Cs271_mono273 hr1 (T271Strong273_pos273 r) hle

theorem Cs271_old_le_Cs271S274_of_le274 {r : ℕ} (hr1 : 1 ≤ r)
    (hle : T271 r ≤ T271Strong273 r) :
    Cs271 r (T271 r) ≤ Cs271S274 r :=
  Erdos787Analytic.Sub341D12.Cs271_mono273 hr1
    (lt_of_lt_of_le (by norm_num) (T271_ge_128 r)) hle

/-- No fixed constant dominates the strong progression constant for
all ranks (analogue of Sub335 `cp271_unbounded272`, using
`T271Strong273 r ≥ 16385·(r+1)`): the patched record must use
`d0`-dependent domination, not a fixed `Cprog`. -/
theorem Cp271S274_unbounded274 (CpR : ℝ) :
    ∃ r : ℕ, CpR < Cp271S274 r := by
  obtain ⟨r, hr1, hlogb⟩ := exists_r_logb129_ge272 ((CpR - 28) / 2)
  refine ⟨r, ?_⟩
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1024r : (1 : ℝ) ≤ 1024 * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hr1R (show (0 : ℝ) ≤ 1024 by norm_num)
    linarith
  have hTnn : (0 : ℝ) ≤ T271Strong273 r := (T271Strong273_pos273 r).le
  have hge : Real.logb 2 (129 * ((r : ℝ) + 1))
      ≤ Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
    apply logb2_mono265 (by positivity : (0 : ℝ) < 129 * ((r : ℝ) + 1))
    calc 129 * ((r : ℝ) + 1) ≤ 16385 * ((r : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
      _ ≤ T271Strong273 r := T271Strong273_ge_16385_mul274 r
      _ = 1 * T271Strong273 r := by ring
      _ ≤ (1024 * (r : ℝ)) * T271Strong273 r :=
          mul_le_mul_of_nonneg_right h1024r hTnn
      _ = 1024 * (r : ℝ) * T271Strong273 r := rfl
  unfold Cp271S274 Cp271
  rw [Erdos787Analytic.Sub322KmRecord2.cp512_eq]
  linarith [hlogb, hge]

/-! ## §2. `d0`-dependent domination and unconditional `D^12` accounting -/

/-- Sub342's `Rbound270` is Sub335's `Rmax272` (same formula). -/
theorem Rbound270_eq_Rmax272_274 (K63 : ℕ) (D : ℝ) :
    Rbound270 K63 D = Rmax272 K63 D := by
  unfold Rbound270 Rmax272 Acoef272
  ring

/-- Patched progression constant at `(K63, d0)`: Sub335's strong UB
`cpUBS272 40` at `Rbound270 K63 (d0+2)`. -/
noncomputable def Cprog274 (K63 : ℕ) (d0 : ℝ) : ℝ :=
  cpUBS272 40 (Rbound270 K63 (d0 + 2))

/-- Patched size constant at `(K63, d0)`. -/
noncomputable def Csize274 (K63 : ℕ) (d0 : ℝ) : ℝ :=
  csUBS272 40 (Rbound270 K63 (d0 + 2))

/-- **Patched domination (progression)**: at ranks `r ≤ Rbound270`,
`Cp271S274 r ≤ Cprog274 K63 d0`, via Sub341's generic domination at
`Tfun := T271Strong273`, `C_T := 40` and Sub338's log bound. -/
theorem Cp271S274_le_Cprog274 {K63 : ℕ} {d0 : ℝ} {r : ℕ} (hr1 : 1 ≤ r)
    (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Cp271S274 r ≤ Cprog274 K63 d0 :=
  Erdos787Analytic.Sub341D12.cp271T_le_cpUBS272_gen273_at
    (fun r => T271Strong273_pos273 r) (by norm_num)
    (log_T271Strong273_le273 r) hr1 hrbound

/-- **Patched domination (size)**. -/
theorem Cs271S274_le_Csize274 {K63 : ℕ} {d0 : ℝ} {r : ℕ} (hr1 : 1 ≤ r)
    (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Cs271S274 r ≤ Csize274 K63 d0 :=
  Erdos787Analytic.Sub341D12.cs271T_le_csUBS272_gen273_at
    (fun r => T271Strong273_pos273 r) (by norm_num)
    (log_T271Strong273_le273 r) hr1 hrbound

/-- `Cprog274 K63 d0 ≤ CpCoefS272 K63 40 · (d0+2)` (Sub335 `cpUBS272_le`). -/
theorem Cprog274_le_coef274 {K63 : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0) :
    Cprog274 K63 d0 ≤ CpCoefS272 K63 40 * (d0 + 2) := by
  unfold Cprog274
  rw [Rbound270_eq_Rmax272_274]
  have h := cpUBS272_le (K63 := K63) (C_T := (40 : ℝ)) (D := d0 + 2)
    (by norm_num) (by linarith)
  simpa using h

/-- `Csize274 K63 d0 ≤ CsCoefS272 K63 40 · (d0+2)` (Sub335 `csUBS272_le`). -/
theorem Csize274_le_coef274 {K63 : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0) :
    Csize274 K63 d0 ≤ CsCoefS272 K63 40 * (d0 + 2) := by
  unfold Csize274
  rw [Rbound270_eq_Rmax272_274]
  have h := csUBS272_le (K63 := K63) (C_T := (40 : ℝ)) (D := d0 + 2)
    (by norm_num) (by linarith)
  simpa using h

/-- Per-rank bound with explicit coefficient (`C'`-form):
`Cp271S274 r ≤ CpCoefS272 K63 40 · (d0+2)` for `r ≤ Rbound270`. -/
theorem Cp271S274_le_coef274 {K63 : ℕ} {d0 : ℝ} {r : ℕ} (hd0 : 0 ≤ d0)
    (hr1 : 1 ≤ r) (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Cp271S274 r ≤ CpCoefS272 K63 40 * (d0 + 2) :=
  le_trans (Cp271S274_le_Cprog274 hr1 hrbound) (Cprog274_le_coef274 hd0)

/-- Per-rank size bound with explicit coefficient. -/
theorem Cs271S274_le_coef274 {K63 : ℕ} {d0 : ℝ} {r : ℕ} (hd0 : 0 ≤ d0)
    (hr1 : 1 ≤ r) (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Cs271S274 r ≤ CsCoefS272 K63 40 * (d0 + 2) :=
  le_trans (Cs271S274_le_Csize274 hr1 hrbound) (Csize274_le_coef274 hd0)

/-- **Exact instantiation of Sub341's generic deliverable** at
`Tfun := T271Strong273`, `C_T := 40`, hypothesis supplied by Sub338:
`kmExponent12_272_gen` with witness `C = CtotalS272 K63 40`. -/
theorem kmExponent12_272_inst274 {K63 : ℕ} :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      totalLossS272 K63 40 d0 ≤ C * (d0 + 2) ^ 12 :=
  Erdos787Analytic.Sub341D12.kmExponent12_272_gen
    (fun r => T271Strong273_pos273 r) (by norm_num) hTboundS274_all

/-- **Unconditional final arithmetic at `C_T = 40`** (strong-threshold
form of Sub335 `final_arith271_strong12`, via Sub341 `_gen`):
`totalLossS272 K63 40 d0 ≤ CtotalS272 K63 40 · (d0+2)^12`. -/
theorem final_arith274_inst {K63 : ℕ} {d0 : ℝ} (hd0 : 0 ≤ d0) :
    totalLossS272 K63 40 d0 ≤ CtotalS272 K63 40 * (d0 + 2) ^ 12 :=
  (Erdos787Analytic.Sub341D12.final_arith272_gen
    (fun r => T271Strong273_pos273 r) (by norm_num) hTboundS274_all hd0).1

/-- **(2) Deliverable**: `∃ C, ∀ d0 ≥ 0, totalLoss ≤ C·(d0+2)^12` AND
per-rank strong-constant bounds with explicit coefficients, all
unconditional (no remaining threshold hypothesis). -/
theorem kmExponent12_uncond274 {K63 : ℕ} :
    ∃ C : ℝ, ∀ d0 : ℝ, 0 ≤ d0 →
      totalLossS272 K63 40 d0 ≤ C * (d0 + 2) ^ 12 ∧
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Rbound270 K63 (d0 + 2) →
        Cp271S274 r ≤ CpCoefS272 K63 40 * (d0 + 2)) ∧
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Rbound270 K63 (d0 + 2) →
        Cs271S274 r ≤ CsCoefS272 K63 40 * (d0 + 2)) :=
  ⟨CtotalS272 K63 40, fun d0 hd0 => ⟨final_arith274_inst hd0,
    fun r hr1 hrb => Cp271S274_le_coef274 hd0 hr1 hrb,
    fun r hr1 hrb => Cs271S274_le_coef274 hd0 hr1 hrb⟩⟩

/-! ## §3. Strong-threshold `hProp810_v3` (Sub342 proof, threshold replaced) -/

/-- Rank-1 interface at the strong threshold (analogue of Sub331
`Rank1Form270`): partition at `T271Strong273 r`, enlarged constants
`Cp271S274`/`Cs271S274`. -/
def Rank1FormStrong274 : Prop :=
  ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
    2 ≤ r → A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
    Fintype.card {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} = 1 →
    Prop810Outcome810 Ns A (1 / 512) (Cp271S274 r) (Cs271S274 r)

/-- **Small-branch discharger at the strong threshold**: Sub342
`hProp810_272` verbatim with `T271 r ↦ T271Strong273 r` (partition,
drop, reduced sides), prime supply at the reduced rank from Sub338
`X0S273_spec273` + `X0S273_le_T271Strong273_274`, modulo the same
`Reduced810Form272` and `Rank1FormStrong274`. -/
theorem hProp810_strong274 (hRed : Reduced810Form272)
    (hRank1 : Rank1FormStrong274) :
    ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) (Cp271S274 r) (Cs271S274 r) := by
  show ∀ {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)},
      2 ≤ r → A ⊆ box261 Ns →
      Prop810Outcome810 Ns A (1 / 512) (Cp271 r (T271Strong273 r))
        (Cs271 r (T271Strong273 r))
  intro r Ns A hr2 hAsub
  classical
  by_cases hAempty : A = ∅
  · subst hAempty
    unfold Prop810Outcome810
    left
    simp [density261]
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hNpos : ∀ i, 0 < Ns i := Ns_pos_of_nonempty_subset_box hAne hAsub
    have hrpos : 0 < r := by omega
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hT1 : (1 : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r := one_le_1024_mul_T271Strong274 hrpos
    -- partition + simultaneous slice fixing of the small coordinates
    obtain ⟨v, slice, -, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
      exists_simultaneous_sliceFix270 hAsub hNpos
        (smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    -- reduced data
    set r' := Fintype.card
      {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} with hr'def
    set Ared := slice.image (dropCoord271 (delta269 r) (T271Strong273 r) Ns) with hAreddef
    have hr'le : r' ≤ r := by
      rw [hr'def]
      simpa [Fintype.card_fin] using
        Fintype.card_subtype_le (fun i => i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns)
    have hfreeDrop : Freiman2Hom261 slice (dropCoord271 (delta269 r) (T271Strong273 r) Ns) :=
      freiman_drop271 hslice_fixed
    have hinjDrop : Set.InjOn (dropCoord271 (delta269 r) (T271Strong273 r) Ns) slice :=
      injOn_drop271 hslice_fixed
    have hcardAredR : ((Ared).card : ℝ) = (slice.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injOn hinjDrop
    have hAredsub : Ared ⊆ box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns) := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact drop_mem_box271 hAsub (hslice_sub ha)
    -- the small product and its positivity / log bound
    have hfacpos : ∀ i, (0 : ℝ) <
        (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns then (Ns i : ℝ) else 1) := by
      intro i
      by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
      · rw [if_pos hi]; exact_mod_cast hNpos i
      · rw [if_neg hi]; norm_num
    have hPpos : (0 : ℝ) < ∏ i, (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
        then (Ns i : ℝ) else 1) :=
      Finset.prod_pos (fun i _ => hfacpos i)
    have ha0 : 0 ≤ Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) :=
      Real.logb_nonneg (by norm_num) hT1
    have hlogP : Real.logb 2 (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
          then (Ns i : ℝ) else 1) ≤
        (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
      rw [logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
      calc (∑ i, Real.logb 2 (if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
              then (Ns i : ℝ) else 1))
          ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
            · rw [if_pos hi]
              exact logb2_mono271 (by exact_mod_cast hNpos i)
                (ns_le_of_small_gen274 hrpos (mem_smallCoords271.mp hi))
            · rw [if_neg hi, Real.logb_one]; exact ha0
        _ = (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- density does not decrease under fixing+dropping (factor 1)
    have hlargepos : (0 : ℝ) < ∏ j, (Nsred271 (delta269 r) (T271Strong273 r) Ns j : ℝ) := by
      refine Finset.prod_pos fun j _ => ?_
      show (0 : ℝ) < ((Ns ((largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).1) : ℕ) : ℝ)
      exact_mod_cast hNpos _
    have hμred : density261 A (box261 Ns) ≤
        density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) := by
      unfold density261
      rw [hcardAredR, box_card_cast271 Ns, box_card_cast271 (Nsred271 (delta269 r) (T271Strong273 r) Ns),
        prod_split271 (delta269 r) (T271Strong273 r) Ns, ← div_div]
      exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice
    have hAleP : (A.card : ℝ) ≤
        (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns then (Ns i : ℝ) else 1) *
          (Ared.card : ℝ) := by
      rw [hcardAredR]
      have h := (div_le_iff₀ hPpos).mp hcard_slice
      linarith [h]
    rcases (show r' = 0 ∨ r' = 1 ∨ 2 ≤ r' by omega) with h0 | h1 | h2r'
    · -- r' = 0: every coordinate is small; direct many-progressions.
      have hallS : ∀ i, i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns := by
        intro i
        by_contra hi
        have hpos : 0 < r' := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
        omega
      have hNsle : ∀ i, (Ns i : ℝ) ≤ 1024 * (r : ℝ) * T271Strong273 r := fun i =>
        ns_le_of_small_gen274 hrpos (mem_smallCoords271.mp (hallS i))
      have hprodle : (∏ i, (Ns i : ℝ)) ≤ (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
        calc (∏ i, (Ns i : ℝ)) ≤ ∏ _i : Fin r, (1024 * (r : ℝ) * T271Strong273 r) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hNsle i)
          _ = (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hAcardle : (A.card : ℝ) ≤ (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
        have h1 : (A.card : ℝ) ≤ ((box261 Ns).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hAsub
        rw [box_card_cast271 Ns] at h1
        exact le_trans h1 hprodle
      have hBTpos : (0 : ℝ) < 1024 * (r : ℝ) * T271Strong273 r := lt_of_lt_of_le one_pos hT1
      have hkey : (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
          ((1024 * (r : ℝ) * T271Strong273 r) ^ r) ≤ 1 := by
        have eB : ((1024 * (r : ℝ) * T271Strong273 r) ^ r) =
            (2 : ℝ) ^ ((r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r)) := by
          rw [mul_comm ((r : ℝ)) (Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r)),
            Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hBTpos, Real.rpow_natCast]
        have hL1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := logb2_ge_one271 hr2
        have hCpnn : (0 : ℝ) ≤ Cp271 r (T271Strong273 r) := Cp271_nonneg271 hT1
        have hAge : Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) ≤ Cp271 r (T271Strong273 r) := by
          unfold Cp271
          linarith [Cp810_512_nonneg, ha0]
        have hexp : -((Cp271 r (T271Strong273 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
            (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) ≤ 0 := by
          have hmul1 : Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) * (r : ℝ) ≤
              Cp271 r (T271Strong273 r) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right hAge hrR.le
          have hmul2 : Cp271 r (T271Strong273 r) * (r : ℝ) ≤
              (Cp271 r (T271Strong273 r) * (r : ℝ)) * Real.logb 2 (r : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hCpnn hrR.le) hL1
          have hcomm : (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) =
              Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r) * (r : ℝ) := mul_comm _ _
          linarith [hmul1, hmul2, hcomm.le]
        rw [rpow_eq265 hrR, eB, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        calc (2 : ℝ) ^ (-((Cp271 r (T271Strong273 r) * (r : ℝ)) * Real.logb 2 (r : ℝ)) +
              (r : ℝ) * Real.logb 2 (1024 * (r : ℝ) * T271Strong273 r))
            ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 1 := Real.rpow_zero 2
      have hμA : density261 A (box261 Ns) * (A.card : ℝ) ≤
          (1024 * (r : ℝ) * T271Strong273 r) ^ r := by
        have h := mul_le_mul (density261_le_one hAsub) hAcardle
          (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using h
      unfold Prop810Outcome810
      left
      calc (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
            density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          = ((r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ)))) *
              (density261 A (box261 Ns) * (A.card : ℝ)) * (A.card : ℝ) := by ring
        _ ≤ ((r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ)))) *
              ((1024 * (r : ℝ) * T271Strong273 r) ^ r) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμA (Real.rpow_nonneg hrR.le _))
              (Nat.cast_nonneg _)
        _ ≤ 1 * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg _)
        _ ≤ ((midCount261 A : ℕ) : ℝ) := by
            have hdiag : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast card_le_midCount271 A
            simpa using hdiag
    · -- r' = 1: the isolated rank-1 interface.
      have h1' : Fintype.card
          {i // i ∉ smallCoords271 (delta269 r) (T271Strong273 r) Ns} = 1 := by
        rw [← hr'def]; exact h1
      exact hRank1 hr2 hAsub hNpos h1'
    · -- r' ≥ 2: reduced outcome + transfer back.
      have hPrimeRed : PrimeSupply810 (delta269 r)
          (Nsred271 (delta269 r) (T271Strong273 r) Ns) := by
        refine (X0S273_spec273 r').2 (delta269 r) _ fun j => ?_
        have hiS := (largeEquiv271 (delta269 r) (T271Strong273 r) Ns j).2
        have hTle := not_mem_smallCoords271 hiS
        exact le_trans (X0S273_le_T271Strong273_274 hr'le) hTle
      have hδnn : (0 : ℝ) ≤ delta269 r := by
        unfold delta269
        positivity
      have hδle40 : delta269 r ≤ 1 / 40 := by
        have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        unfold delta269
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hrR) (by norm_num)]
        linarith
      have hNsredpos : ∀ j, 0 < Nsred271 (delta269 r) (T271Strong273 r) Ns j :=
        fun j => hNpos _
      have hεrel272 : (r' : ℝ) * delta269 r ≤ 1 / 1024 := by
        have hr'leR : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'le
        have hrne' : (r : ℝ) ≠ 0 := hrR.ne'
        have heq : (r' : ℝ) * delta269 r = (r' : ℝ) / (1024 * (r : ℝ)) := by
          unfold delta269
          rw [mul_div_assoc', mul_one_div, div_div]
          congr 1
          ring
        rw [heq, div_le_iff₀ (mul_pos (by norm_num) hrR)]
        linarith
      have hRedOut := hRed (r' := r') (r := r) h2r' hr'le hAredsub hPrimeRed
        (fun p _hbounds hpsucc hp3 =>
          hSmooth270_bounded_proved hAredsub hNsredpos hδnn hδle40 hp3 hpsucc
            hεrel272)
        (fun p _hbounds hp3 =>
          hAlign270_bounded_proved hδnn hδle40 hp3)
      unfold Outcome270 at hRedOut
      rcases hRedOut with hmany | hsecond
      · -- many progressions transfer (subset monotonicity of midCount)
        have hmidEq : (midCount261 Ared : ℝ) = (midCount261 slice : ℝ) := by
          exact_mod_cast midCount_image_eq271 hfreeDrop
            (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
        have hfac := factor_many271 hr2 h2r' hr'le hPpos hlogP hT1
        unfold Prop810Outcome810
        left
        calc (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
              density261 A (box261 Ns) * (A.card : ℝ) ^ 2
            = (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
                (density261 A (box261 Ns) * (A.card : ℝ) ^ 2) := by ring
          _ ≤ (r : ℝ) ^ (-(Cp271 r (T271Strong273 r) * (r : ℝ))) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hrR.le _)
              have hsq : (A.card : ℝ) ^ 2 ≤
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hAleP 2
              calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2
                  ≤ density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                      ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                        then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) ^ 2 :=
                    mul_le_mul hμred hsq (pow_nonneg (Nat.cast_nonneg _) _)
                      (density261_nonneg _ _)
                _ = (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                      then (Ns i : ℝ) else 1) ^ 2 *
                      (density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                        (Ared.card : ℝ) ^ 2) := by ring
          _ ≤ (((r' : ℝ) ^ (-(Cp810 (1 / 512) * (r' : ℝ)))) /
                (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2) *
                ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) ^ 2 *
                  (density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                    (Ared.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hfac
                (mul_nonneg (pow_nonneg hPpos.le _)
                  (mul_nonneg (density261_nonneg _ _)
                    (pow_nonneg (Nat.cast_nonneg _) _)))
          _ = (r' : ℝ) ^ (-(Cp810 (1 / 512) * (r' : ℝ))) *
                density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) *
                (Ared.card : ℝ) ^ 2 := by
              have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                  then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
              field_simp
          _ ≤ ((midCount261 Ared : ℕ) : ℝ) := hmany
          _ = ((midCount261 slice : ℕ) : ℝ) := hmidEq
          _ ≤ ((midCount261 A : ℕ) : ℝ) := by
              exact_mod_cast midCount261_mono hslice_sub
      · obtain ⟨r'', Ns'', Ared'', φred, hAred''sub, hφredbox, hφredfree,
            hr''le, hsizeRed, hbranchRed⟩ := hsecond
        -- pull the reduced subset back to the slice
        set A'orig := slice.filter
          (fun a => dropCoord271 (delta269 r) (T271Strong273 r) Ns a ∈ Ared'') with hA'origdef
        have hA'orig_sub_slice : A'orig ⊆ slice := Finset.filter_subset _ _
        have himageDrop : A'orig.image (dropCoord271 (delta269 r) (T271Strong273 r) Ns) =
            Ared'' := by
          apply Finset.Subset.antisymm
          · intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact (Finset.mem_filter.mp ha).2
          · intro b hb
            have hbAred := hAred''sub hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbAred
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩, rfl⟩
        have hcardOrigR : ((A'orig).card : ℝ) = ((Ared'').card : ℝ) := by
          have himg := Finset.card_image_of_injOn
            (s := A'orig) (f := dropCoord271 (delta269 r) (T271Strong273 r) Ns)
            (hinjDrop.mono (Finset.coe_subset.mpr hA'orig_sub_slice))
          rw [himageDrop] at himg
          exact_mod_cast himg.symm
        have hφorigfree : Freiman2Hom261 A'orig
            (φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns) :=
          Freiman2Hom261.comp261 (hfreeDrop.restrict261 hA'orig_sub_slice)
            (by rw [himageDrop]; exact hφredfree)
        have hsizeOrig : (r : ℝ) ^ (-(Cs271 r (T271Strong273 r) * (r : ℝ))) * (A.card : ℝ) ≤
            ((A'orig).card : ℝ) := by
          have hfac := factor_size271 hr2 h2r' hr'le hPpos hlogP hT1
          calc (r : ℝ) ^ (-(Cs271 r (T271Strong273 r) * (r : ℝ))) * (A.card : ℝ)
              ≤ (r : ℝ) ^ (-(Cs271 r (T271Strong273 r) * (r : ℝ))) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hAleP (Real.rpow_nonneg hrR.le _)
            _ ≤ (((r' : ℝ) ^ (-(Cs810 (1 / 512) * (r' : ℝ)))) /
                  (∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1)) *
                  ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) * (Ared.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac (mul_nonneg hPpos.le (Nat.cast_nonneg _))
            _ = (r' : ℝ) ^ (-(Cs810 (1 / 512) * (r' : ℝ))) * (Ared.card : ℝ) := by
                have hPne : ((∏ i, if i ∈ smallCoords271 (delta269 r) (T271Strong273 r) Ns
                    then (Ns i : ℝ) else 1) : ℝ) ≠ 0 := ne_of_gt hPpos
                field_simp
            _ ≤ ((Ared'').card : ℝ) := hsizeRed
            _ = ((A'orig).card : ℝ) := hcardOrigR.symm
        have himageφ : A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns) =
            Ared''.image φred := by
          rw [← Finset.image_image, himageDrop]
        have hbranchOrig :
            (((1 - 5 * (1 / 512)) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ)
              ∧ IsNice810 ((1 / 512) / (2 * (r : ℝ))) Ns''
                (A'orig.image (φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns)))
            ∨ ((1 + (1 / 512) / 2) * density261 A (box261 Ns)
                ≤ ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ))) := by
          rcases hbranchRed with ⟨hdensret, hNice⟩ | hdensinc
          · refine Or.inl ⟨?_, ?_⟩
            · calc (1 - 5 * (1 / 512 : ℝ)) * density261 A (box261 Ns)
                  ≤ (1 - 5 * (1 / 512 : ℝ)) *
                      density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
                    mul_le_mul_of_nonneg_left hμred (by norm_num)
                _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensret
                _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                    rw [hcardOrigR]
            · rw [himageφ]
              exact hNice
          · refine Or.inr ?_
            calc (1 + (1 / 512 : ℝ) / 2) * density261 A (box261 Ns)
                ≤ (1 + (1 / 512 : ℝ) / 2) *
                    density261 Ared (box261 (Nsred271 (delta269 r) (T271Strong273 r) Ns)) :=
                  mul_le_mul_of_nonneg_left hμred (by norm_num)
              _ ≤ ((Ared'').card : ℝ) / ((box261 Ns'').card : ℝ) := hdensinc
              _ = ((A'orig).card : ℝ) / ((box261 Ns'').card : ℝ) := by
                  rw [hcardOrigR]
        unfold Prop810Outcome810
        refine Or.inr ⟨r'', Ns'', A'orig, φred ∘ dropCoord271 (delta269 r) (T271Strong273 r) Ns,
          hA'orig_sub_slice.trans hslice_sub, ?_, hφorigfree, le_trans hr''le hr'le,
          hsizeOrig, hbranchOrig⟩
        intro a ha
        show φred (dropCoord271 (delta269 r) (T271Strong273 r) Ns a) ∈ box261 Ns''
        exact hφredbox _ (Finset.mem_filter.mp ha).2

/-- **`hProp810_v3_of_le271` strong analogue (instance-rank form)**:
domination of the strong constants at the instance rank by
`CpR`/`CsR`, then Sub313 `outcome_mono`. -/
theorem hProp810_v3_of_le271_strong274 (hRed : Reduced810Form272)
    (hRank1 : Rank1FormStrong274)
    {CpR CsR : ℝ} {r : ℕ} (hr2 : 2 ≤ r) (hCp : Cp271S274 r ≤ CpR)
    (hCs : Cs271S274 r ≤ CsR)
    {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)} (hsub : A ⊆ box261 Ns) :
    Prop810Outcome810 Ns A (1 / 512) CpR CsR :=
  outcome_mono (by omega) hCp hCs (hProp810_strong274 hRed hRank1 hr2 hsub)

/-- `∀ r ≤ Rbound` domination form, as assigned: condition
`(∀ r ≥ 2, r ≤ Rbound270 K63 (d0+2) → Cp271S274 r ≤ Cprog ∧
Cs271S274 r ≤ Csize)` (fixed `Cprog`/`Csize` at this `d0`) implies
the outcome at record constants. -/
theorem hProp810_v3_of_le271_strong_Rbound274 (hRed : Reduced810Form272)
    (hRank1 : Rank1FormStrong274)
    {K63 : ℕ} {Cprog Csize d0 : ℝ}
    (hCpDom : ∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Rbound270 K63 (d0 + 2) →
      Cp271S274 r ≤ Cprog)
    (hCsDom : ∀ r : ℕ, 2 ≤ r → (r : ℝ) ≤ Rbound270 K63 (d0 + 2) →
      Cs271S274 r ≤ Csize)
    {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr2 : 2 ≤ r) (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hsub : A ⊆ box261 Ns) :
    Prop810Outcome810 Ns A (1 / 512) Cprog Csize :=
  hProp810_v3_of_le271_strong274 hRed hRank1 hr2
    (hCpDom r hr2 hrbound) (hCsDom r hr2 hrbound) hsub

/-- **Unconditional consumption form for a patched `step270`**: the
outcome at the `d0`-dependent constants `Cprog274`/`Csize274`,
with domination supplied by §2 (no threshold hypothesis remains). -/
theorem hProp810_strong_uncond274 (hRed : Reduced810Form272)
    (hRank1 : Rank1FormStrong274)
    {K63 : ℕ} {d0 : ℝ} {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr2 : 2 ≤ r) (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hsub : A ⊆ box261 Ns) :
    Prop810Outcome810 Ns A (1 / 512) (Cprog274 K63 d0) (Csize274 K63 d0) :=
  hProp810_v3_of_le271_strong274 hRed hRank1 hr2
    (Cp271S274_le_Cprog274 (by omega) hrbound)
    (Cs271S274_le_Csize274 (by omega) hrbound) hsub

/-! ## §4. Patched record `KmInputs274` (clone with `hTboundS270`) -/

/-- **Patched record**: Sub342 `KmInputs272` verbatim except
`hCpDom270`/`hCsDom270` replaced by the single field `hTboundS270`
(`∀ r ≥ 2, log (T271Strong273 r) ≤ 40·log (r+2)`, discharged by
Sub338) and `hRank1Form272` restated at the strong threshold.
Caveat: the `Cprog`/`Csize` parameters are retained for the
fields that still mention them (`hCsize_le_Cprog`, rank-1 fields
via `StepProps270`); Prop 8.10 consumption in a patched `step270`
must use `Cprog274`/`Csize274 (d0)` instead (§3), and final
arithmetic must use `CtotalS272 K63 40` in place of the
`Cprog`-term of `C0total270` (`final_arith274_inst`). Re-running
`step270`/`final_arith270` with these constants is not done here. -/
structure KmInputs274 (K63 : ℕ) (Cprog Csize C10 Cd2 Cr Css : ℝ) where
  hCprog : 0 ≤ Cprog
  hCsize : 0 ≤ Csize
  hC10 : 0 ≤ C10
  hCd2 : 0 ≤ Cd2
  hCr : 0 ≤ Cr
  hCss : 0 ≤ Css
  hK63ge : 512 * Css + 16 ≤ (K63 : ℝ)
  /-- Record `Css` dominates Sub330's enlarged `Css271`
  (`= 78643200·C0268 + 1`, `C0268 = 4096001`); hence also Sub318's
  `Css269 = 12·C0268 + 1` (`Css269_le_Css271` below). -/
  hCss271ge : Css271 ≤ Css
  /-- `Csize ≤ Cprog` (used in the rank-`r' = 0` nice-branch case of
  `step270`). Discharged by enlarging `Cprog` at record choice. -/
  hCsize_le_Cprog : Csize ≤ Cprog
  /-- Enlarged stage-3 size constants (Sub323
  `exponent_domination4π270`/`exists_kmInputs268_strong270` shape). -/
  hC10ge : 2 * (K63 : ℝ) ≤ C10
  hCd2ge : 2 ≤ Cd2
  /-- Record `Cprog` dominates Sub307's explicit `Cp810 (1/512) = 28`
  (kept from 269; implied at large ranks by `hCpDom270`). -/
  hCprog_ge : Cp810 (1 / 512) ≤ Cprog
  /-- Record `Csize` dominates Sub307's explicit `Cs810 (1/512)`. -/
  hCsize_ge : Cs810 (1 / 512) ≤ Csize
  /-- **Strong threshold bound (patched field, replacing
  `hCpDom270`/`hCsDom270`)**: `log (T271Strong273 r) ≤ 40·log (r+2)`
  for `r ≥ 2`, for Sub338's explicit strong threshold
  `T271Strong273 r = ∑_{k≤r} (X0S273 k + 1)`. DISCHARGED in-tree by
  Sub338 `log_T271Strong273_le273` (there for all `r`, `C_T = 40`);
  see `hTboundS270_discharged274` in this file. The fixed record
  constants `Cprog`/`Csize` no longer dominate `Cp271`/`Cs271` at
  the strong threshold (they are unbounded in `r`,
  `Cp271S274_unbounded274` below); domination at instance rank is
  by the `d0`-dependent `Cprog274`/`Csize274` (`cpUBS272`/`csUBS272`
  at `Rbound270 K63 (d0+2)`), absorbed into `(d0+2)^12` by
  `kmExponent12_uncond274`. -/
  hTboundS270 : ∀ r : ℕ, 2 ≤ r →
    Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2)
  /-- B2′ interface 1 (amended, bounded-`p`): `Reduced810Form272`
  above (δ-decoupled Prop 8.10 at reduced rank, smoothing/
  alignment only for prime-range `p` with `(pᵢ+1) ≤ δ·Ns'ᵢ`,
  `3 ≤ pᵢ`; premises proved inline in `hProp810_272` from the
  Sub315 bounded wrappers). REMAINING. -/
  hRed272 : Reduced810Form272
  /-- B2′ interface 4: Sub331 `Rank1Form270` at the enlarged constants
  (only invoked when `#{large} = 1`). REMAINING. -/
  hRank1Form274 : Rank1FormStrong274
  /-- Rank-1 field: Sub329 `RothInput271` statement itself
  (non-diagonal regime `μ|A| > 2`, `μ ≤ 1/2`, `κ = 1/4`).
  `hRank1Needed271` (diagonal + this) is
  `Sub329Rank1Fix.hRank1Needed271_of_roth271`. REMAINING in the
  non-diagonal regime (upstream: Sub332 (iii-W270) + Sub329 §6). -/
  hRank1Needed270 : RothInput271 (K63 := K63) (Csize := Csize) (C10 := C10)
    (Cd2 := Cd2) (Cr := Cr)
  /-- Rank-1 high-density companion (`μ > 1/2`): the regime RothInput271
  excludes (Sub329 §5 flag; centre-hole family lives here).
  REMAINING hypothesis (no in-tree discharger; Sub254 gives
  `κ = 1/18` only for `μ ≥ 3/4`). -/
  hRank1High270 : ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      1 / 2 < density261 A (box261 Ns) →
      ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩ ∨
      ∃ c', StepProps270 (K63 := K63) (Csize := Csize) (C10 := C10)
        (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c'
  /-- Ex73 exact form under width: `doubledCube263 Ns' m = bohrSet Γ ρ`
  with `Γ, ρ` regular, `1 ≤ #Γ ≤ r'`, `0 < ρ ≤ 1`, under
  `Width270 Ns' m` (Sub304 hypothesis) and `0 < r'`. Shrunk-cube case
  proved below (`hEx73_shrunk_of_width270`, Sub304); general-`m`
  case REMAINING (width may fail; Sub301 sandwich unconditional,
  inclusions only — see report). -/
  hEx73_270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {m : Fin r' → ℕ}, 0 < r' → (∀ i, 0 < Ns' i) → Width270 Ns' m →
      ∃ (Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ : ℝ),
        doubledCube263 Ns' m = bohrSet Γ ρ ∧ IsRegularBohr Γ ρ ∧
        1 ≤ Γ.card ∧ (Γ.card : ℝ) ≤ (r' : ℝ) ∧ 0 < ρ ∧ ρ ≤ 1
  /-- Width at the `hRepair` call site: every `m` with
  `(4mᵢ+1) ≤ δ·Ns'ᵢ` (`δ ≤ 1/2`) over prime sides satisfies
  `Width270`. REMAINING / likely false in general (Diophantine
  slice gaps, Sub304 header §4); the unconditional replacement is
  the Sub301 sandwich refactor (report §5). -/
  hWidth270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {m : Fin r' → ℕ} {δ : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      0 < δ → δ ≤ 1 / 2 → (∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ * (Ns' i : ℝ)) →
      Width270 Ns' m

  hRepair : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} {A₀ : Finset (Fin r' → ℤ)}
      {δ : ℝ}, IsNice810 δ Ns' A₀ →
      ∃ (v : Fin r' → ℤ) (m : Fin r' → ℕ) (M : Finset (Fin r' → ℤ))
        (δ' : ℝ),
        0 < δ' ∧ δ' ≤ 1 / 2 ∧
        (∀ i, ((4 * m i + 1 : ℕ) : ℝ) ≤ δ' * (Ns' i : ℝ)) ∧
        A₀ ⊆ upperBox262 δ' Ns' ∧
        Set.InjOn (doubledPt264 Ns') ↑(cubeBox263 m) ∧
        Set.InjOn (modMap262 Ns') ↑A₀ ∧
        (∀ b ∈ cubeBox263 m, ∀ b' ∈ cubeBox263 m, v + b - b' ∈ M) ∧
        (∀ z ∈ A₀, z ∈ M →
          rPlus262 (A₀.image (modMap262 Ns'))
              (modMap262 Ns' z + modMap262 Ns' z)
            = rPlus262 A₀ (z + z)) ∧
        (A₀.image (modMap262 Ns')).card = A₀.card ∧
        density261 A₀ (box261 Ns') / 2
          ≤ (∑ b ∈ cubeBox263 m, ∑ b' ∈ cubeBox263 m,
              if v + b - b' ∈ A₀ then (1 : ℝ) else 0)
            / ((cubeBox263 m).card : ℝ) ^ 2

  /-- Call-site (Dbl)/(Eta)/η-fit/`hPof` conjunction for stage 3, per
  stage-2 pair `(X, Y)`: `Dpar ≤ d0`, doubling `|X+Bohr(Γ,ρ)| ≤ K|X|`
  with `K ≤ 2^Dpar`, (Eta) `|Y| ≤ |{-F}|` for
  `F = negSublevel269 A2 (1/16)`, η-fit `2^{-Dpar} ≤ |Y|/|{-F}|`, and
  a Prop-7.7 progression `P` inside every produced Bohr set with
  properness, rank bound `≤ #Γ + K63·(d0+2)^8`, and record size bound.
  REMAINING (Sub326 `Dbl269` density route is for `A2`, not `X`;
  `P` size/rank via Sub323 `exists_properProg_product4π270` +
  `exponent_domination4π270` under an `hlog` ρ′-floor bound). -/
  hDblEta270 : ∀ {r' : ℕ} {Ns' : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
      {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ : ℝ}
      {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ},
      (∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) → Function.Injective Ns' →
      IsRegularBohr Γ ρ → 0 < ρ → ρ ≤ 1 → 1 ≤ Γ.card →
      (Γ.card : ℝ) ≤ (r' : ℝ) → A2.Nonempty →
      (2 : ℝ) ^ (-(d0 + 1)) ≤
        (A2.card : ℝ) / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) →
      0 ≤ d0 →
      ∀ {X Y : Finset (∀ i, ZMod (Ns' i))}, Stage2Shape269 A2 (1 / 4) X Y →
        ∃ (Dpar : ℕ) (K : ℝ), (Dpar : ℝ) ≤ d0 ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar ∧
          ((sumset265 X (bohrSet Γ ρ)).card : ℝ) ≤ K * (X.card : ℝ) ∧
          (Y.card : ℝ) ≤ ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (1 : ℝ) / (2 : ℝ) ^ Dpar ≤
            (Y.card : ℝ) / ((negSublevel269 A2 (1 / 16)).card : ℝ) ∧
          (∀ (Δ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)) (ρ' : ℝ),
            0 < ρ' → ρ' ≤ ρ → IsRegularBohr (Γ ∪ Δ) ρ' →
            ∃ (P : Finset (∀ i, ZMod (Ns' i))) (r'' : ℕ)
              (θ' : ∀ i, ZMod (Ns' i)),
              IsProperProg262 P r'' ∧ P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' ∧
              P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') ∧
              (r'' : ℝ) ≤ (Γ.card : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
              ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ) *
                  (2 : ℝ) ^ (-(C10 * (d0 + 2) ^ 10
                    + Cd2 * (d0 + 2) ^ 2 * ((r' : ℝ) + 1)
                    + Cr * ((r' : ℝ) + 1) * Real.logb 2 ((r' : ℝ) + 1)))
                ≤ (P.card : ℝ))

/-- **Patched field discharged**: `hTboundS270` holds unconditionally
by Sub338 `log_T271Strong273_le273` (all `r`, hence `r ≥ 2`). -/
theorem hTboundS270_discharged274 :
    ∀ r : ℕ, 2 ≤ r →
      Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2) :=
  hTboundS274_ge_two

/-- The patched field alone (at `r ≥ 2`) supplies the `d0`-dependent
progression domination (Sub341 generic domination at the instance
rank; no use of ranks `< 2`). -/
theorem Cp271S274_le_Cprog274_of_KmInputs274
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs274 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} {r : ℕ} (hr2 : 2 ≤ r)
    (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Cp271S274 r ≤ Cprog274 K63 d0 :=
  Erdos787Analytic.Sub341D12.cp271T_le_cpUBS272_gen273_at
    (fun r => T271Strong273_pos273 r) (by norm_num)
    (h.hTboundS270 r hr2) (by omega) hrbound

/-- Size version from the patched field. -/
theorem Cs271S274_le_Csize274_of_KmInputs274
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs274 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} {r : ℕ} (hr2 : 2 ≤ r)
    (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Cs271S274 r ≤ Csize274 K63 d0 :=
  Erdos787Analytic.Sub341D12.cs271T_le_csUBS272_gen273_at
    (fun r => T271Strong273_pos273 r) (by norm_num)
    (h.hTboundS270 r hr2) (by omega) hrbound

/-- Prop 8.10 consumption from a patched record: outcome at
`Cprog274`/`Csize274 (d0)`, using the record's `hRed272` and
`hRank1Form274` fields and the discharged `hTboundS270` field. -/
theorem hProp810_strong_of_KmInputs274
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : KmInputs274 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hr2 : 2 ≤ r) (hrbound : (r : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hsub : A ⊆ box261 Ns) :
    Prop810Outcome810 Ns A (1 / 512) (Cprog274 K63 d0) (Csize274 K63 d0) :=
  hProp810_v3_of_le271_strong274 h.hRed272 h.hRank1Form274 hr2
    (Cp271S274_le_Cprog274_of_KmInputs274 h hr2 hrbound)
    (Cs271S274_le_Csize274_of_KmInputs274 h hr2 hrbound) hsub

/-- Final-arithmetic consumption from a patched record: the
`D^12` total-loss bound with constant `CtotalS272 K63 40`
(the `C0total270 := CtotalS272`-form replacement), unconditional
in the remaining record fields. -/
theorem totalLossS272_le_of_KmInputs274
    {K63 : ℕ} {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (_h : KmInputs274 K63 Cprog Csize C10 Cd2 Cr Css)
    {d0 : ℝ} (hd0 : 0 ≤ d0) :
    totalLossS272 K63 40 d0 ≤ CtotalS272 K63 40 * (d0 + 2) ^ 12 :=
  final_arith274_inst hd0

end Erdos787Analytic.Sub343D12Uncond

#print axioms Erdos787Analytic.Sub343D12Uncond.hTboundS274_all
#print axioms Erdos787Analytic.Sub343D12Uncond.kmExponent12_uncond274
#print axioms Erdos787Analytic.Sub343D12Uncond.final_arith274_inst
#print axioms Erdos787Analytic.Sub343D12Uncond.hProp810_strong274
#print axioms Erdos787Analytic.Sub343D12Uncond.hProp810_strong_uncond274
#print axioms Erdos787Analytic.Sub343D12Uncond.Cp271S274_unbounded274
