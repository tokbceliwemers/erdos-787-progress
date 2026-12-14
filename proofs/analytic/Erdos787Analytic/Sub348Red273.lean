import Erdos787Analytic.Sub347Red810
import Erdos787Analytic.Sub331Prop810V3
import Erdos787Analytic.Sub342Capstone2
import Erdos787Analytic.Sub343D12Uncond

/-!
# Sub275: amended `hRed273` field (variant constants) for Sub342Capstone2

Scratch only: `C:\Temp\opencode\sub275_red273.lean` (+ report
`C:\Temp\opencode\sub275_red273.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub275_red273.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub348Red273`.

## Content

* §1 (`Reduced810Form273`): Sub342 `Reduced810Form272` (bounded-`p`
  premises, `δ = delta269 R`) with outcome constants replaced by
  Sub347's variant constants `Cp272_512 R r' = 28 + 2·log₂(R/r')`,
  `Cs272_512 R r' = (33 + log₂24) + 2·log₂(R/r')`.
* §2 (`hRed273_of_variant`): **discharged** — definitionally
  Sub347 `reduced810Form272_variant` (signature match verbatim,
  §1 below). Caveat: this is the *variant* field, not Sub342's
  fixed-constant `hRed272`; the drop-coordinate transfer in
  Sub342 `hProp810_272` uses factor lemmas at the fixed constants
  `Cp810 (1/512)`/`Cs810 (1/512)`, so a patched `step270` still
  needs those factor lemmas generalised to the variant constants
  (see report; same caveat pattern as Sub343's patched record).
* §3 domination: `Cp272_512 R r' ≤ Cp271 R (T271Strong273 R)`
  (pure: `log₂(R/r') ≤ log₂(1024·R·T)`, `T ≥ 128`, `r' ≥ 1`), and
  `Cs272_512 R r' ≤ Cs271 R (T271Strong273 R)`. For `Cs` the
  `T ≥ 1` argument alone is **insufficient** (`Cs271` has only one
  `log₂(1024·r·T)` term, `Cs272` has `2·log₂(R/r')`); the proof uses
  Sub343's `T271Strong273 R ≥ 16385·(R+1)` via
  `2·log₂(R/r') ≤ log₂R + (11 + log₂T) = log₂(1024·R·T) + 1`.
  Corollaries at `Cp271S274/Cs271S274` and at Sub343's
  `d0`-dependent `Cprog274/Csize274` and per-rank coefficients
  (`kmExponent12_uncond274` bounds).
* §4 consumption: `Outcome270` monotonicity in the constants
  (`outcome270_mono273`, analogue of Sub313 `outcome_mono`) and
  `hRed273_consumption`: variant outcome ⇒ `Outcome270` at
  `Cprog274 K63 d0`/`Csize274 K63 d0` for `R ≤ Rbound270 K63 (d0+2)`;
  plus premises form `hRed273_consumption_of_premises` and the
  diagonal (`r' = R`) conversion to `Prop810Outcome810`, the form
  `step270` destructures.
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
open Erdos787Analytic.Sub343D12Uncond

namespace Erdos787Analytic.Sub348Red273

/-! ## §1. The amended field `Reduced810Form273` / `hRed273` -/

/-- **Amended reduced Prop 8.10 (bounded-`p`, variant constants)**:
Sub342 `Reduced810Form272` (Sub342Capstone2.lean:277-293) verbatim
in premises — `2 ≤ r'`, `r' ≤ R`, `A' ⊆ box261 Ns'`,
`PrimeSupply810 (delta269 R) Ns'`, bounded-`p` smoothing
(bounds, `(pᵢ+1) ≤ δ·Ns'ᵢ`, `3 ≤ pᵢ`) and bounded-`p` alignment
(bounds, `3 ≤ pᵢ`) — with the outcome constants
`Cp810 (1/512) = 28`, `Cs810 (1/512) = 33 + log₂24` (Sub313)
replaced by Sub347's `Cp272_512 R r'`, `Cs272_512 R r'`
(Sub347Red810.lean:2274-2281; values 28 resp. 33+log₂24 plus
`2·log₂(R/r')`, `Cp272_512_eq`/`Cs272_512_eq` there). Primitives
are written fully qualified as in Sub347
`reduced810Form272_variant` (Sub307 prime/smoothing/alignment,
Sub324 `delta269`, Sub331 `Outcome270`), so §2 is a signature
match. This is the intended replacement `hRed273` field for the
`KmInputs272.hRed272` field (Sub342Capstone2.lean:338). -/
def Reduced810Form273 : Prop :=
  ∀ {r' R : ℕ} {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)},
    2 ≤ r' → r' ≤ R → A' ⊆ box261 Ns' →
    Erdos787Analytic.Sub307Prop810.PrimeSupply810
      (Erdos787Analytic.Sub324PrimeSmall.delta269 R) Ns' →
    (∀ p : Fin r' → ℕ,
      (∀ i, Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ) / 2
          ≤ (p i : ℝ)
        ∧ (p i : ℝ)
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ)) →
      (∀ i, (p i : ℝ) + 1
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      Erdos787Analytic.Sub307Prop810.SmoothingInput810
        (Erdos787Analytic.Sub324PrimeSmall.delta269 R) (1 / 512) Ns' A' p) →
    (∀ p : Fin r' → ℕ,
      (∀ i, Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ) / 2
          ≤ (p i : ℝ)
        ∧ (p i : ℝ)
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      Erdos787Analytic.Sub307Prop810.AlignmentInput810
        (Erdos787Analytic.Sub324PrimeSmall.delta269 R) p) →
    Erdos787Analytic.Sub331Prop810V3.Outcome270 Ns' A' (1 / 512)
      (Erdos787Analytic.Sub324PrimeSmall.delta269 R)
      (Erdos787Analytic.Sub347Red810.Cp272_512 R r')
      (Erdos787Analytic.Sub347Red810.Cs272_512 R r')

/-! ## §2. Discharge by Sub347 `reduced810Form272_variant` -/

/-- **`hRed273` discharged**: exactly Sub347
`reduced810Form272_variant` (Sub347Red810.lean:2302-2330). The
premises match `Reduced810Form273` verbatim (bounded-`p` forms,
`3 ≤ pᵢ`; the ∀-`p` forms of the old `Reduced810Form270` are
false, Sub315 `not_forall_alignment810_268`, and are not used).
No extra hypotheses. -/
theorem hRed273_of_variant : Reduced810Form273 :=
  Erdos787Analytic.Sub347Red810.reduced810Form272_variant

/-! ## §3. Domination of the variant constants by `Cp271/Cs271`
at the strong threshold -/

/-- `R/r' ≤ R` for `1 ≤ r' ≤ R` (real casts). -/
theorem div_le_self273 {R r' : ℕ} (hr' : 1 ≤ r') (_hrR : r' ≤ R) :
    (R : ℝ) / (r' : ℝ) ≤ (R : ℝ) := by
  have hr'1R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
  have hr'posR : (0 : ℝ) < (r' : ℝ) := by linarith
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hr'posR]
  calc (R : ℝ) = (R : ℝ) * 1 := by ring
    _ ≤ (R : ℝ) * (r' : ℝ) := mul_le_mul_of_nonneg_left hr'1R hRnn

/-- `log₂(R/r') ≤ log₂(1024·R·T271Strong273 R)`: `R/r' ≤ R ≤
1024·R·T` since `T271Strong273 R ≥ 128` (Sub343
`T271Strong273_ge_128_274`) and `r' ≥ 1`. -/
theorem logb2_div_le_1024_mul273 {R r' : ℕ} (hr' : 1 ≤ r') (hrR : r' ≤ R) :
    Real.logb 2 ((R : ℝ) / (r' : ℝ))
      ≤ Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) := by
  have hr'1R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
  have hr'posR : (0 : ℝ) < (r' : ℝ) := by linarith
  have hRposR : (0 : ℝ) < (R : ℝ) := by
    have hle : (r' : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
    linarith
  have hT128 : (128 : ℝ) ≤ T271Strong273 R := T271Strong273_ge_128_274 R
  have hR_le : (R : ℝ) ≤ 1024 * (R : ℝ) * T271Strong273 R := by
    have h1024T : (1 : ℝ) ≤ 1024 * T271Strong273 R := by linarith
    calc (R : ℝ) = (R : ℝ) * 1 := by ring
      _ ≤ (R : ℝ) * (1024 * T271Strong273 R) :=
          mul_le_mul_of_nonneg_left h1024T hRposR.le
      _ = 1024 * (R : ℝ) * T271Strong273 R := by ring
  exact Real.logb_le_logb_of_le (by norm_num) (div_pos hRposR hr'posR)
    (le_trans (div_le_self273 hr' hrR) hR_le)

/-- **Cp domination**: `Cp272_512 R r' ≤ Cp271 R (T271Strong273 R)`
(Sub331 `Cp271 r T = Cp810 (1/512) + 2·log₂(1024·r·T) + 1`,
Sub331Prop810V3.lean:274-275; Sub347 `Cp272_512` at
Sub347Red810.lean:2274-2276 with the same Sub313 `Cp810 (1/512)`).
The `+1` slack is not even needed. -/
theorem Cp272_512_le_Cp271Strong273 {R r' : ℕ} (hr' : 1 ≤ r') (hrR : r' ≤ R) :
    Erdos787Analytic.Sub347Red810.Cp272_512 R r'
      ≤ Cp271 R (T271Strong273 R) := by
  have hlog := logb2_div_le_1024_mul273 hr' hrR (R := R) (r' := r')
  unfold Erdos787Analytic.Sub347Red810.Cp272_512 Cp271
  linarith [hlog]

/-- `log₂(2048·T271Strong273 R) = 11 + log₂(T271Strong273 R)`. -/
theorem logb2_2048_mul_T271Strong273 (R : ℕ) :
    Real.logb 2 (2048 * T271Strong273 R)
      = 11 + Real.logb 2 (T271Strong273 R) := by
  have hTpos : (0 : ℝ) < T271Strong273 R := T271Strong273_pos273 R
  have h2048 : Real.logb 2 (2048 : ℝ) = 11 := by
    rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [Real.logb_mul (by norm_num : (2048 : ℝ) ≠ 0) hTpos.ne', h2048]

/-- `log₂(1024·R·T271Strong273 R) = 10 + log₂R + log₂(T271Strong273 R)`. -/
theorem logb2_1024_mul_T271Strong273 {R : ℕ} (hR : 0 < R) :
    Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R)
      = 10 + Real.logb 2 (R : ℝ) + Real.logb 2 (T271Strong273 R) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hTpos : (0 : ℝ) < T271Strong273 R := T271Strong273_pos273 R
  have h1024 : Real.logb 2 (1024 : ℝ) = 10 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  calc Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R)
      = Real.logb 2 (1024 * (R : ℝ)) + Real.logb 2 (T271Strong273 R) :=
        Real.logb_mul (mul_ne_zero (by norm_num) hRpos.ne') hTpos.ne'
    _ = (Real.logb 2 (1024 : ℝ) + Real.logb 2 (R : ℝ))
          + Real.logb 2 (T271Strong273 R) := by
        rw [Real.logb_mul (by norm_num : (1024 : ℝ) ≠ 0) hRpos.ne']
    _ = 10 + Real.logb 2 (R : ℝ) + Real.logb 2 (T271Strong273 R) := by
        rw [h1024]

/-- **Cs domination**: `Cs272_512 R r' ≤ Cs271 R (T271Strong273 R)`
(Sub331 `Cs271 r T = Cs810 (1/512) + log₂(1024·r·T) + 1` — one log
term, Sub331Prop810V3.lean:278-279). Unlike Cp, `2·log₂(R/r') ≤
log₂(1024·R·T) + 1` does **not** follow from `T ≥ 1`, `r' ≥ 1`
alone (abstractly false for `T = 1`, `r' = 1`, `R > 2048`); it uses
Sub343 `T271Strong273 R ≥ 16385·(R+1)` (`T271Strong273_ge_16385_mul274`),
giving `log₂(R/r') ≤ log₂R ≤ log₂(2048·T) = 11 + log₂T`, whence
`2·log₂(R/r') ≤ log₂R + 11 + log₂T = log₂(1024·R·T) + 1`. -/
theorem Cs272_512_le_Cs271Strong273 {R r' : ℕ} (hr' : 1 ≤ r') (hrR : r' ≤ R) :
    Erdos787Analytic.Sub347Red810.Cs272_512 R r'
      ≤ Cs271 R (T271Strong273 R) := by
  have hr'posR : (0 : ℝ) < (r' : ℝ) := by
    have h1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
    linarith
  have hRposR : (0 : ℝ) < (R : ℝ) := by
    have hle : (r' : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
    linarith
  have hdivpos : (0 : ℝ) < (R : ℝ) / (r' : ℝ) := div_pos hRposR hr'posR
  have hL1_le_R : Real.logb 2 ((R : ℝ) / (r' : ℝ)) ≤ Real.logb 2 (R : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hdivpos (div_le_self273 hr' hrR)
  have hTge : (16385 : ℝ) * ((R : ℝ) + 1) ≤ T271Strong273 R :=
    T271Strong273_ge_16385_mul274 R
  have hRle2048T : (R : ℝ) ≤ 2048 * T271Strong273 R := by
    have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
    linarith [hTge, hRnn]
  have hRle11T : Real.logb 2 (R : ℝ)
      ≤ 11 + Real.logb 2 (T271Strong273 R) := by
    have h : Real.logb 2 (R : ℝ) ≤ Real.logb 2 (2048 * T271Strong273 R) :=
      Real.logb_le_logb_of_le (by norm_num) hRposR hRle2048T
    rwa [logb2_2048_mul_T271Strong273 R] at h
  have hL1_le_11T : Real.logb 2 ((R : ℝ) / (r' : ℝ))
      ≤ 11 + Real.logb 2 (T271Strong273 R) := le_trans hL1_le_R hRle11T
  have hLb1024 := logb2_1024_mul_T271Strong273 (R := R) (by omega)
  unfold Erdos787Analytic.Sub347Red810.Cs272_512 Cs271
  linarith [hL1_le_R, hL1_le_11T, hLb1024]

/-- Cp domination at Sub343's `Cp271S274 R = Cp271 R (T271Strong273 R)`. -/
theorem Cp272_512_le_Cp271S274 {R r' : ℕ} (hr' : 1 ≤ r') (hrR : r' ≤ R) :
    Erdos787Analytic.Sub347Red810.Cp272_512 R r' ≤ Cp271S274 R :=
  Cp272_512_le_Cp271Strong273 hr' hrR

/-- Cs domination at Sub343's `Cs271S274 R`. -/
theorem Cs272_512_le_Cs271S274 {R r' : ℕ} (hr' : 1 ≤ r') (hrR : r' ≤ R) :
    Erdos787Analytic.Sub347Red810.Cs272_512 R r' ≤ Cs271S274 R :=
  Cs272_512_le_Cs271Strong273 hr' hrR

/-- Cp domination by Sub343's `d0`-dependent `Cprog274 K63 d0`
(Sub343D12Uncond.lean:271-272, via `Cp271S274_le_Cprog274` there,
lines 281-286) for `R ≤ Rbound270 K63 (d0+2)`. -/
theorem Cp272_512_le_Cprog274_273 {K63 : ℕ} {d0 : ℝ} {R r' : ℕ}
    (hr' : 1 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Erdos787Analytic.Sub347Red810.Cp272_512 R r' ≤ Cprog274 K63 d0 :=
  le_trans (Cp272_512_le_Cp271Strong273 hr' hrR)
    (Cp271S274_le_Cprog274 (by omega) hRbound)

/-- Cs domination by Sub343's `d0`-dependent `Csize274 K63 d0`. -/
theorem Cs272_512_le_Csize274_273 {K63 : ℕ} {d0 : ℝ} {R r' : ℕ}
    (hr' : 1 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Erdos787Analytic.Sub347Red810.Cs272_512 R r' ≤ Csize274 K63 d0 :=
  le_trans (Cs272_512_le_Cs271Strong273 hr' hrR)
    (Cs271S274_le_Csize274 (by omega) hRbound)

/-- Cp per-rank coefficient bound of Sub343 `kmExponent12_uncond274`
(lines 347-356): `Cp272_512 R r' ≤ CpCoefS272 K63 40·(d0+2)`. -/
theorem Cp272_512_le_CpCoef273 {K63 : ℕ} {d0 : ℝ} {R r' : ℕ}
    (hd0 : 0 ≤ d0) (hr' : 1 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Erdos787Analytic.Sub347Red810.Cp272_512 R r'
      ≤ CpCoefS272 K63 40 * (d0 + 2) :=
  le_trans (Cp272_512_le_Cp271Strong273 hr' hrR)
    (Cp271S274_le_coef274 hd0 (by omega) hRbound)

/-- Cs per-rank coefficient bound of `kmExponent12_uncond274`. -/
theorem Cs272_512_le_CsCoef273 {K63 : ℕ} {d0 : ℝ} {R r' : ℕ}
    (hd0 : 0 ≤ d0) (hr' : 1 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2)) :
    Erdos787Analytic.Sub347Red810.Cs272_512 R r'
      ≤ CsCoefS272 K63 40 * (d0 + 2) :=
  le_trans (Cs272_512_le_Cs271Strong273 hr' hrR)
    (Cs271S274_le_coef274 hd0 (by omega) hRbound)

/-! ## §4. Consumption: variant outcome at `Cprog274/Csize274` -/

/-- **`Outcome270` monotonicity** in the constants (analogue of
Sub313B2 `outcome_mono` for `Prop810Outcome810`): larger
`Cp, Cs` weaken the many-progressions factor and the size
requirement. -/
theorem outcome270_mono273 {r' : ℕ} {Ns' : Fin r' → ℕ}
    {A' : Finset (Fin r' → ℤ)} {ε δ : ℝ} {Cp Cp' Cs Cs' : ℝ}
    (hr1 : 1 ≤ r') (hCp : Cp ≤ Cp') (hCs : Cs ≤ Cs')
    (h : Outcome270 Ns' A' ε δ Cp Cs) :
    Outcome270 Ns' A' ε δ Cp' Cs' := by
  have hrR : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr1
  have hfacp : (r' : ℝ) ^ (-(Cp' * (r' : ℝ))) ≤ (r' : ℝ) ^ (-(Cp * (r' : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hrR
    have hmul : Cp * (r' : ℝ) ≤ Cp' * (r' : ℝ) :=
      mul_le_mul_of_nonneg_right hCp (Nat.cast_nonneg _)
    linarith
  have hfacs : (r' : ℝ) ^ (-(Cs' * (r' : ℝ))) ≤ (r' : ℝ) ^ (-(Cs * (r' : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hrR
    have hmul : Cs * (r' : ℝ) ≤ Cs' * (r' : ℝ) :=
      mul_le_mul_of_nonneg_right hCs (Nat.cast_nonneg _)
    linarith
  unfold Outcome270 at h ⊢
  rcases h with hmany | hrest
  · left
    refine le_trans ?_ hmany
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfacp (density261_nonneg _ _))
      (by positivity)
  · right
    obtain ⟨r'', Ns'', A'', φ, hsub, hφbox, hφfree, hr''le, hsize, hbranch⟩ := hrest
    refine ⟨r'', Ns'', A'', φ, hsub, hφbox, hφfree, hr''le, ?_, hbranch⟩
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_right hfacs (Nat.cast_nonneg _)

/-- **`hRed273_consumption`**: a variant outcome at reduced rank
`r'` and δ-rank `R ≤ Rbound270 K63 (d0+2)` implies the `Outcome270`
at Sub343's `d0`-dependent constants `Cprog274 K63 d0` /
`Csize274 K63 d0` (chain: variant constants ≤ `Cp271S274 R`/
`Cs271S274 R` by §3, ≤ `Cprog274/Csize274` by Sub343
`Cp271S274_le_Cprog274`/`Cs271S274_le_Csize274`, monotonicity by
`outcome270_mono273`). This is the amended analogue of Sub342's
`hProp810_272_of_record` domination step
(`outcome_mono (h.hCpDom270 ...) (h.hCsDom270 ...)`), at the
`Outcome270` interface where `hRed272`/`hRed273` is consumed. -/
theorem hRed273_consumption {K63 : ℕ} {d0 : ℝ} {r' R : ℕ}
    {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
    (hr'2 : 2 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hvar : Outcome270 Ns' A' (1 / 512) (delta269 R)
      (Erdos787Analytic.Sub347Red810.Cp272_512 R r')
      (Erdos787Analytic.Sub347Red810.Cs272_512 R r')) :
    Outcome270 Ns' A' (1 / 512) (delta269 R)
      (Cprog274 K63 d0) (Csize274 K63 d0) :=
  outcome270_mono273 (by omega)
    (Cp272_512_le_Cprog274_273 (by omega) hrR hRbound)
    (Cs272_512_le_Csize274_273 (by omega) hrR hRbound) hvar

/-- **End-to-end premises form**: the bounded-`p` premises of
`Reduced810Form273` at `(r', R)`, with `R ≤ Rbound270 K63 (d0+2)`,
give the `Outcome270` at `Cprog274/Csize274 (d0)` — discharge
(§2) followed by consumption (above), no remaining
`hRed`-hypothesis. -/
theorem hRed273_consumption_of_premises {K63 : ℕ} {d0 : ℝ} {r' R : ℕ}
    {Ns' : Fin r' → ℕ} {A' : Finset (Fin r' → ℤ)}
    (hr'2 : 2 ≤ r') (hrR : r' ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hsub : A' ⊆ box261 Ns')
    (hprime : Erdos787Analytic.Sub307Prop810.PrimeSupply810
      (Erdos787Analytic.Sub324PrimeSmall.delta269 R) Ns')
    (hsmooth : ∀ p : Fin r' → ℕ,
      (∀ i, Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ) / 2
          ≤ (p i : ℝ)
        ∧ (p i : ℝ)
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ)) →
      (∀ i, (p i : ℝ) + 1
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      Erdos787Analytic.Sub307Prop810.SmoothingInput810
        (Erdos787Analytic.Sub324PrimeSmall.delta269 R) (1 / 512) Ns' A' p)
    (halign : ∀ p : Fin r' → ℕ,
      (∀ i, Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ) / 2
          ≤ (p i : ℝ)
        ∧ (p i : ℝ)
          ≤ Erdos787Analytic.Sub324PrimeSmall.delta269 R * (Ns' i : ℝ)) →
      (∀ i, 3 ≤ p i) →
      Erdos787Analytic.Sub307Prop810.AlignmentInput810
        (Erdos787Analytic.Sub324PrimeSmall.delta269 R) p) :
    Outcome270 Ns' A' (1 / 512) (delta269 R)
      (Cprog274 K63 d0) (Csize274 K63 d0) :=
  hRed273_consumption hr'2 hrR hRbound
    (hRed273_of_variant hr'2 hrR hsub hprime hsmooth halign)

/-- Diagonal conversion: `Outcome270` at `δ = delta269 r` is
`Prop810Outcome810` at rank `r` (the nice-branch `δ` agrees:
`delta269 r = (1/512)/(2r)` by definition). -/
theorem outcome270_to_prop810_diag273 {r : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} {Cp Cs : ℝ}
    (h : Outcome270 Ns A (1 / 512) (delta269 r) Cp Cs) :
    Prop810Outcome810 Ns A (1 / 512) Cp Cs := by
  have hδ : Erdos787Analytic.Sub324PrimeSmall.delta269 r
      = (1 / 512) / (2 * (r : ℝ)) := rfl
  unfold Erdos787Analytic.Sub331Prop810V3.Outcome270 at h
  unfold Prop810Outcome810
  rcases h with hm | hrest
  · exact Or.inl hm
  · obtain ⟨r'', Ns'', A'', φ, hsub, hφbox, hφfree, hrle, hsize, hbranch⟩ := hrest
    refine Or.inr ⟨r'', Ns'', A'', φ, hsub, hφbox, hφfree, hrle, hsize, ?_⟩
    rcases hbranch with ⟨hden, hNice⟩ | hinc
    · refine Or.inl ⟨hden, ?_⟩
      rwa [hδ] at hNice
    · exact Or.inr hinc

/-- **Diagonal consumption (`step270` form)**: when the reduced
rank equals the δ-rank (`r' = R`, e.g. no coordinates dropped),
the consumed variant outcome is a `Prop810Outcome810` at
`Cprog274/Csize274 (d0)` — the exact form Sub342 `step270`
destructures (Sub342Capstone2.lean:1579-1591) after
`hProp810_272_of_record`. The general dropped-coordinate case
(`r' < R`) additionally needs the `hProp810_272` factor transfer
re-proved at the variant constants; see report. -/
theorem hRed273_consumption_prop810_diag {K63 : ℕ} {d0 : ℝ} {R : ℕ}
    {Ns : Fin R → ℕ} {A : Finset (Fin R → ℤ)}
    (hR2 : 2 ≤ R)
    (hRbound : (R : ℝ) ≤ Rbound270 K63 (d0 + 2))
    (hvar : Outcome270 Ns A (1 / 512) (delta269 R)
      (Erdos787Analytic.Sub347Red810.Cp272_512 R R)
      (Erdos787Analytic.Sub347Red810.Cs272_512 R R)) :
    Prop810Outcome810 Ns A (1 / 512) (Cprog274 K63 d0) (Csize274 K63 d0) :=
  outcome270_to_prop810_diag273
    (hRed273_consumption hR2 (le_refl R) hRbound hvar)

end Erdos787Analytic.Sub348Red273

#print axioms Erdos787Analytic.Sub348Red273.hRed273_of_variant
#print axioms Erdos787Analytic.Sub348Red273.Cp272_512_le_Cp271Strong273
#print axioms Erdos787Analytic.Sub348Red273.Cs272_512_le_Cs271Strong273
#print axioms Erdos787Analytic.Sub348Red273.Cp272_512_le_Cprog274_273
#print axioms Erdos787Analytic.Sub348Red273.hRed273_consumption
#print axioms Erdos787Analytic.Sub348Red273.hRed273_consumption_of_premises
#print axioms Erdos787Analytic.Sub348Red273.hRed273_consumption_prop810_diag
