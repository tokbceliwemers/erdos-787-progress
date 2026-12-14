import Erdos787Analytic.Sub376RothDichotomy

/-!
# Sub282: PackagingInput281 audit and amended Packaging282

Scratch only: `C:\Temp\opencode\sub282_packaging.lean` (+ report
`C:\Temp\opencode\sub282_packaging.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify with `lake env lean C:\Temp\opencode\sub282_packaging.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub380Packaging`.

## Verbatim target (Sub376RothDichotomy.lean, lines 244-260, 830-838)

`Packaging281`: `∃ tt A', A' ⊆ box261 tt ∧ |A'| = |translateBack272
(A.image (castP276 p)) (bohrSet D' ρ') x| ∧ |box261 tt| = |bohrSet D' ρ'|
∧ midCount261 A' ≤ midCount261 A`.

`Bsize281 Csize C10 Cd2 Cr d0 Ns B'`: `2^{-(loss270 Csize C10 Cd2 Cr d0 1)}
* |box261 Ns| ≤ |B'|`.

`PackagingInput281`: the conjunction for **all** `d0 ≥ 0`, all rank-1
configs with `2^{-d0} ≤ μ`, all primes `p ∈ (2N, (5/2)N]`, and **all**
`D', ρ', x` (no sign hypotheses on the constants, no restriction on
`ρ'`, no dissociated/spectrum hypothesis on `D'`).

## Verdict

`PackagingInput281` as stated is **false**: `not_packagingInput281_zero282`
below (zero constants, `d0 = 0`, `N = 3`, `A = box`, `p = 7`,
`D' = {0}`, `ρ' = -1`, so `bohrSet D' ρ' = ∅` and Bsize281 reads
`(3/2) ≤ 0`).  The same obstruction works for any constants at `ρ' = 0`
with a nonzero character (`|B'| = 1`, `N` large) and for negative
constants.  The defect is the unrestricted quantifiers, not `tt`:
`StepProps270` (Sub361 lines 228-235) imposes no `tt ≤ Ns` constraint.

The suggested compression construction (order-enumerate the piece and
reindex to `1..m`) proves the cardinality, box-size and density
clauses, but **not** the midCount clause in general:
`midCount_strictMono_compression282` shows reindexing
`{1,2,4,8}` to `{1,2,3,4}` raises `midCount261` from `4` to `8`.
Hence the amended packaging `Packaging282` drops the midCount clause
(and records density explicitly), and the successor is stated as
`StepProps270NoMid282` (all StepProps270 fields except midpoint
monotonicity).  The Bsize clause is proved under the Sanders/Chang
hypotheses actually arising in Sub293 (`ρ' = 1/(4(|D'|+1))`, `D'`
dissociated in the `1/4`-large spectrum of the cast set) with the
record-scale lower bound `1000 ≤ C10` (the KmInputs277 record has
`2·K63 ≤ C10` with `K63` far larger).

Main results: `not_packagingInput281_zero282` (verbatim input false),
`packaging282_of_any` (card/box/density packaging for every piece),
`bsize282_sanders` (Bsize281 from Bohr size + Chang + loss bound),
`amended281` (Packaging282 ∧ Bsize281 under the Sanders hypotheses),
`step270NoMid_of_packaging282` (successor modulo the midCount field).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub333Rank1Succ
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub357RothInput
open Erdos787Analytic.Sub376RothDichotomy

namespace Erdos787Analytic.Sub380Packaging

/-! ## §0. Small utilities -/

/-- Crude `log₂` bound: `log₂ X ≤ 2X` for `X > 0` (`log X ≤ X`,
`log 2 ≥ 1/2`; Sub363 `logb2_le_two_mul278` restated locally). -/
theorem logb2_le_two_mul282 {X : ℝ} (hX : 0 < X) :
    Real.logb 2 X ≤ 2 * X := by
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogX : Real.log X ≤ X :=
    le_trans (Real.log_le_sub_one_of_pos hX) (by linarith)
  unfold Real.logb
  rw [div_le_iff₀ hlog2pos]
  have hmul : (2 * X) * (1 / 2 : ℝ) ≤ (2 * X) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2half (by positivity)
  linarith [hlogX, hmul]

/-- A negative radius Bohr set at `{0}` is empty: the `0` character
contributes `‖1 - 1‖ = 0 ≤ ρ'`, impossible for `ρ' = -1`. -/
theorem bohrSet_singleton_zero_neg282 {p : ℕ} [NeZero p] :
    bohrSet ({0} : Finset (AddChar (ZMod p) ℂ)) (-1 : ℝ) = ∅ := by
  ext t
  constructor
  · intro ht
    have h0 := (mem_bohrSet.mp ht) 0 (Finset.mem_singleton_self 0)
    have h1 : ((0 : AddChar (ZMod p) ℂ) t) = 1 := by simp
    rw [h1] at h0
    simp only [sub_self, norm_zero] at h0
    norm_num at h0
  · intro ht
    exact absurd ht (Finset.notMem_empty t)

/-! ## §1. The verbatim `PackagingInput281` is false -/

/-- **Counterexample to the verbatim input.**  At zero constants,
`d0 = 0`, `Ns ≡ 3`, `A = box261 Ns` (so `μ = 1`), `p = 7`,
`D' = {0}`, `ρ' = -1`, `x = 0`: `loss270 0 0 0 0 0 1 = 1`,
`|box261 Ns| = 3`, `|bohrSet D' ρ'| = 0`, so `Bsize281` is
`(1/2) * 3 ≤ 0`.  Hence `PackagingInput281` (which quantifies over
all `ρ' ∈ ℝ` and all constants) cannot hold. -/
theorem not_packagingInput281_zero282 :
    ¬ PackagingInput281 (Csize := 0) (C10 := 0) (Cd2 := 0) (Cr := 0) := by
  intro h
  haveI : NeZero 7 := ⟨by norm_num⟩
  have hdens : (2 : ℝ) ^ (-(0 : ℝ))
      ≤ density261 (box261 (fun _ : Fin 1 => 3)) (box261 (fun _ : Fin 1 => 3)) := by
    simp [density261, card_box261_one274]
  obtain ⟨-, hB⟩ := h (d0 := 0) (by norm_num)
    (Ns := fun _ : Fin 1 => 3) (A := box261 (fun _ : Fin 1 => 3))
    (Finset.Subset.refl _) hdens (p := 7) (by norm_num) (by norm_num)
    ({0} : Finset (AddChar (ZMod 7) ℂ)) (-1 : ℝ) 0
  rw [bohrSet_singleton_zero_neg282] at hB
  unfold Bsize281 at hB
  norm_num [Erdos787Analytic.Sub361Capstone6.loss270, card_box261_one274] at hB

/-! ## §2. Amended packaging (cardinality / box / density clauses) -/

/-- **Amended packaging `Packaging282`**: Sub376 `Packaging281` with
the midpoint clause deleted and the density clause recorded
(it follows from the two cardinality clauses).  The deletion is
forced: strict-monotone reindexing to an initial segment can
increase `midCount261` (§4). -/
def Packaging282 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) : Prop :=
  ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
    A' ⊆ box261 tt ∧
    (A'.card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ) ∧
    ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ) ∧
    density261 A' (box261 tt)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x

/-- **Packaging282 holds for every piece, with no hypotheses.**
Take `tt ≡ |B'|` and `A' := box261 (fun _ => m)`,
`m := |translateBack272 S B' x|`: the canonical compressed
representative `{1, …, m}` (the points supplied by any strict
order-enumeration of the piece, e.g. `Finset.orderEmbOfFin` of its
first-coordinate finset, reindexed by rank).  It has `m` points,
`m ≤ |B'|` since `translateBack272 ⊆ B'`, so `A' ⊆ box261 tt`,
and `density261 A' (box261 tt) = m / |B'| = dens127` by
`dens127_eq_translateBack272`.  No `tt ≤ Ns`-side condition is
needed (or imposed by StepProps270). -/
theorem packaging282_of_any {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    Packaging282 (A := A) D' ρ' x := by
  classical
  set B' : Finset (ZMod p) := bohrSet D' ρ' with hB'def
  set m : ℕ := (translateBack272 (A.image (castP276 p)) B' x).card with hmdef
  have hmL : m ≤ B'.card :=
    Finset.card_le_card (translateBack272_subset272 _ _ _)
  have hA'card : (box261 (fun _ : Fin 1 => m)).card = m :=
    card_box261_one274 _
  have hboxcard : (box261 (fun _ : Fin 1 => B'.card)).card = B'.card :=
    card_box261_one274 _
  refine ⟨fun _ => B'.card, box261 (fun _ => m), ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [mem_box261] at ha ⊢
    intro i
    exact ⟨(ha i).1, le_trans (ha i).2 (by exact_mod_cast hmL)⟩
  · rw [hA'card]
  · rw [hboxcard]
  · unfold density261
    rw [hA'card, hboxcard, dens127_eq_translateBack272]

/-! ## §3. Bsize281 under the Sanders/Chang hypotheses -/

/-- **Bsize281 for Sanders pieces.**  Hypotheses are those of the
Sub293 parametrized step consumed by Sub376: `D'` dissociated and
contained in the `1/4`-large spectrum of `S = cast(A)` (the dom-case
`E = Spec_{1/4} ∖ {0}`; for the off-spectrum step Chang at `1/4`
does not apply), `ρ' = 1 / (4(|D'| + 1))`, `p ∈ (2N, (5/2)N]`, and
the record-scale constant bound `1000 ≤ C10`, `0 ≤ Cd2, Cr`
(KmInputs277 has `2·K63 ≤ C10`, `2 ≤ Cd2`, `0 ≤ Cr`).

Arithmetic: Chang (`card_mul_sq_le_two_mul_log_of_dissociated` at
`η = 1/4`) gives `|D'|/16 ≤ 2 log(p/|S|)`; `α = |S|/p ≥ (2/5)·2^{-d0}`
(from `μ ≥ 2^{-d0}` and `p ≤ (5/2)N`) gives `log(p/|S|) ≤ d0 + 2`,
hence `|D'| ≤ 32(d0+2)`.  Bohr size
(`pow_card_mul_le_card_bohrSet`, BohrSets:244) gives
`|B'| ≥ (ρ'/10)^{|D'|} p = p / (40(|D'|+1))^{|D'|}`, and
`|D'|·log₂(40(|D'|+1)) ≤ 32(d0+2)(11 + 2(d0+2)) ≤ 1000(d0+2)^{10} + 2
≤ loss270 + 1`, so `|B'| ≥ 2^{-(loss270+1)} p ≥ 2^{-loss270} N`. -/
theorem bsize282_sanders {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    {D' : Finset (AddChar (ZMod p) ℂ)} (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    {ρ' : ℝ} (hρ'eq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) :
    Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') := by
  classical
  obtain ⟨hNpos, hAne⟩ := config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  have hScard : (A.image (castP276 p)).card = A.card :=
    card_castP276 hsub hpgt
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hAne
  have hμeq : density261 A (box261 Ns) = (A.card : ℝ) / (Ns 0 : ℝ) := by
    unfold density261
    rw [card_box261_one274]
  -- `N ≤ 2^{d0} · |A|` from `2^{-d0} ≤ μ = |A| / N`.
  have hAN : (2 : ℝ) ^ (-d0) * (Ns 0 : ℝ) ≤ (A.card : ℝ) := by
    have hh := hdens
    rw [hμeq] at hh
    exact (le_div_iff₀ hNposR).mp hh
  have hpowinv : (2 : ℝ) ^ d0 * (2 : ℝ) ^ (-d0) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hNA : (Ns 0 : ℝ) ≤ (2 : ℝ) ^ d0 * (A.card : ℝ) := by
    calc (Ns 0 : ℝ) = (2 : ℝ) ^ d0 * ((2 : ℝ) ^ (-d0) * (Ns 0 : ℝ)) := by
          rw [← mul_assoc, hpowinv, one_mul]
      _ ≤ (2 : ℝ) ^ d0 * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hAN
            (Real.rpow_nonneg (by norm_num) _)
  -- `p / |S| ≤ (5/2) · 2^{d0}` and its logarithm.
  have hpAle : (p : ℝ) / (A.card : ℝ) ≤ (5 / 2) * (2 : ℝ) ^ d0 := by
    rw [div_le_iff₀ hAposR]
    calc (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 := hp25
      _ ≤ 5 * ((2 : ℝ) ^ d0 * (A.card : ℝ)) / 2 := by linarith [hNA]
      _ = ((5 / 2) * (2 : ℝ) ^ d0) * (A.card : ℝ) := by ring
  have hlogple : Real.log ((p : ℝ) / (A.card : ℝ)) ≤ d0 + 2 := by
    calc Real.log ((p : ℝ) / (A.card : ℝ))
        ≤ Real.log ((5 / 2) * (2 : ℝ) ^ d0) :=
          Real.log_le_log (div_pos hpposR hAposR) hpAle
      _ = Real.log (5 / 2) + d0 * Real.log 2 := by
          rw [Real.log_mul (by norm_num)
            (Real.rpow_pos_of_pos (by norm_num) d0).ne',
            Real.log_rpow (by norm_num)]
      _ ≤ 2 + d0 := by
          have h1 : Real.log (5 / 2 : ℝ) ≤ 2 := by
            have hh := Real.log_le_sub_one_of_pos
              (show (0 : ℝ) < 5 / 2 by norm_num)
            linarith
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have h3 : d0 * Real.log 2 ≤ d0 := by
            have hh := mul_le_mul_of_nonneg_left h2 hd0
            simpa using hh
          linarith
      _ = d0 + 2 := by ring
  -- Chang at `η = 1/4`: `|D'| ≤ 32 (d0 + 2)`.
  have hChang := card_mul_sq_le_two_mul_log_of_dissociated hSne hDdis
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) hDspec
  rw [ZMod.card p, hScard] at hChang
  have hdle : (D'.card : ℝ) ≤ 32 * (d0 + 2) := by
    norm_num at hChang
    linarith [hChang, hlogple]
  have hdnn : (0 : ℝ) ≤ (D'.card : ℝ) := Nat.cast_nonneg _
  -- Radius facts and the Bohr size lower bound.
  have hρ'pos : 0 < ρ' := by rw [hρ'eq]; positivity
  have hρ'le2 : ρ' ≤ 2 := by
    rw [hρ'eq]
    have h1 : (1 : ℝ) / (4 * ((D'.card : ℝ) + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [hdnn])
    linarith
  have hsize0 := pow_card_mul_le_card_bohrSet (Γ := D') (ρ := ρ')
    hρ'pos.le hρ'le2
  rw [ZMod.card p] at hsize0
  -- Loss lower bound at `r = 1`.
  have hlossge : (1000 : ℝ) * (d0 + 2) ^ 10 + 1
      ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 := by
    rw [loss361_eq_loss269281, loss269_one_eq274]
    have ht1 : (1000 : ℝ) * (d0 + 2) ^ 10 ≤ C10 * (d0 + 2) ^ 10 :=
      mul_le_mul_of_nonneg_right hC10 (pow_nonneg (by linarith) 10)
    have ht2 : (0 : ℝ) ≤ Cd2 * (d0 + 2) ^ 2 * 2 :=
      mul_nonneg (mul_nonneg hCd2 (pow_nonneg (by linarith) 2)) (by norm_num)
    have ht3 : (0 : ℝ) ≤ Cr * 2 := mul_nonneg hCr (by norm_num)
    linarith
  -- `|D'| · log₂(40(|D'|+1)) ≤ loss270 + 1`.
  have hDd : (2 : ℝ) ≤ d0 + 2 := by linarith
  have hlogargnn : (0 : ℝ) ≤ Real.logb 2 (40 * ((D'.card : ℝ) + 1)) :=
    Real.logb_nonneg (by norm_num) (by linarith [hdnn])
  have h1320 : Real.logb 2 (1320 : ℝ) ≤ 11 := by
    calc Real.logb 2 (1320 : ℝ) ≤ Real.logb 2 (2048 : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 11 := by
          rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
  have hlogDd : Real.logb 2 (d0 + 2) ≤ 2 * (d0 + 2) :=
    logb2_le_two_mul282 (by linarith)
  have hlogargle : Real.logb 2 (40 * ((D'.card : ℝ) + 1)) ≤ 11 + 2 * (d0 + 2) := by
    calc Real.logb 2 (40 * ((D'.card : ℝ) + 1))
        ≤ Real.logb 2 (1320 * (d0 + 2)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith [hdnn])
            (by linarith [hdle, hDd])
      _ = Real.logb 2 (1320 : ℝ) + Real.logb 2 (d0 + 2) :=
          Real.logb_mul (by norm_num) (by linarith)
      _ ≤ 11 + 2 * (d0 + 2) := add_le_add h1320 hlogDd
  have hprod : (D'.card : ℝ) * Real.logb 2 (40 * ((D'.card : ℝ) + 1))
      ≤ (32 * (d0 + 2)) * (11 + 2 * (d0 + 2)) :=
    mul_le_mul hdle hlogargle hlogargnn (by linarith [hd0])
  have hDd8 : (256 : ℝ) ≤ (d0 + 2) ^ 8 := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (d0 + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) hDd 8
  have hDd9 : (512 : ℝ) ≤ (d0 + 2) ^ 9 := by
    calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
      _ ≤ (d0 + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) hDd 9
  have hA256 : (256 : ℝ) * (d0 + 2) ^ 2 ≤ (d0 + 2) ^ 10 := by
    calc (256 : ℝ) * (d0 + 2) ^ 2 ≤ (d0 + 2) ^ 8 * (d0 + 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hDd8 (pow_nonneg (by linarith) 2)
      _ = (d0 + 2) ^ 10 := by ring
  have hB512 : (512 : ℝ) * (d0 + 2) ≤ (d0 + 2) ^ 10 := by
    calc (512 : ℝ) * (d0 + 2) ≤ (d0 + 2) ^ 9 * (d0 + 2) :=
          mul_le_mul_of_nonneg_right hDd9 (by linarith)
      _ = (d0 + 2) ^ 10 := by ring
  have hpoly : (32 * (d0 + 2)) * (11 + 2 * (d0 + 2))
      ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 + 1 := by
    have hexpand : (32 * (d0 + 2)) * (11 + 2 * (d0 + 2))
        = 64 * (d0 + 2) ^ 2 + 352 * (d0 + 2) := by ring
    rw [hexpand]
    linarith [hA256, hB512, hlossge]
  have hlogbloss : (D'.card : ℝ) * Real.logb 2 (40 * ((D'.card : ℝ) + 1))
      ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 + 1 :=
    le_trans hprod hpoly
  -- Exponentiate: `(40(|D'|+1))^{|D'|} ≤ 2^{loss270+1}`.
  have hXnn : (0 : ℝ) < 40 * ((D'.card : ℝ) + 1) := by linarith [hdnn]
  have hkey : (40 * ((D'.card : ℝ) + 1)) ^ D'.card
      ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1 + 1) := by
    have hlogpow : Real.logb 2 ((40 * ((D'.card : ℝ) + 1)) ^ D'.card)
        ≤ Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 1 + 1 := by
      rw [Real.logb_pow]
      exact hlogbloss
    exact (Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hXnn _)).mp hlogpow
  have hInv : (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
        Csize C10 Cd2 Cr d0 1 + 1))
      ≤ ((40 * ((D'.card : ℝ) + 1)) ^ D'.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (pow_pos hXnn _) hkey
  have hρ'10 : ρ' / 10 = (40 * ((D'.card : ℝ) + 1))⁻¹ := by
    have hd1 : ((D'.card : ℝ) + 1) ≠ 0 := by positivity
    rw [hρ'eq]
    field_simp
    ring
  have hρ'pow : (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
        Csize C10 Cd2 Cr d0 1 + 1)) ≤ (ρ' / 10) ^ D'.card := by
    rw [hρ'10, inv_pow]
    exact hInv
  -- Assemble Bsize281: `2^{-loss} N ≤ 2^{-(loss+1)} p ≤ (ρ'/10)^{|D'|} p ≤ |B'|`.
  have hNleP2 : (Ns 0 : ℝ) ≤ (p : ℝ) / 2 := by
    have hh : ((2 * Ns 0 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    push_cast at hh
    linarith
  unfold Bsize281
  rw [card_box261_one274]
  calc (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1)) * (Ns 0 : ℝ)
      ≤ (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1)) * ((p : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hNleP2 (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
          Csize C10 Cd2 Cr d0 1 + 1)) * (p : ℝ) := by
        rw [show (-(Erdos787Analytic.Sub361Capstone6.loss270
              Csize C10 Cd2 Cr d0 1 + 1))
            = (-(Erdos787Analytic.Sub361Capstone6.loss270
              Csize C10 Cd2 Cr d0 1)) + (-1) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
        ring
    _ ≤ ((ρ' / 10) ^ D'.card) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hρ'pow hpposR.le
    _ ≤ ((bohrSet D' ρ').card : ℝ) := hsize0

/-! ## §4. Why the midCount clause is deleted -/

/-- Strict-monotone reindexing to an initial segment can increase
`midCount261`: `{1,2,4,8}` (only the 4 diagonal triples) reindexes
to `{1,2,3,4}` (8 midpoint triples).  Hence no proof of
`Packaging281` can go through the order-compression representative
in general; `Packaging282` omits the clause.  (In this example
`Packaging281` itself holds via `A' = A` at `|B'| = p`; the lemma
refutes the *construction*, and §1 refutes the *statement* via
Bsize281.) -/
theorem midCount_strictMono_compression282 :
    midCount261 ({fun _ : Fin 1 => (1 : ℤ), fun _ : Fin 1 => (2 : ℤ),
        fun _ : Fin 1 => (4 : ℤ), fun _ : Fin 1 => (8 : ℤ)} :
      Finset (Fin 1 → ℤ))
      < midCount261 ({fun _ : Fin 1 => (1 : ℤ), fun _ : Fin 1 => (2 : ℤ),
        fun _ : Fin 1 => (3 : ℤ), fun _ : Fin 1 => (4 : ℤ)} :
      Finset (Fin 1 → ℤ)) := by
  decide

/-! ## §5. Amended input and successor modulo midCount -/

/-- Sub361 `StepProps270` with the midpoint-monotonicity field
deleted (the only field the compression representative does not
provably satisfy). -/
def StepProps270NoMid282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (d0 : ℝ) (c c' : Cfg265) : Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
      Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ)

/-- **Amended PackagingInput (`amended281`).**  Under the
Sanders/Chang hypotheses of `bsize282_sanders`, every arising Bohr
piece has packaging data `Packaging282` (cardinality, box size,
density) and satisfies `Bsize281`.  This is the provable
replacement for Sub376 `PackagingInput281`, whose verbatim form is
false (§1) and whose midCount clause is not supplied by
compression (§4). -/
theorem amended281 {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    {D' : Finset (AddChar (ZMod p) ℂ)} (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    {ρ' : ℝ} (hρ'eq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) (x : ZMod p) :
    Packaging282 (A := A) D' ρ' x
      ∧ Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') :=
  ⟨packaging282_of_any D' ρ' x,
   bsize282_sanders hC10 hCd2 hCr hd0 hsub hdens hpgt hp25
     hDdis hDspec hρ'eq⟩

/-- **Successor modulo midCount.**  Given the `(1+1/1024)` gain at
`dens127` level, `Packaging282` data and `Bsize281`, the compressed
representative `⟨1, tt, A'⟩` satisfies every `StepProps270` field
except midpoint monotonicity (density from the gain, size via
Sub333 `size_retention_of_density_gain272`, rank by `1 ≤ 1 + …`).
Adjoining `midCount261 A' ≤ midCount261 A` recovers a genuine
`StepProps270` successor via Sub376 `step270_of_packaging281`. -/
theorem step270NoMid_of_packaging282 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (_hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ}
    {x : ZMod p}
    (hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x)
    (hpack : Packaging282 (A := A) D' ρ' x)
    (hBsize : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')) :
    ∃ c', StepProps270NoMid282 (K63 := K63) (Csize := Csize)
      (C10 := C10) (Cd2 := Cd2) (Cr := Cr) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, -⟩ := config_pos274 hdens
  have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
    rw [card_box261_one274]
    exact_mod_cast hNpos
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hdensA'⟩ := hpack
  have hB : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') := hBsize
  unfold Bsize281 at hB
  rw [loss361_eq_loss269281] at hB
  have hBpos : (0 : ℝ) < ((bohrSet D' ρ').card : ℝ) := by
    have hpos : (0 : ℝ)
        < (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
          * ((box261 Ns).card : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hboxNs
    exact lt_of_lt_of_le hpos hB
  have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hBpos
  have hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt) := by
    rw [hdensA']; exact hg
  have hboxratio : (2 : ℝ) ^ (-(loss269 Csize C10 Cd2 Cr d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hB
  have hsize269 := size_retention_of_density_gain272
    (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) (d0 := d0)
    hboxNs hboxTt hgain hboxratio
  refine ⟨⟨1, tt, A'⟩, hAsub, ?_, ?_, ?_⟩
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt)
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · show (2 : ℝ)
        ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
            Csize C10 Cd2 Cr d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ)
    rw [loss361_eq_loss269281]
    exact hsize269

end Erdos787Analytic.Sub380Packaging

#print axioms Erdos787Analytic.Sub380Packaging.not_packagingInput281_zero282
#print axioms Erdos787Analytic.Sub380Packaging.packaging282_of_any
#print axioms Erdos787Analytic.Sub380Packaging.bsize282_sanders
#print axioms Erdos787Analytic.Sub380Packaging.amended281
#print axioms Erdos787Analytic.Sub380Packaging.step270NoMid_of_packaging282
#print axioms Erdos787Analytic.Sub380Packaging.midCount_strictMono_compression282
