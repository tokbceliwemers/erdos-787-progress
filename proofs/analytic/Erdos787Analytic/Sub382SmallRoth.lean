import Erdos787Analytic.Sub379Capstone9
import Erdos787Analytic.Sub378Rank1Term
import Erdos787Analytic.Sub376RothDichotomy
import Erdos787Analytic.Sub377DomInput
import Erdos787Analytic.Sub351Rank1Form

/-!
# Sub283: `SmallRoth279` discharge, amended terminal form (scratch only)

Scratch: `C:\Temp\opencode\sub283_smallroth.lean`, report
`C:\Temp\opencode\sub283_smallroth.md`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub283_smallroth.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub382SmallRoth`.

Sibling check at writing time: `C:\Temp\opencode\sub283_domconv.lean`
was **absent**, so the dom-conversion input is taken from Sub377's
amended form `DomInput281Amended282` (proved unconditionally there,
modulo record signs) for the corollary; the main theorem instead
takes Sub376's genuine-scale `DomInput281` as hypothesis `hDom283`
(needed for the `StepProps270` dom subcase at
`specFourth ≥ 3589/512`, which the amended form does not give).

## What is proved here (honest verdict)

Verbatim `SmallRoth279` (Sub379: `ManyPropsWeak (1/4)` or Sub361
`StepProps270` successor, under `Ns 0 < N0_279`, `μ ≤ 1/2`,
`μ|A| > 2`) is **not** discharged unconditionally: the absorb case
gives only the KM terminal form at the weakened coefficient
`κ(ℓ) = 2^{-C283·(ℓ+2)^12} ≪ 1/4` (`ManyProps283` below, which is
Sub378 `ManyPropsKM282` verbatim), and the prime route needs
`Ns 0 ≥ N0_279`, which the `SmallRoth279` hypothesis excludes.
Two further gaps in the naive dichotomy are recorded as lemmas:
`¬Absorb282 C ℓ Ns A ⇒ 2^{C(ℓ+2)^12} < Ns 0`
(`two_rpow_lt_N_of_not_absorb283`), so non-absorbance never by
itself reaches the abstract PNT threshold `N0_279`; and the
`C+1` absorb shift is valid only under `Ns 0 ≤ 2^{C(ℓ+2)^12}`
(`absorb282_C_add_one283`), **not** under
`Ns 0 < max N0_279 2^{C(ℓ+2)^12}`.

Theorem `smallRoth279_discharge283` therefore proves the amended
three-way outcome for **all** `N` (the `Ns 0 < N0_279` hypothesis
of `SmallRoth279` is dropped; the amended form specialises to it),
modulo exactly `PackagingInput281` (Sub376, at the 278 constants)
and `DomInput281` (Sub376 genuine scale):

* absorb case: `ManyProps283 C283 (ℓ283 Ns A) Ns A`
  (Sub378 `manyKM282_of_absorb282` + diagonal
  `card_le_midCount282`);
* large prime case `Ns 0 ≥ N0_279` (Sub379 `hprime279`, from
  Sub376 `prime_large281`): `¬dom` ⇒ local `StepProps270`
  successor (Sub376 `not_dom_step270_of_packaging281`, density
  `(1+1/1024)μ`); `dom` + `specFourth ≥ 3589/512` ⇒ local
  `StepProps270` successor (Sub376
  `dom_step270_of_packaging281`); `dom` + `ManyPropsWeak (1/4)`
  (the other `DomInput281` disjunct) ⇒ `ManyProps283` by
  coefficient weakening (`many283_of_many14_283`);
* remaining regime (`¬Absorb282`, `Ns 0 < N0_279`): a
  `StepProps275` successor (density `(1/4)μ`), unconditional
  modulo record signs (Sub351 `exists_step275_of_config275`).
  This branch does **not** fit the `seqCfg277` (`StepProps270`)
  chain; see the report for the required `seqCfg283` patch.

`final_arith283` is `final_arith279` rerun with the terminal
coefficient `2^{-62}` replaced by `2^{-KE283·(d0+2)^12}`:
`C0total283 KE283 = C0total278 + KE283`,
`Cexpl283 KE283 = C0total283 KE283 · 531441 / (log 2)^11`.
`terminalExponent283_le283` bounds a `ManyProps283` exponent
`C283·(ℓ+2)^12` by `KE283·(d0+2)^12` with
`KE283 = C283·(1 + log 2)^12` under `ℓ + 2 ≤ (1 + log 2)·(d0+2)`
(the `ℓ ≤ log 2`-scale bound the amended chain must supply at
its terminal config; at the initial config `ℓ + 2 ≤ (1+log 2)·D`
holds by `ℓ283` vs `d0 = logb₂((M+1)/|T|)` — see report).

Constants: `CKM282` is Sub378's explicit
`log 18 / (log 2)^12 + 1 / (log 2)^11`; `C283 = CKM282 + 1`
(so `1 ≤ C283` from `0 ≤ CKM282`, `CKM282_nonneg283`).  The `+1`
is only to make `1 ≤ C283` immediate; any `C ≥ 1` works in
`Absorb282`/`ManyProps283`.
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
open Erdos787Analytic.Sub322KmRecord2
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
open Erdos787Analytic.Sub343D12Uncond
open Erdos787Analytic.Sub348Red273
open Erdos787Analytic.Sub349Ex73Adj
open Erdos787Analytic.Sub340Rank1High
open Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub379Capstone9
open Erdos787Analytic.Sub378Rank1Term
open Erdos787Analytic.Sub376RothDichotomy
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub359Rank1Iter
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub364Roth277
open Erdos787Analytic.Sub369Rank2Red
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub345Rank1Realize
open Erdos787Analytic.Sub357RothInput

namespace Erdos787Analytic.Sub382SmallRoth

/-! ## §0. Constants, the amended terminal predicate, absorb arithmetic -/

/-- `0 ≤ CKM282` (Sub378's explicit
`log 18 / (log 2)^12 + 1 / (log 2)^11`). -/
theorem CKM282_nonneg283 :
    0 ≤ Erdos787Analytic.Sub378Rank1Term.CKM282 := by
  unfold Erdos787Analytic.Sub378Rank1Term.CKM282
  have hlog2 : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  apply add_nonneg
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (pow_nonneg hlog2.le 12)
  · exact div_nonneg (by norm_num) (pow_nonneg hlog2.le 11)

/-- Absorb/terminal constant for Sub283: `C283 = CKM282 + 1`
(Sub378 `CKM282` form, shifted by `1` only so that `1 ≤ C283`
is immediate from `CKM282_nonneg283`). -/
noncomputable def C283 : ℝ :=
  Erdos787Analytic.Sub378Rank1Term.CKM282 + 1

theorem C283_ge_one283 : 1 ≤ C283 := by
  unfold C283
  linarith [CKM282_nonneg283]

/-- **Amended terminal predicate `ManyProps283`**: Sub378
`ManyPropsKM282` verbatim,
`2^{-C·(ℓ+2)^12} · μ · |A|² ≤ midCount261 A` with
`μ = mu277 Ns A`.  At `C = C283` this is the absorb terminal
form; it is strictly weaker than `ManyPropsWeak (1/4)` (the
coefficient is `≤ 2^{-4096} ≤ 1/4` for `C ≥ 1`, `ℓ ≥ 0`). -/
def ManyProps283 (C ℓ : ℝ) (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) :
    Prop :=
  Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282 C ℓ Ns A

/-- Config scale `ℓ283 Ns A = log (2·N / |A|)` (`N = Ns 0`,
`|box261 Ns| = N` by `card_box261_one274`).  For the KM initial
config `Ns = fun _ => M+1`, `A = initA0265 T` this is
`log (2(M+1)/|T|)`, within `log 2` of Sub378's
`ℓ = log (2M/|T|)`. -/
noncomputable def ℓ283 (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) : ℝ :=
  Real.log (2 * (Ns 0 : ℝ) / (A.card : ℝ))

theorem card_le_N283 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) : A.card ≤ Ns 0 := by
  have h1 := Finset.card_le_card hsub
  rwa [Erdos787Analytic.Sub345Rank1Realize.card_box261_one274] at h1

theorem ℓ283_nonneg283 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) (hcardpos : 0 < A.card) :
    0 ≤ ℓ283 Ns A := by
  have hcardle : A.card ≤ Ns 0 := card_le_N283 hsub
  have hcardR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hcardpos
  have hleR : (A.card : ℝ) ≤ (Ns 0 : ℝ) := by exact_mod_cast hcardle
  unfold ℓ283
  apply Real.log_nonneg
  rw [le_div_iff₀ hcardR]
  linarith [hleR]

/-- `μ·|A| ≤ Ns 0` at any rank-1 config: `μ ≤ 1`
(`density261_le_one`), so `μ·|A| ≤ |A| ≤ Ns 0`. -/
theorem mu_card_le_N283 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) :
    density261 A (box261 Ns) * (A.card : ℝ) ≤ (Ns 0 : ℝ) := by
  have hμ1 : density261 A (box261 Ns) ≤ 1 := density261_le_one hsub
  have hcardnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have h1 : density261 A (box261 Ns) * (A.card : ℝ) ≤ (A.card : ℝ) :=
    mul_le_of_le_one_left hcardnn hμ1
  have hcardle : (A.card : ℝ) ≤ (Ns 0 : ℝ) := by
    exact_mod_cast card_le_N283 hsub
  linarith [h1, hcardle]

/-- Non-absorbance lower-bounds `N`: if `¬Absorb282 C ℓ Ns A`
then `2^{C(ℓ+2)^12} < Ns 0`.  In particular non-absorbance at
the constant scale `ℓ ≥ log 2` does **not** imply
`Ns 0 ≥ N0_279`: the abstract PNT threshold can exceed
`2^{C(ℓ+2)^12}`. -/
theorem two_rpow_lt_N_of_not_absorb283 {C ℓ : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hna : ¬ Erdos787Analytic.Sub378Rank1Term.Absorb282 C ℓ Ns A) :
    (2 : ℝ) ^ (C * (ℓ + 2) ^ 12) < (Ns 0 : ℝ) := by
  have hlt : (2 : ℝ) ^ (C * (ℓ + 2) ^ 12)
      < density261 A (box261 Ns) * (A.card : ℝ) := by
    have hh : (2 : ℝ) ^ (C * (ℓ + 2) ^ 12)
        < mu277 Ns A * (A.card : ℝ) := by
      unfold Erdos787Analytic.Sub378Rank1Term.Absorb282 at hna
      exact not_le.mp hna
    exact hh
  exact lt_of_lt_of_le hlt (mu_card_le_N283 hsub)

/-- The valid `C+1` absorb shift: if `Ns 0 ≤ 2^{C(ℓ+2)^12}`
then `Absorb282 (C+1) ℓ Ns A` (since
`2^{C(ℓ+2)^12} ≤ 2^{(C+1)(ℓ+2)^12}`).  Note the hypothesis is
`Ns 0 ≤ 2^{C(ℓ+2)^12}`, not `Ns 0 < max N0 2^{C(ℓ+2)^12}`. -/
theorem absorb282_C_add_one283 {C ℓ : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hN : (Ns 0 : ℝ) ≤ (2 : ℝ) ^ (C * (ℓ + 2) ^ 12)) :
    Erdos787Analytic.Sub378Rank1Term.Absorb282 (C + 1) ℓ Ns A := by
  have hμle : mu277 Ns A * (A.card : ℝ) ≤ (Ns 0 : ℝ) := mu_card_le_N283 hsub
  have hXnn : (0 : ℝ) ≤ (ℓ + 2) ^ 12 := by
    have heq : (ℓ + 2) ^ 12 = ((ℓ + 2) ^ 6) ^ 2 := by ring
    rw [heq]
    exact sq_nonneg _
  have hexp : C * (ℓ + 2) ^ 12 ≤ (C + 1) * (ℓ + 2) ^ 12 := by
    linarith [hXnn]
  have hrpow : (2 : ℝ) ^ (C * (ℓ + 2) ^ 12)
      ≤ (2 : ℝ) ^ ((C + 1) * (ℓ + 2) ^ 12) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  unfold Erdos787Analytic.Sub378Rank1Term.Absorb282
  exact le_trans hμle (le_trans hN hrpow)

/-- Absorb ⇒ `ManyProps283` at the same config (Sub378
`manyKM282_of_absorb282` with the diagonal bound
`card_le_midCount282`). -/
theorem many283_of_absorb283 {C ℓ : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hAbs : Erdos787Analytic.Sub378Rank1Term.Absorb282 C ℓ Ns A) :
    ManyProps283 C ℓ Ns A :=
  Erdos787Analytic.Sub378Rank1Term.manyKM282_of_absorb282 hAbs
    (Erdos787Analytic.Sub378Rank1Term.card_le_midCount282 A)

/-- `ManyPropsWeak (1/4)` ⇒ `ManyProps283` for `C ≥ 1`, `ℓ ≥ 0`
(coefficient `2^{-C(ℓ+2)^12} ≤ 2^{-2} = 1/4`). -/
theorem many283_of_many14_283 {C ℓ : ℝ} (hC : 1 ≤ C) (hℓ : 0 ≤ ℓ)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hmany : Erdos787Analytic.Sub313B2.ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩) :
    ManyProps283 C ℓ Ns A := by
  have hpow : (4096 : ℝ) ≤ (ℓ + 2) ^ 12 := by
    calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ ≤ (ℓ + 2) ^ 12 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 12
  have hge : (ℓ + 2) ^ 12 ≤ C * (ℓ + 2) ^ 12 := by
    calc (ℓ + 2) ^ 12 = 1 * (ℓ + 2) ^ 12 := by ring
      _ ≤ C * (ℓ + 2) ^ 12 :=
          mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) 12)
  have hfactor : (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) ≤ 1 / 4 := by
    have h2 : (5 : ℝ) ≤ C * (ℓ + 2) ^ 12 := by linarith [hpow, hge]
    calc (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hweak : (1 / 4 : ℝ) * mu277 Ns A * (A.card : ℝ) ^ 2
      ≤ ((midCount261 A : ℕ) : ℝ) := by
    simpa [Erdos787Analytic.Sub313B2.ManyPropsWeak, density265,
      Erdos787Analytic.Sub359Rank1Iter.mu277] using hmany
  have hnn : (0 : ℝ) ≤ mu277 Ns A * (A.card : ℝ) ^ 2 :=
    mul_nonneg (density261_nonneg A _) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hfactor hnn
  unfold ManyProps283 Erdos787Analytic.Sub378Rank1Term.ManyPropsKM282
  calc (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * mu277 Ns A * (A.card : ℝ) ^ 2
      = (2 : ℝ) ^ (-(C * (ℓ + 2) ^ 12)) * (mu277 Ns A * (A.card : ℝ) ^ 2) := by
        ring
    _ ≤ (1 / 4 : ℝ) * (mu277 Ns A * (A.card : ℝ) ^ 2) := hmul
    _ = (1 / 4 : ℝ) * mu277 Ns A * (A.card : ℝ) ^ 2 := by ring
    _ ≤ ((midCount261 A : ℕ) : ℝ) := hweak

/-- Exponent conversion for `final_arith283`: under
`ℓ + 2 ≤ (1 + log 2)·D`, the `ManyProps283` exponent
`C·(ℓ+2)^12` is at most `KE283·D^12` with
`KE283 = C·(1 + log 2)^12`. -/
theorem terminalExponent283_le283 {C ℓ D : ℝ} (hC : 0 ≤ C)
    (hℓ : 0 ≤ ℓ + 2) (hD : 0 ≤ D)
    (hle : ℓ + 2 ≤ (1 + Real.log 2) * D) :
    C * (ℓ + 2) ^ 12 ≤ (C * (1 + Real.log 2) ^ 12) * D ^ 12 := by
  have hpow : (ℓ + 2) ^ 12 ≤ ((1 + Real.log 2) * D) ^ 12 :=
    pow_le_pow_left₀ hℓ hle 12
  rw [mul_pow] at hpow
  calc C * (ℓ + 2) ^ 12 ≤ C * ((1 + Real.log 2) ^ 12 * D ^ 12) :=
        mul_le_mul_of_nonneg_left hpow hC
    _ = (C * (1 + Real.log 2) ^ 12) * D ^ 12 := by ring

/-! ## §1. `final_arith283`: `final_arith279` rerun at `κ = 2^{-KE283·D^12}` -/

/-- Total exponent coefficient at the amended terminal form:
`C0total283 KE283 = C0total278 + KE283`. -/
noncomputable def C0total283 (KE283 : ℝ) : ℝ :=
  C0total278 + KE283

/-- Amended assembled KM constant:
`Cexpl283 KE283 = C0total283 KE283 · 531441 / (log 2)^11`
(Sub379 `Cexpl278` shape, `531441 = 3^12`). -/
noncomputable def Cexpl283 (KE283 : ℝ) : ℝ :=
  C0total283 KE283 * 531441 / (Real.log 2) ^ 11

set_option maxHeartbeats 1600000 in
/-- **`final_arith283`** (copy of Sub379 `final_arith279` with
the terminal coefficient `2^{-62}` replaced by
`2^{-KE283·(d0+2)^12}`; the `D + 62 ≤ 2·D^12` step becomes
`D + KE283·D^12 ≤ (2 + KE283)·D^12`, absorbed by the `+2` in
`C0total278` plus the `KE283` in `C0total283`).  Consumes a
`ManyProps283`-form terminal bound after
`terminalExponent283_le283` rewrites its exponent as
`KE283·(d0+2)^12`. -/
theorem final_arith283 
    (h : KmInputs279) {KE283 : ℝ} (hKE283 : 0 ≤ KE283)
    {M cardT rn n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-(KE283 * (d0 + 2) ^ 12)) * (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hrn : (rn : ℝ) ≤ Rbound270 K63_278 (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl283 KE283
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  set ℓ : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with hℓdef
  have hℓge : Real.log 2 ≤ ℓ := by
    rw [hℓdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hcardTposR]
    have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardleM
    linarith
  have hd0le : d0 ≤ ℓ / Real.log 2 := by
    rw [hd0eq, hℓdef]
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff_of_pos_right hcardTposR]
    have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    push_cast
    linarith
  have hℓover : (1 : ℝ) ≤ ℓ / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num))]
    linarith [hℓge]
  have hDle : D ≤ 3 * ℓ / Real.log 2 := by
    have h2le : (2 : ℝ) ≤ 2 * (ℓ / Real.log 2) := by linarith [hℓover]
    have h3 : (3 : ℝ) * ℓ / Real.log 2 = 3 * (ℓ / Real.log 2) := by ring
    rw [hDdef, h3]
    linarith [hd0le, h2le]
  have hC0nn : (0 : ℝ) ≤ C0total283 KE283 := by
    unfold C0total283
    have hh := C0total278_ge_two h
    linarith [hh, hKE283]
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total283 KE283 * D ^ 12 * Real.log 2
      ≤ Cexpl283 KE283 * ℓ ^ 12 := by
    unfold Cexpl283
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC0nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total283 KE283 * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total283 KE283 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total283 KE283 * D ^ 12 * Real.log 2
        = (C0total283 KE283 * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total283 KE283 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
  obtain ⟨hlog1, -⟩ := logb2_one_add_nonneg270 h
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hprodnn : (0 : ℝ) ≤ Cstep265 * (K63_278 : ℝ) :=
    mul_nonneg Cstep265_nonneg hKnn
  have hRbnn : (0 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270; positivity
  have hlogDle : Real.logb 2 D ≤ D / Real.log 2 := logb2_le265 hD1
  have h9D : 9 * Real.logb 2 D ≤ (9 / Real.log 2) * D := by
    have hmul := mul_le_mul_of_nonneg_left hlogDle (show (0 : ℝ) ≤ 9 by norm_num)
    have heq : (9 : ℝ) * (D / Real.log 2) = (9 / Real.log 2) * D := by ring
    rwa [heq] at hmul
  have hlogRb : Real.logb 2 (Rbound270 K63_278 D)
      ≤ (Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ)) + 9 / Real.log 2) * D := by
    unfold Rbound270
    rw [Real.logb_mul (by linarith : (1 + Cstep265 * (K63_278 : ℝ)) ≠ 0)
      (pow_ne_zero 9 hDpos.ne'), Real.logb_pow]
    have hLcD : Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ))
        ≤ Real.logb 2 (1 + Cstep265 * (K63_278 : ℝ)) * D := by
      have h1 := mul_le_mul_of_nonneg_left hD1 hlog1
      simpa using h1
    push_cast
    linarith [hLcD, h9D]
  have hRbge1 : (1 : ℝ) ≤ Rbound270 K63_278 D := by
    unfold Rbound270
    have h1 : (1 : ℝ) ≤ 1 + Cstep265 * (K63_278 : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ D ^ 9 := one_le_pow₀ hD1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + Cstep265 * (K63_278 : ℝ)) * D ^ 9 :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hlogRbnn : (0 : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
    Real.logb_nonneg (by norm_num) hRbge1
  have hr' : (rn : ℝ) ≤ Rbound270 K63_278 D := hrn
  have hrankfactor : (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
        * Real.logb 2 (Rbound270 K63_278 D)))
      ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) := by
    by_cases hrn0 : rn = 0
    · subst hrn0
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
      have hnn : (0 : ℝ) ≤ Cprog274 K63_278 d0 * Rbound270 K63_278 D
          * Real.logb 2 (Rbound270 K63_278 D) :=
        mul_nonneg (mul_nonneg (Cprog274_nonneg277 hd0) hRbnn) hlogRbnn
      calc (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D)))
          ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    · have hrnpos : (0 : ℝ) < (rn : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hrn0
      have hrn1 : (1 : ℝ) ≤ (rn : ℝ) :=
        by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hrn0
      have heq : (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ)))
          = (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ))) :=
        rpow_eq265 hrnpos
      rw [heq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlogmono : Real.logb 2 (rn : ℝ) ≤ Real.logb 2 (Rbound270 K63_278 D) :=
        logb2_mono265 hrnpos hr'
      have hlognn : (0 : ℝ) ≤ Real.logb 2 (rn : ℝ) :=
        Real.logb_nonneg (by norm_num) hrn1
      have hmul : Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ)
          ≤ Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) := by
        have h1 : (rn : ℝ) * Real.logb 2 (rn : ℝ)
            ≤ Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) :=
          mul_le_mul hr' hlogmono hlognn hRbnn
        calc Cprog274 K63_278 d0 * (rn : ℝ) * Real.logb 2 (rn : ℝ)
            = Cprog274 K63_278 d0 * ((rn : ℝ) * Real.logb 2 (rn : ℝ)) := by ring
          _ ≤ Cprog274 K63_278 d0 * (Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D)) :=
              mul_le_mul_of_nonneg_left h1 (Cprog274_nonneg277 hd0)
          _ = Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) := by ring
      linarith [hmul]
  have hAn' : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
      * (cardT : ℝ) ≤ An := hAn
  have hAn2 : (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
      * (cardT : ℝ) ^ 2 ≤ An ^ 2 := by
    have hstep : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))
        * (cardT : ℝ)) ^ 2 ≤ An ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos (by norm_num) _).le hcardTposR.le) hAn' 2
    refine le_trans (le_of_eq ?_) hstep
    rw [mul_pow]
    have hpow2 : ((2 : ℝ) ^ (-((n : ℝ) * (Closs278 * D ^ 11)))) ^ 2
        = (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow2]
  have hterm1 : Cprog274 K63_278 d0 * Rbound270 K63_278 D
        * Real.logb 2 (Rbound270 K63_278 D)
      ≤ (CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278) * D ^ 12 := by
    have hcle : Cprog274 K63_278 d0 ≤ CpCoefS272 K63_278 40 * D ^ 1 := by
      have hh := Cprog274_le_coef274 (K63 := K63_278) hd0
      rw [← hDdef] at hh
      simpa using hh
    have h1 := prop810Term_le272 K63_278 (CpCoefS272_nonneg (by norm_num))
      (Cprog274_nonneg277 hd0) hD1 hcle
    rw [Rbound277_eq_Rmax272]
    refine le_trans h1 ?_
    have hnn1 : (0 : ℝ) ≤ CpCoefS272 K63_278 40 * Acoef272 K63_278 * Lb272 K63_278 :=
      mul_nonneg (mul_nonneg (CpCoefS272_nonneg (by norm_num))
        (Acoef272_nonneg K63_278)) (Lb272_nonneg K63_278)
    have hpowle : D ^ (1 + 10) ≤ D ^ 12 :=
      pow_le_pow_right₀ hD1 (by norm_num)
    exact mul_le_mul_of_nonneg_left hpowle hnn1

  have hterm2 : D + KE283 * D ^ 12 ≤ (2 + KE283) * D ^ 12 := by
    have hDle : D ≤ D ^ 12 := by
      calc D = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ 12 := pow_le_pow_right₀ hD1 (by norm_num)
    have hDnn : (0 : ℝ) ≤ D ^ 12 := pow_nonneg hDpos.le 12
    linarith [hDle, hDnn]
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ (2 * Cstep265 * Closs278) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs278 := Closs278_nonneg h
    have hstep : (n : ℝ) * (Closs278 * D ^ 11)
        ≤ (Cstep265 * D) * (Closs278 * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs278 * D ^ 11))
        = (2 * Cstep265 * Closs278) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs278) * D ^ 12 := by rw [hpow]
  have hE : Cprog274 K63_278 d0 * Rbound270 K63_278 D * Real.logb 2 (Rbound270 K63_278 D) + D + KE283 * D ^ 12
        + 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ C0total283 KE283 * D ^ 12 := by
    unfold C0total283 C0total278
    linarith [hterm1, hterm2, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total283 KE283 * D ^ 12)) ≤ midn := by
    have hfac1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul1 : (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
            * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
        ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn :=
      mul_le_mul hrankfactor hμn
        (Real.rpow_pos_of_pos (by norm_num) _).le hfac1
    have hnn1 : (0 : ℝ) ≤ (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn :=
      mul_nonneg hfac1 hμnn
    have h2 : ((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
              * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D))
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ ((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_le_mul hmul1 hAn2 (by positivity) hnn1
    have hprodnn : (0 : ℝ) ≤ ((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2 :=
      mul_nonneg (mul_nonneg hfac1 hμnn) (sq_nonneg _)
    have hE' : (2 : ℝ) ^ (-(C0total283 KE283 * D ^ 12))
        ≤ (2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
            * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(KE283 * D ^ 12))
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total283 KE283 * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
              * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(KE283 * D ^ 12))
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (2 : ℝ) ^ (-(KE283 * D ^ 12))
            * (((2 : ℝ) ^ (-(Cprog274 K63_278 d0 * Rbound270 K63_278 D
                * Real.logb 2 (Rbound270 K63_278 D))) * (2 : ℝ) ^ (-D))
              * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
                * (cardT : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (-(KE283 * D ^ 12))
            * (((rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn) * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (2 : ℝ) ^ (-(KE283 * D ^ 12)) * (rn : ℝ) ^ (-(Cprog274 K63_278 d0 * (rn : ℝ))) * μn * An ^ 2 := by ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total283 KE283 * D ^ 12))
      = Real.exp (-(C0total283 KE283 * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])

/-! ## §2. The amended discharge -/

/-- `¬dom` prime-route successor (helper): packaging at
`p ∈ (2N, (5/2)N]` gives a Sub361 `StepProps270` successor
(Sub376 `not_dom_step270_of_packaging281`), converted to the
local Sub379 `StepProps270` at `Csize278`
(`stepProps270_local_of_361279`). -/
theorem notDomStep283
    (hPack283 : Erdos787Analytic.Sub376RothDichotomy.PackagingInput281
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', Erdos787Analytic.Sub379Capstone9.StepProps270 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  have hpackp : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      Packaging281 (A := A) D' ρ' x
        ∧ Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ') :=
    fun D' ρ' x => hPack283 hd0 hsub hdens hpgt hp25 D' ρ' x
  obtain ⟨c', hc'⟩ :=
    Erdos787Analytic.Sub376RothDichotomy.not_dom_step270_of_packaging281
      hd0 hsub hdens hpgt hp25 hnd hpackp
  exact ⟨c', stepProps270_local_of_361279 hc'⟩

/-- **Amended `SmallRoth279` discharge (`smallRoth279_discharge283`).**
For every rank-1 config in the Sub379/Sub376 setup form
(`A ⊆ box261 Ns`, `2^{-d0} ≤ μ ≤ 1/2`, `2 < μ|A|`), modulo
`PackagingInput281` at the 278 constants (`hPack283`) and
Sub376 `DomInput281` at genuine scale (`hDom283`):

* `ManyProps283 C283 (ℓ283 Ns A) Ns A` (absorb case, or the
  `ManyPropsWeak (1/4)` dom-case disjunct weakened), or
* a local `StepProps270` successor at `Csize278` (large prime
  case `Ns 0 ≥ N0_279`: `¬dom`, or `dom` with
  `specFourth ≥ 3589/512`), or
* a `StepProps275` successor at density `(1/4)μ`
  (`¬Absorb282` below the PNT threshold; unconditional modulo
  record signs).

This is the amended form specialising to `SmallRoth279`
(dropping its `Ns 0 < N0_279` hypothesis, which is incompatible
with the prime route); the verbatim `κ = 1/4` conclusion is
**not** claimed in the absorb branch. -/
theorem smallRoth279_discharge283
    (hPack283 : Erdos787Analytic.Sub376RothDichotomy.PackagingInput281
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278))
    (hDom283 : Erdos787Analytic.Sub376RothDichotomy.DomInput281)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    ManyProps283 C283 (ℓ283 Ns A) Ns A ∨
    (∃ c', Erdos787Analytic.Sub379Capstone9.StepProps270 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  have hcardpos : 0 < A.card := by
    by_contra hcon
    push_neg at hcon
    have h0 : A.card = 0 := by omega
    rw [h0] at hndiag
    simp only [Nat.cast_zero, mul_zero] at hndiag
    linarith
  by_cases hAbs : Erdos787Analytic.Sub378Rank1Term.Absorb282 C283 (ℓ283 Ns A) Ns A
  · exact Or.inl (many283_of_absorb283 hAbs)
  · by_cases hNlarge : N0_279 ≤ Ns 0
    · obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 (Ns 0) hNlarge
      haveI : NeZero p := ⟨hpprime.pos.ne'⟩
      have hpackp : ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
          Packaging281 (A := A) D' ρ' x
            ∧ Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ') :=
        fun D' ρ' x => hPack283 hd0 hsub hdens hpgt hp25 D' ρ' x
      by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
          < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      · rcases hDom283 hd0 hsub hdens hμle hndiag hpgt hdom with hspec | hmany14
        · obtain ⟨c', hc'⟩ :=
            Erdos787Analytic.Sub376RothDichotomy.dom_step270_of_packaging281
              hd0 hsub hdens hpgt hp25 hspec hpackp
          exact Or.inr (Or.inl ⟨c', stepProps270_local_of_361279 hc'⟩)
        · exact Or.inl (many283_of_many14_283 C283_ge_one283
            (ℓ283_nonneg283 hsub hcardpos) hmany14)
      · exact Or.inr (Or.inl
          (notDomStep283 hPack283 hd0 hsub hdens hpgt hp25 hdom))
    · exact Or.inr (Or.inr
        (exists_step275_of_config275 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
          hd0 hsub hdens))

/-- **Amended-dom corollary (`smallRoth279_discharge283_amendedDom283`).**
Same three-way outcome, but the dom case goes through Sub377's
amended dom input `DomInput281Amended282` — proved there
unconditionally modulo record signs
(`DomInput281_amended281_uncond282`), so no `hDom283`
hypothesis is needed; the price is that the dom branch yields
a `StepProps275` successor (or `ManyProps283` via
`ManyPropsWeak (1/4)`) instead of the genuine-scale
`StepProps270` successor at `specFourth ≥ 3589/512`.  Modulo
`PackagingInput281` only (for the `¬dom` prime-route branch). -/
theorem smallRoth279_discharge283_amendedDom283
    (hPack283 : Erdos787Analytic.Sub376RothDichotomy.PackagingInput281
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278))
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    ManyProps283 C283 (ℓ283 Ns A) Ns A ∨
    (∃ c', Erdos787Analytic.Sub379Capstone9.StepProps270 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  have hcardpos : 0 < A.card := by
    by_contra hcon
    push_neg at hcon
    have h0 : A.card = 0 := by omega
    rw [h0] at hndiag
    simp only [Nat.cast_zero, mul_zero] at hndiag
    linarith
  by_cases hAbs : Erdos787Analytic.Sub378Rank1Term.Absorb282 C283 (ℓ283 Ns A) Ns A
  · exact Or.inl (many283_of_absorb283 hAbs)
  · by_cases hNlarge : N0_279 ≤ Ns 0
    · obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 (Ns 0) hNlarge
      haveI : NeZero p := ⟨hpprime.pos.ne'⟩
      by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
          < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      · rcases (Erdos787Analytic.Sub377DomInput.DomInput281_amended281_uncond282
            (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
            (Cd2 := Cd2_278) (Cr := Cr_278)
            C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg)
          hd0 hsub hdens hμle hndiag hpgt hdom with hmany14 | hstep275
        · exact Or.inl (many283_of_many14_283 C283_ge_one283
            (ℓ283_nonneg283 hsub hcardpos) hmany14)
        · exact Or.inr (Or.inr hstep275)
      · exact Or.inr (Or.inl
          (notDomStep283 hPack283 hd0 hsub hdens hpgt hp25 hdom))
    · exact Or.inr (Or.inr
        (exists_step275_of_config275 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
          hd0 hsub hdens))

/-- **Amended `step277` rank-1 branch form** (for the
main-agent patch): at a rank-1 config with `μ ≤ 1/2`,
`2 < μ|A|`, the `step277` outcome
`ManyProps277 ∨ ∃ c', StepProps270 (Csize274 …)` is replaced by
`ManyProps283 C283 (ℓ283 Ns A) Ns A ∨ ∃ c', StepProps270
(Csize274 K63_278 d0 …) ∨ ∃ c', StepProps275 …`.
The `StepProps270` disjunct is converted from `Csize278` to
`Csize274 K63_278 d0` by `stepProps270_rank1_Csize_irrel`
(rank-1 `loss270` is `Csize`-independent), exactly as in
`step277`.  The `StepProps275` disjunct requires the amended
chain (`seqCfg283`, weak steps with density `(1/4)μ` and
`d_j = d0 + 2j`, Sub378 `exists_seq282`) and the amended
terminal assembly (`final_arith283` above); it does not feed
`seqCfg277` unchanged. -/
theorem step277_rank1_branch283
    (hPack283 : Erdos787Analytic.Sub376RothDichotomy.PackagingInput281
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278))
    (hDom283 : Erdos787Analytic.Sub376RothDichotomy.DomInput281)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ)) :
    ManyProps283 C283 (ℓ283 Ns A) Ns A ∨
    (∃ c', Erdos787Analytic.Sub379Capstone9.StepProps270 (K63 := K63_278)
      (Csize := Csize274 K63_278 d0) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', Erdos787Analytic.Sub351Rank1Form.StepProps275 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  rcases smallRoth279_discharge283 hPack283 hDom283 hd0 hsub hdens hμle
    hndiag with h | h | h
  · exact Or.inl h
  · obtain ⟨c', hc'⟩ := h
    exact Or.inr (Or.inl ⟨c', stepProps270_rank1_Csize_irrel hc'⟩)
  · exact Or.inr (Or.inr h)

end Erdos787Analytic.Sub382SmallRoth

#print axioms Erdos787Analytic.Sub382SmallRoth.CKM282_nonneg283
#print axioms Erdos787Analytic.Sub382SmallRoth.many283_of_absorb283
#print axioms Erdos787Analytic.Sub382SmallRoth.many283_of_many14_283
#print axioms Erdos787Analytic.Sub382SmallRoth.two_rpow_lt_N_of_not_absorb283
#print axioms Erdos787Analytic.Sub382SmallRoth.absorb282_C_add_one283
#print axioms Erdos787Analytic.Sub382SmallRoth.terminalExponent283_le283
#print axioms Erdos787Analytic.Sub382SmallRoth.final_arith283
#print axioms Erdos787Analytic.Sub382SmallRoth.smallRoth279_discharge283
#print axioms Erdos787Analytic.Sub382SmallRoth.smallRoth279_discharge283_amendedDom283
#print axioms Erdos787Analytic.Sub382SmallRoth.step277_rank1_branch283
