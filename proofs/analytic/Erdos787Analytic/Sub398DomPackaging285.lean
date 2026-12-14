import Erdos787Analytic.Sub395Capstone12
import Erdos787Analytic.Sub391DomPackaging

/-!
# Sub286: `hPackaging285` field audit + amended discharge + `seqCfg` patch (scratch only)

Scratch: `C:\Temp\opencode\sub286_dompack285.lean`, report
`C:\Temp\opencode\sub286_dompack.md`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub286_dompack285.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub398DomPackaging285`.

## Verbatim field (Sub395Capstone12.lean lines 6003-6027, 6105-6113)

`KmInputs282.hPackaging285 : DomPackaging285`, where

```
def DomPackaging285 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        Packaging281 (A := A) D' ρ' x
```

and Sub376 `Packaging281` (lines 244-252) is
`∃ tt A', A' ⊆ box261 tt ∧ |A'| = |translateBack272 S (bohrSet D' ρ') x|
∧ |box261 tt| = |bohrSet D' ρ'| ∧ midCount261 A' ≤ midCount261 A`
(sharp clause, factor `1`, Nat inequality).

`StepProps270` (Sub395 lines 305-312; identical Sub361 form) fifth
conjunct, verbatim: `((midCount261 c'.2.2 : ℕ) : ℝ)
≤ ((midCount261 c.2.2 : ℕ) : ℝ)` — sharp, no loss factor.
Consumption site (`seqCfg277` chain, Sub395 lines 5227-5239, `hcount`):
induction on `i` with `(nextCfg277_step h d0 _ hcond).2.2.2.2` at
successor steps (`seq (i+1) = nextCfg277 … ≠ seq i` in the
non-terminal case) and `nextCfg277_of_not` at frozen steps, giving
`∀ i, ((midCount261 (seq i).2.2 : ℕ) : ℝ) ≤ midRepInt T`
(via `initA0265_midCount T` at `i = 0`); consumed at `hm279`
(lines 5317-5341) into `final_arith279` (line 5342).

## Verdict on the sharp clause

* The Sub380 order-compression representative **does not** satisfy
  the sharp clause: `compression_sharp_false286` (= Sub391
  `compression_sharp_false285`): `{1,2,4,8}` has `midCount261 = 4`,
  its compression `box261 (fun _ => 4) = {1,2,3,4}` has
  `midCount261 = 8`.  This refutes that *construction*.
* It does **not** refute the existential `Packaging281` in general:
  `packaging281_empty286` below proves the sharp existential for
  the empty Sanders piece `D' = ∅`, `ρ' = 1/4` (for every `A`, `p`,
  `x`), via `tt ≡ p`, `A' = A`.  For the sparse set
  `A = {1,2,4,8} ⊆ [0,8]`, `μ = 4/9 ≤ 1/2`, `p ∈ (16,32]`, the piece
  arising from Sub293/Sub381 is `B' = Bohr(Spec_{1/4}(cast A), ρ')`
  in `ZMod p`, **not** `{1,2,4,8}`; no assembly-realizable sharp
  counterexample was found.  The sharp existential for nonempty
  Sanders pieces remains **open** (the original-box representative
  has the sharp clause for free but loses the density factor
  `|B'|/N` at tight gain, Sub391 §3).
* **Amended clause proved (deliverable (a)).**  `Packaging286`
  (= Sub391 `Packaging285`, growth clause
  `midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A`,
  `lossMid285 p = 2·log₂(p+1)`) and `DomPackaging286` are proved
  unconditionally (`domPackaging286_discharge286`), and
  `packaging286_and_bsize286` routes through Sub380 `amended281`
  (`Packaging282 ∧ Bsize281`) with Sub391 `midCount_growth285`;
  the Sanders pieces are exactly Sub381 `dom_piece_sanders283`
  pieces (dissociated in `Spec_{1/4}`, `ρ' = 1/(4(|D'|+1))`), so
  Sub380 `bsize282_sanders` applies verbatim.  `StepProps286`
  (local NoMid fields + growth) and `step286_rank1_dom` (dom case
  at the 278 constants) are proved.

## Growth-arithmetic verdict (deliverable (b), conditional)

The sketched bound `log₂(4M) ≤ ℓ + d0 + 3` with
`ℓ = log(2M/|T|)`, `d0 = logb₂((M+1)/|T|)` is **false** in
general: `logb2_claim_false286` (at `M = |T| = 2^20`, `p = 4M`:
LHS `> 22`, RHS `< 5`).  Hence the crude loss
`lossMid285 p = 2·log₂(p+1)` is **not** absorbable into
`ΔC·ℓ^12` uniformly from `p ≤ 4M`, `n ≤ Cstep265·(d0+2)` alone;
absorption needs the extra per-step hypothesis
`logb₂(p+1) ≤ ℓ + d0 + 3` (or a sharper per-step loss using
`midCount261 A ≳ |A|²μ`-type lower bounds).  Under that explicit
hypothesis the arithmetic **is** discharged:
`total_growth_le_of_assembly286` gives
`(n · lossMid285 p) · log 2 ≤ DeltaC286 · ℓ^12` with the explicit
`DeltaC286 = 110592 · Cstep265`, from `n ≤ Cstep265·(d0+2)`
(Sub395 `hpre_n`/`hn_le`, lines 5089-5111, 5240-5249 — the
Sub294/Sub335 steps bound in the form used there),
`d0 ≤ ℓ/log 2 ≤ 2ℓ`, `ℓ ≥ 1/2`.  The patched consumption
(`hcount286_freeze_or_growth`, `terminal_absorb286`) replaces
the sharp `hcount` induction by
`midCount (seq n) ≤ 2^{n·Lb} · midCount (seq 0)` and absorbs
`n·Lb` by Sub391 `exp_absorb_growth285` at `Cbig = C + DeltaC286`.
A full in-tree rerun of `kmInput230_of_inputs279` with
`StepProps286` successors in *every* branch of `step277` is not
done here (see report).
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
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub364Roth277
open Erdos787Analytic.Sub369Rank2Red
open Erdos787Analytic.Sub376RothDichotomy
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv
open Erdos787Analytic.Sub395Capstone12
open Erdos787Analytic.Sub391DomPackaging

namespace Erdos787Analytic.Sub398DomPackaging285

/-! ## §1. Sharp-clause audit: compression refuted, existential not -/

/-- **Compression representative fails the sharp clause**
(Sub391 `compression_sharp_false285`, restated): the Sub380
compressed representative `box261 (fun _ => 4) = {1,2,3,4}` of
`{1,2,4,8}` has `midCount261 = 8 > 4`.  Refutes the construction,
not the existential `Packaging281`. -/
theorem compression_sharp_false286 :
    ¬ (((midCount261 (box261 (fun _ : Fin 1 => 4)) : ℕ) : ℝ)
      ≤ ((midCount261 ({fun _ : Fin 1 => (1 : ℤ),
            fun _ : Fin 1 => (2 : ℤ), fun _ : Fin 1 => (4 : ℤ),
            fun _ : Fin 1 => (8 : ℤ)} : Finset (Fin 1 → ℤ)) : ℕ) : ℝ)) :=
  Erdos787Analytic.Sub391DomPackaging.compression_sharp_false285

/-- **Sharp existential holds for the empty Sanders piece.**
For `D' = ∅` (dissociated, spectrum condition vacuous,
`ρ' = 1/(4(0+1)) = 1/4` in the `DomPackaging285` form),
`bohrSet ∅ ρ' = univ`, and `A' = A`, `tt ≡ p` satisfies
`Packaging281` including the sharp clause, for every rank-1
config `A ⊆ box261 Ns` and prime-range `p > 2N`.  Hence the
compression counterexample above does not refute the existential
sharp clause at this (assembly-realizable) Sanders piece; for
nonempty Sanders pieces the sharp existential is open. -/
theorem packaging281_empty286 {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns) {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (ρ' : ℝ) (x : ZMod p) :
    Erdos787Analytic.Sub376RothDichotomy.Packaging281 (A := A)
      (∅ : Finset (AddChar (ZMod p) ℂ)) ρ' x := by
  have hB : bohrSet (∅ : Finset (AddChar (ZMod p) ℂ)) ρ' = Finset.univ := by
    ext t
    simp [bohrSet]
  have himg : Finset.univ.image (fun b : ZMod p => x + b) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    rw [Finset.mem_image]
    exact ⟨y - x, Finset.mem_univ _, by abel⟩
  refine ⟨fun _ => p, A, ?_, ?_, ?_, le_refl _⟩
  · intro a ha
    have haN := (mem_box261 Ns a).mp (hsub ha) 0
    rw [mem_box261]
    intro i
    have hi0 : i = 0 := fin1_eq_zero274 i
    subst hi0
    have hNp : Ns 0 ≤ p := by omega
    have hNpZ : ((Ns 0 : ℕ) : ℤ) ≤ ((p : ℕ) : ℤ) := by exact_mod_cast hNp
    exact ⟨haN.1, le_trans haN.2 hNpZ⟩
  · rw [hB, card_translateBack272, himg, Finset.inter_univ,
      Erdos787Analytic.Sub357RothInput.card_castP276 hsub hpgt]
  · rw [hB, card_box261_one274, Finset.card_univ, ZMod.card p]

/-! ## §2. Amended packaging `Packaging286` / `DomPackaging286` -/

/-- **Amended packaging `Packaging286`:** Sub376 `Packaging281`
with the sharp midpoint clause replaced by the Sub391 growth
clause `midCount261 A' ≤ 2^{lossMid285 p} · midCount261 A`
(real form), density recorded.  Definitionally Sub391
`Packaging285`. -/
def Packaging286 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) : Prop :=
  ∃ (tt : Fin 1 → ℕ) (A' : Finset (Fin 1 → ℤ)),
    A' ⊆ box261 tt ∧
    (A'.card : ℝ)
      = ((translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
          : ℝ) ∧
    ((box261 tt).card : ℝ) = ((bohrSet D' ρ').card : ℝ) ∧
    density261 A' (box261 tt)
      = dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
    ((midCount261 A' : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub391DomPackaging.lossMid285 p)
        * ((midCount261 A : ℕ) : ℝ)

theorem packaging286_iff285 {p : ℕ} [NeZero p] {A : Finset (Fin 1 → ℤ)}
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    Packaging286 (A := A) D' ρ' x
      ↔ Erdos787Analytic.Sub391DomPackaging.Packaging285 (A := A) D' ρ' x :=
  Iff.rfl

/-- **Amended field `DomPackaging286`:** `DomPackaging285`
verbatim (header docstring) with conclusion `Packaging286`. -/
def DomPackaging286 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ∀ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        DissociatedSet D' →
        (∀ γ ∈ D', (1 / 4 : ℝ)
          ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖) →
        ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) →
        Packaging286 (A := A) D' ρ' x

/-- **`domPackaging286_discharge286`:** the amended field is a
theorem — Sub391 `domPackaging283_discharge285` (Sub380
`packaging282_of_any` compression + Sub391 `midCount_growth285`)
at the verbatim `DomPackaging285` hypotheses.  The Sanders
hypotheses (dissociated in `Spec_{1/4}`, `ρ'` formula) are not
needed for the growth clause; they give `Bsize281` downstream
(`packaging286_and_bsize286` below). -/
theorem domPackaging286_discharge286 : DomPackaging286 := by
  intro d0 hd0 Ns A hsub hdens p _inst hpgt hp25 D' ρ' x hDdis hDspec hρeq
  exact Erdos787Analytic.Sub391DomPackaging.domPackaging283_discharge285
    hd0 hsub hdens hpgt hp25 D' ρ' x hDdis hDspec hρeq

/-- The sharp field implies the amended field (growth factor
`2^{lossMid285 p} ≥ 1`): `DomPackaging286` is strictly weaker
than `DomPackaging285` as a *statement*, and is proved above
without assuming the sharp field. -/
theorem domPackaging286_of_domPackaging285286
    (h : Erdos787Analytic.Sub395Capstone12.DomPackaging285) :
    DomPackaging286 := by
  intro d0 hd0 Ns A hsub hdens p hpinst hpgt hp25 D' ρ' x hDdis hDspec hρeq
  haveI : NeZero p := hpinst
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hmid⟩ :=
    h hd0 hsub hdens hpgt hp25 D' ρ' x hDdis hDspec hρeq
  have hLnn : (0 : ℝ)
      ≤ Erdos787Analytic.Sub391DomPackaging.lossMid285 p := by
    unfold Erdos787Analytic.Sub391DomPackaging.lossMid285
    have h1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      linarith
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1)
  have h2ge : (1 : ℝ)
      ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub391DomPackaging.lossMid285 p) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub391DomPackaging.lossMid285 p) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hLnn
  refine ⟨tt, A', hAsub, hAcard, hboxcard, ?_, ?_⟩
  · unfold density261
    rw [hAcard, hboxcard, Erdos787Analytic.Sub333Rank1Succ.dens127_eq_translateBack272]
  · have hmidR : ((midCount261 A' : ℕ) : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
      exact_mod_cast hmid
    refine le_trans hmidR ?_
    calc ((midCount261 A : ℕ) : ℝ)
        = 1 * ((midCount261 A : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ (Erdos787Analytic.Sub391DomPackaging.lossMid285 p)
            * ((midCount261 A : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h2ge (Nat.cast_nonneg _)

/-- **`packaging286_and_bsize286`:** under the Sanders
hypotheses of Sub380 `bsize282_sanders` (constants
`1000 ≤ C10`, `0 ≤ Cd2, Cr`), the amended packaging and
`Bsize281` hold — routed through Sub380 `amended281`
(`Packaging282 ∧ Bsize281`) plus the Sub391 growth clause
(`midCount_growth285`, from `|A'| ≤ p` and `A` nonempty).
Sub381 `dom_piece_sanders283` pieces satisfy these hypotheses
verbatim. -/
theorem packaging286_and_bsize286 {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    {D' : Finset (AddChar (ZMod p) ℂ)} (hDdis : DissociatedSet D')
    (hDspec : ∀ γ ∈ D', (1 / 4 : ℝ)
      ≤ ‖fourierCoeff (densityOfSubset (A.image (castP276 p))) γ‖)
    {ρ' : ℝ} (hρeq : ρ' = 1 / (4 * ((D'.card : ℝ) + 1))) (x : ZMod p) :
    Packaging286 (A := A) D' ρ' x
      ∧ Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ') := by
  obtain ⟨hpack282, hBsize⟩ := amended281 hC10 hCd2 hCr hd0 hsub hdens
    hpgt hp25 hDdis hDspec hρeq x
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hdensA'⟩ := hpack282
  have hAne : A.Nonempty := (config_pos274 hdens).2
  have hA'cardNat : A'.card
      = (translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card := by
    exact_mod_cast hAcard
  have hmlep : A'.card ≤ p := by
    rw [hA'cardNat]
    refine le_trans (Finset.card_le_card (translateBack272_subset272 _ _ _)) ?_
    have hh := Finset.card_le_univ (bohrSet D' ρ')
    rwa [ZMod.card p] at hh
  exact ⟨⟨tt, A', hAsub, hAcard, hboxcard, hdensA',
    midCount_growth285 hAne hmlep⟩, hBsize⟩

/-! ## §3. Amended successor `StepProps286` (local NoMid + growth) -/

/-- Local (Sub395) `loss270` equals Sub361 `loss270` (identical
formula, as in Sub395 `stepProps270_local_of_361279`). -/
theorem loss270_local_eq361286 (Csize C10 Cd2 Cr d0 : ℝ) (r : ℕ) :
    Erdos787Analytic.Sub395Capstone12.loss270 Csize C10 Cd2 Cr d0 r
      = Erdos787Analytic.Sub361Capstone6.loss270 Csize C10 Cd2 Cr d0 r := by
  simp only [Erdos787Analytic.Sub395Capstone12.loss270,
    Erdos787Analytic.Sub361Capstone6.loss270]

/-- **Amended step predicate `StepProps286`:** Sub395 local
`StepProps270` fields (subset, `(1+1/1024)` density, rank,
local-`loss270` size) with the fifth conjunct replaced by the
growth clause `midCount261 c' ≤ 2^L · midCount261 c`.  At
`L = 0` this is the genuine predicate. -/
def StepProps286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ} (L d0 : ℝ)
    (c c' : Cfg265) : Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(Erdos787Analytic.Sub395Capstone12.loss270
      Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ)
    ≤ (2 : ℝ) ^ L * ((midCount261 c.2.2 : ℕ) : ℝ)

/-- Field audit: `StepProps286` is exactly Sub380
`StepProps270NoMid282` plus the growth clause. -/
theorem step286_iff_noMid_growth286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {L d0 : ℝ} {c c' : Cfg265} :
    StepProps286 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
        (Cr := Cr) L d0 c c'
      ↔ Erdos787Analytic.Sub380Packaging.StepProps270NoMid282
          (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
          (Cr := Cr) d0 c c'
        ∧ ((midCount261 c'.2.2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ L * ((midCount261 c.2.2 : ℕ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨⟨h1, h2, h3, ?_⟩, h5⟩
    rw [loss270_local_eq361286] at h4
    exact h4
  · intro h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    refine ⟨h1, h2, h3, ?_, h5⟩
    rw [loss270_local_eq361286]
    exact h4

/-- Sub391 `StepProps285` (Sub361-loss form) converts to the
local `StepProps286`. -/
theorem step286_of_step285286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {L d0 : ℝ} {c c' : Cfg265}
    (h : Erdos787Analytic.Sub391DomPackaging.StepProps285
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      L d0 c c') :
    StepProps286 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) L d0 c c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, h5⟩
  rw [loss270_local_eq361286]
  exact h4

/-- Genuine local `StepProps270` is `StepProps286` at loss `0`
(the form in which non-dom branches of a patched `step286`
would enter the chain). -/
theorem step286_zero_of_genuine286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : Erdos787Analytic.Sub395Capstone12.StepProps270
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 c c') :
    StepProps286 (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2)
      (Cr := Cr) 0 d0 c c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  simpa using h5

theorem genuine270_of_step286_zero286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} {c c' : Cfg265}
    (h : StepProps286 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr) 0 d0 c c') :
    Erdos787Analytic.Sub395Capstone12.StepProps270
      (K63 := K63) (Csize := Csize) (C10 := C10) (Cd2 := Cd2) (Cr := Cr)
      d0 c c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  simpa using h5

/-- **Packaging286 ⇒ successor** (Sub391
`step285_of_packaging285` in local form). -/
theorem step286_of_packaging286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ}
    {x : ZMod p}
    (hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x)
    (hpack : Packaging286 (A := A) D' ρ' x)
    (hBsize : Bsize281 Csize C10 Cd2 Cr d0 Ns (bohrSet D' ρ')) :
    ∃ c', StepProps286 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)
      (Erdos787Analytic.Sub391DomPackaging.lossMid285 p) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨c', hc'⟩ :=
    Erdos787Analytic.Sub391DomPackaging.step285_of_packaging285
      hd0 hsub hdens hg (packaging286_iff285 D' ρ' x |>.mp hpack) hBsize
  exact ⟨c', step286_of_step285286 hc'⟩

/-- **High-regime dom conversion, amended form (generic
constants):** Sub391 `dom_conversion285` in local form. -/
theorem dom_conversion286 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (hC10 : 1000 ≤ C10) (hCd2 : 0 ≤ Cd2) (hCr : 0 ≤ Cr)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps286 (K63 := K63) (Csize := Csize) (C10 := C10)
      (Cd2 := Cd2) (Cr := Cr)
      (Erdos787Analytic.Sub391DomPackaging.lossMid285 p) d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨c', hc'⟩ := Erdos787Analytic.Sub391DomPackaging.dom_conversion285
    hC10 hCd2 hCr hd0 hsub hdens hpgt hp25 hspec
  exact ⟨c', step286_of_step285286 hc'⟩

/-- **`step286_rank1_dom`:** the dom case of a patched
rank-1 step at the 278 constants, via the amended packaging.
Domination/`μ ≤ 1/2`/non-diagonality are kept to match the
`DomConv283` setup of Sub395 `domConv285` (they are unused by
the conversion, as in Sub381).  Conclusion is a local
`StepProps286` successor at `L = lossMid285 p`, not the genuine
`StepProps270` successor that `domConv285` produces modulo
`hPackaging285`. -/
theorem step286_rank1_dom {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    (_hμle : density261 A (box261 Ns) ≤ 1 / 2)
    (_hndiag : 2 < density261 A (box261 Ns) * (A.card : ℝ))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (_hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ))
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps286 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      (Erdos787Analytic.Sub391DomPackaging.lossMid285 p) d0 ⟨1, Ns, A⟩ c' :=
  dom_conversion286 C10_278_ge_1000_285 Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens hpgt hp25 hspec

/-! ## §4. Assembly arithmetic: definitions link, counterexample, conditional absorption -/

theorem log2_ge_half286 : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- `log 2 ≤ ℓ := log (2M/|T|)` when `|T| ≤ M` (Sub395
`final_arith279`, `hℓge`). -/
theorem ell_ge_log2_286 {M cardT : ℕ} (hcardpos : 0 < cardT)
    (hcardle : cardT ≤ M) :
    Real.log 2 ≤ Real.log (2 * (M : ℝ) / (cardT : ℝ)) := by
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hcardTposR]
  have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardle
  push_cast
  linarith

/-- `d0 ≤ ℓ / log 2` for `d0 = logb₂((M+1)/|T|)`
(Sub395 `final_arith279`, `hd0le`). -/
theorem d0_le_ell286 {M cardT : ℕ} {d0 : ℝ} (hcardpos : 0 < cardT)
    (hcardle : cardT ≤ M) (hM1 : 1 ≤ M)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ))) :
    d0 ≤ Real.log (2 * (M : ℝ) / (cardT : ℝ)) / Real.log 2 := by
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  rw [hd0eq]
  unfold Real.logb
  apply div_le_div_of_nonneg_right _
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff_of_pos_right hcardTposR]
  have hMcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  push_cast
  linarith

/-- `d0 ≥ 0` at the assembly definition. -/
theorem d0_nonneg286 {M cardT : ℕ} (hcardpos : 0 < cardT)
    (hcardle : cardT ≤ M) :
    (0 : ℝ) ≤ Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)) := by
  have hcardTposR : (0 : ℝ) < (cardT : ℝ) := by exact_mod_cast hcardpos
  have hcast : (cardT : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardle
  apply Real.logb_nonneg (by norm_num)
  rw [one_le_div hcardTposR]
  linarith

/-- **Counterexample to the sketched per-step bound.**
`logb₂(4M+1) ≤ ℓ + d0 + 3` fails at `M = |T| = 2^20`
(`ℓ = log 2 < 1`, `d0 = logb₂((M+1)/M) ≤ 1`, while
`logb₂(4M+1) > 22`).  So `lossMid285 p = 2·log₂(p+1)` with
`p ≤ 4M` is not `≤ 2(ℓ+d0+3)` uniformly; absorption into
`ΔC·ℓ^12` needs an extra hypothesis (next theorems) or a
sharper per-step loss. -/
theorem logb2_claim_false286 :
    ¬ (Real.logb 2 ((4 * (1048576 : ℝ)) + 1)
      ≤ Real.log (2 * (1048576 : ℝ) / (1048576 : ℝ))
        + Real.logb 2 (((1048576 : ℝ) + 1) / (1048576 : ℝ)) + 3) := by
  intro h
  have hLHS : (22 : ℝ) ≤ Real.logb 2 ((4 * (1048576 : ℝ)) + 1) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (22 : ℕ))
        ≤ Real.logb 2 ((4 * (1048576 : ℝ)) + 1) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have h2 : Real.logb 2 ((2 : ℝ) ^ (22 : ℕ)) = 22 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hℓ : Real.log (2 * (1048576 : ℝ) / (1048576 : ℝ)) ≤ 1 := by
    have h2 : (2 : ℝ) * (1048576 : ℝ) / (1048576 : ℝ) = 2 := by norm_num
    rw [h2]
    linarith [Real.log_two_lt_d9]
  have hd0 : Real.logb 2 (((1048576 : ℝ) + 1) / (1048576 : ℝ)) ≤ 1 := by
    have hle : ((1048576 : ℝ) + 1) / (1048576 : ℝ) ≤ 2 := by norm_num
    have hpos : (0 : ℝ) < ((1048576 : ℝ) + 1) / (1048576 : ℝ) := by positivity
    calc Real.logb 2 (((1048576 : ℝ) + 1) / (1048576 : ℝ))
        ≤ Real.logb 2 (2 : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hRHS : Real.log (2 * (1048576 : ℝ) / (1048576 : ℝ))
        + Real.logb 2 (((1048576 : ℝ) + 1) / (1048576 : ℝ)) + 3 ≤ 5 := by
    calc Real.log (2 * (1048576 : ℝ) / (1048576 : ℝ))
          + Real.logb 2 (((1048576 : ℝ) + 1) / (1048576 : ℝ)) + 3
        ≤ 1 + 1 + 3 := add_le_add (add_le_add hℓ hd0) (le_refl 3)
      _ = 5 := by norm_num
  exact (not_le_of_gt (lt_of_le_of_lt hRHS (by norm_num : (5 : ℝ) < 22)))
    (le_trans hLHS h)

/-- **Explicit absorption constant** for the conditional
arithmetic below: `ΔC286 = 110592 · Cstep265`
(`108 · 1024 · Cstep265`). -/
noncomputable def DeltaC286 : ℝ := 110592 * Cstep265

/-- **Conditional total-growth bound.**  Assume the per-step
loss bound `Lb ≤ 2(ℓ+d0+3)` (the hypothesis flagged by
`logb2_claim_false286`), the assembly links `ℓ ≥ 1/2`,
`d0 ≤ 2ℓ`, and the steps bound `n ≤ Cstep265·(d0+2)`.  Then
`(n·Lb)·log 2 ≤ DeltaC286·ℓ^12`.  Pure arithmetic:
`ℓ+d0+3 ≤ 9ℓ`, `d0+2 ≤ 6ℓ`, `n·Lb ≤ 108·Cstep265·ℓ²`,
`ℓ² ≤ 1024·ℓ^12` (from `ℓ ≥ 1/2`), `log 2 ≤ 1`. -/
theorem sumLoss_le_deltaC286 {d0 ell Lb : ℝ} {n : ℕ}
    (hd0 : 0 ≤ d0) (hell : (1 / 2 : ℝ) ≤ ell) (hd0le : d0 ≤ 2 * ell)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hLbnn : 0 ≤ Lb) (hLb : Lb ≤ 2 * (ell + d0 + 3)) :
    (n : ℝ) * Lb * Real.log 2 ≤ DeltaC286 * ell ^ 12 := by
  have hellnn : (0 : ℝ) ≤ ell := by linarith
  have hlog2le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hCstepnn : (0 : ℝ) ≤ Cstep265 := Cstep265_nonneg
  have h1 : ell + d0 + 3 ≤ 9 * ell := by linarith
  have h2 : Lb ≤ 18 * ell := by linarith
  have h3 : d0 + 2 ≤ 6 * ell := by linarith
  have h4 : Cstep265 * (d0 + 2) ≤ Cstep265 * (6 * ell) :=
    mul_le_mul_of_nonneg_left h3 hCstepnn
  have hprodnn : (0 : ℝ) ≤ (Cstep265 * (6 * ell)) * (18 * ell) :=
    mul_nonneg (mul_nonneg hCstepnn (mul_nonneg (by norm_num) hellnn))
      (mul_nonneg (by norm_num) hellnn)
  have hBnn : (0 : ℝ) ≤ Cstep265 * (6 * ell) :=
    mul_nonneg hCstepnn (mul_nonneg (by norm_num) hellnn)
  have h5 : (n : ℝ) * Lb ≤ (Cstep265 * (6 * ell)) * (18 * ell) :=
    mul_le_mul (le_trans hn h4) h2 hLbnn hBnn
  have h6 : (Cstep265 * (6 * ell)) * (18 * ell)
      = 108 * Cstep265 * ell ^ 2 := by ring
  have h7 : ell ^ 2 ≤ 1024 * ell ^ 12 := by
    have h10 : ((1 / 2 : ℝ)) ^ 10 ≤ ell ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hell 10
    have hh : (1024 : ℝ) * ((1 / 2 : ℝ)) ^ 10 ≤ 1024 * ell ^ 10 :=
      mul_le_mul_of_nonneg_left h10 (by norm_num)
    norm_num at hh
    have h12 : ell ^ 12 = ell ^ 2 * ell ^ 10 := by
      rw [show (12 : ℕ) = 2 + 10 by norm_num, pow_add]
    have hnn : (0 : ℝ) ≤ ell ^ 2 := by positivity
    calc ell ^ 2 = ell ^ 2 * 1 := (mul_one _).symm
      _ ≤ ell ^ 2 * (1024 * ell ^ 10) :=
          mul_le_mul_of_nonneg_left hh hnn
      _ = 1024 * ell ^ 12 := by rw [h12]; ring
  calc (n : ℝ) * Lb * Real.log 2
      ≤ ((Cstep265 * (6 * ell)) * (18 * ell)) * 1 :=
        mul_le_mul h5 hlog2le1 hlog2nn hprodnn
    _ = 108 * Cstep265 * ell ^ 2 := by rw [h6]; ring
    _ ≤ 108 * Cstep265 * (1024 * ell ^ 12) :=
        mul_le_mul_of_nonneg_left h7
          (mul_nonneg (by norm_num) hCstepnn)
    _ = DeltaC286 * ell ^ 12 := by unfold DeltaC286; ring

/-- **Assembly form (conditional).**  At
`d0 = logb₂((M+1)/|T|)`, `ℓ = log(2M/|T|)`, `|T| ≤ M`,
under the extra per-step hypothesis
`logb₂(p+1) ≤ ℓ + d0 + 3` and the steps bound
`n ≤ Cstep265·(d0+2)`: total growth
`(n · lossMid285 p) · log 2 ≤ DeltaC286 · ℓ^12`. -/
theorem total_growth_le_of_assembly286 {M cardT p n : ℕ} {d0 : ℝ}
    (hcardpos : 0 < cardT) (hcardle : cardT ≤ M) (hM1 : 1 ≤ M)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hlogp : Real.logb 2 ((p : ℝ) + 1)
      ≤ Real.log (2 * (M : ℝ) / (cardT : ℝ)) + d0 + 3)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2)) :
    (n : ℝ)
        * Erdos787Analytic.Sub391DomPackaging.lossMid285 p * Real.log 2
      ≤ DeltaC286 * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12 := by
  set ell : ℝ := Real.log (2 * (M : ℝ) / (cardT : ℝ)) with helldef
  have hellnn : (0 : ℝ) ≤ ell :=
    le_trans (by linarith [Real.log_two_gt_d9]) (ell_ge_log2_286 hcardpos hcardle)
  have hellhalf : (1 / 2 : ℝ) ≤ ell :=
    le_trans log2_ge_half286 (ell_ge_log2_286 hcardpos hcardle)
  have hd0nn : (0 : ℝ) ≤ d0 := by
    rw [hd0eq]; exact d0_nonneg286 hcardpos hcardle
  have hd0le2 : d0 ≤ 2 * ell := by
    have step1 := d0_le_ell286 hcardpos hcardle hM1 hd0eq
    rw [← helldef] at step1
    have hinv : (Real.log 2)⁻¹ ≤ 2 := by
      have hh := one_div_le_one_div_of_le (show (0 : ℝ) < 1 / 2 by norm_num)
        log2_ge_half286
      simpa using hh
    calc d0 ≤ ell / Real.log 2 := step1
      _ = ell * (Real.log 2)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ell * 2 := mul_le_mul_of_nonneg_left hinv hellnn
      _ = 2 * ell := by ring
  have hLb : Erdos787Analytic.Sub391DomPackaging.lossMid285 p
      ≤ 2 * (ell + d0 + 3) := by
    unfold Erdos787Analytic.Sub391DomPackaging.lossMid285
    linarith [hlogp]
  have hLbnn : (0 : ℝ)
      ≤ Erdos787Analytic.Sub391DomPackaging.lossMid285 p := by
    unfold Erdos787Analytic.Sub391DomPackaging.lossMid285
    have h1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      linarith
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1)
  exact sumLoss_le_deltaC286 hd0nn hellhalf hd0le2 hn hLbnn hLb

/-! ## §5. `seqCfg286` consumption patch (replaces sharp `hcount`) -/

/-- **Patched `hcount` (growth form):** every step grows
`midCount261` by at most `2^{L i}`, `L i ≤ Lb`, initial
`midCount ≤ B` (at assembly `B = midRepInt T` via
`initA0265_midCount`): `midCount (seq n) ≤ 2^{n·Lb}·B`.
Sub391 `seq_midCount_le_rpow285` + initial bound. -/
theorem hcount286_growth {seq : ℕ → Cfg265} {L : ℕ → ℝ} {Lb B : ℝ}
    (hL : ∀ i, L i ≤ Lb)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ))
    (hinit : ((midCount261 (seq 0).2.2 : ℕ) : ℝ) ≤ B) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Lb) * B :=
  le_trans (Erdos787Analytic.Sub391DomPackaging.seq_midCount_le_rpow285
    hL hstep n)
    (mul_le_mul_of_nonneg_left hinit (Real.rpow_nonneg (by norm_num) _))

/-- **Freeze/step dichotomy form** (mirrors the Sub395
`hcount` induction: `nextCfg277_of_not` freeze steps and
`nextCfg277_step` successor steps): if each step is frozen
(`seq (i+1) = seq i`, growth factor `1 ≤ 2^{L i}` as
`L i ≥ 0`) or a growth step, the patched `hcount` bound
holds for all `n`. -/
theorem hcount286_freeze_or_growth {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lb B : ℝ}
    (hLnn : ∀ i, 0 ≤ L i) (hL : ∀ i, L i ≤ Lb)
    (hstep : ∀ i, seq (i + 1) = seq i
      ∨ ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ))
    (hinit : ((midCount261 (seq 0).2.2 : ℕ) : ℝ) ≤ B) (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Lb) * B := by
  have hall : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ) := by
    intro i
    rcases hstep i with hfr | hg
    · rw [hfr]
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (L i) := by
        calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
          _ ≤ (2 : ℝ) ^ (L i) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (hLnn i)
      calc ((midCount261 (seq i).2.2 : ℕ) : ℝ)
          = 1 * ((midCount261 (seq i).2.2 : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h2ge (Nat.cast_nonneg _)
    · exact hg
  exact hcount286_growth hL hall hinit n

/-- **Patched terminal transfer + absorption** (replaces
Sub395 `hcount` → `hm279` → `final_arith279` interface at
the `hmany` site): a terminal many bound
`X ≤ midCount (seq n)` transfers to `X ≤ 2^{n·Lb}·B`, and
under the budget `((n·Lb)·log 2) ≤ (Cbig − C)·ℓ^12` the
exponentiated conclusion holds against `B` itself at the
enlarged constant `Cbig` (Sub391 `exp_absorb_growth285`).
With `total_growth_le_of_assembly286`, `Cbig = C + DeltaC286`
suffices conditionally on `logb₂(p+1) ≤ ℓ+d0+3`. -/
theorem terminal_absorb286 {seq : ℕ → Cfg265} {L : ℕ → ℝ}
    {Lb B C Cbig ell cardT : ℝ} {n : ℕ}
    (hL : ∀ i, L i ≤ Lb)
    (hstep : ∀ i, ((midCount261 (seq (i + 1)).2.2 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (L i) * ((midCount261 (seq i).2.2 : ℕ) : ℝ))
    (hinit : ((midCount261 (seq 0).2.2 : ℕ) : ℝ) ≤ B)
    (hmany : cardT ^ 2 * Real.exp (-(C * ell ^ 12))
      ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ))
    (hS : ((n : ℝ) * Lb) * Real.log 2 ≤ (Cbig - C) * ell ^ 12) :
    cardT ^ 2 * Real.exp (-(Cbig * ell ^ 12)) ≤ B := by
  have hgrow := hcount286_growth hL hstep hinit n
  exact Erdos787Analytic.Sub391DomPackaging.exp_absorb_growth285
    (le_trans hmany hgrow) hS

end Erdos787Analytic.Sub398DomPackaging285

#print axioms Erdos787Analytic.Sub398DomPackaging285.compression_sharp_false286
#print axioms Erdos787Analytic.Sub398DomPackaging285.packaging281_empty286
#print axioms Erdos787Analytic.Sub398DomPackaging285.domPackaging286_discharge286
#print axioms Erdos787Analytic.Sub398DomPackaging285.domPackaging286_of_domPackaging285286
#print axioms Erdos787Analytic.Sub398DomPackaging285.packaging286_and_bsize286
#print axioms Erdos787Analytic.Sub398DomPackaging285.step286_iff_noMid_growth286
#print axioms Erdos787Analytic.Sub398DomPackaging285.step286_of_packaging286
#print axioms Erdos787Analytic.Sub398DomPackaging285.dom_conversion286
#print axioms Erdos787Analytic.Sub398DomPackaging285.step286_rank1_dom
#print axioms Erdos787Analytic.Sub398DomPackaging285.logb2_claim_false286
#print axioms Erdos787Analytic.Sub398DomPackaging285.sumLoss_le_deltaC286
#print axioms Erdos787Analytic.Sub398DomPackaging285.total_growth_le_of_assembly286
#print axioms Erdos787Analytic.Sub398DomPackaging285.hcount286_freeze_or_growth
#print axioms Erdos787Analytic.Sub398DomPackaging285.terminal_absorb286
