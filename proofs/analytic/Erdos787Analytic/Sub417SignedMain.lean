import Erdos787Analytic.Sub370WeightedAt
import Erdos787Analytic.Sub218SignedMain
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub222TripleTau219
import Erdos787Analytic.Sub415WeightedFourier
import Erdos787Analytic.Sub263SignedMain
import Erdos787Analytic.Sub412KMFinal

/-!
# Sub416 (scratch): `SignedMainInput257(D219)` discharge modulo one core

Scratch only: `C:\Temp\opencode\sub416_signedmain.lean`. No edits to
`proofs/`, `verify_all.py`, `README.md`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub416_signedmain.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Corrections to the assignment premises (audited in-tree)

* `SignedMainInput257` is defined in **Sub263SignedMain §1** (lines
  87-93), not in Sub218. Sub218 defines `SignedMain216`'s triple form:
  `tripleCount218`, `weightedTriple218`, `TripleTau218`, `part216`
  rewrite (`part216_eq_weightedTriple218`). §1 below copies the Sub263
  definition verbatim under a 416 name and proves it is `Iff.rfl` to the
  in-tree one.
* There is **no global `D219` definition, no `modelSq219` definition and
  no Freiman-transfer lemma** in Sub219ModelSq (grep: no `transfer`,
  `modelSq`, `Freiman`). `D219` is the existential witness `η, D` of
  `exists_eta_D219` / `tailGain217_at_produced219`; the "model" second
  moment is `A219` (Sub219 §3), with snoc recursion `A219_succ219` and
  outside gain `A219_le_of_not_mem_closure219` **only for**
  `2ψ ∉ closure(D)`. Sub219's header (lines 35-38) states explicitly:
  "`SignedMain216(D219)` is *not* proved here (in Sub218's terms,
  `TripleTau218(D219)` remains the open input)". So Sub219 does **not**
  close `SignedMainInput257(D219)`; §2 below restates its proved tail
  half and isolates the head as the single core.
* The claimed equivalence `SignedMainInput257(D219) ⇔ TripleTau218(D219)`
  is **not proved in-tree and is false as an inequality implication in
  the ⇐ direction**: only `SignedMain ⇒ Triple` is proved
  (Sub218 `tripleTau218_of_signedMain218`, Sub222
  `tripleTau219_of_signedMain216`). `TripleTau219` is the `Part216`
  lower bound `(3/4)ατ#good ≤ Part216 = main0 + Re(err)`, which does
  not bound `Re` below when `main0 = Σα|E_y|` is large
  (`tripleLower_not_implies_signedLower_arith416`: abstract
  counterexample `main0=100, X=1, Re=-90`). What `TripleTau219` does
  give is `PartLower257` (`3/8`, Sub263) hence `WeightedAt`
  (`weightedAt_of_tripleTau219_D219416` below, via Sub219's proved
  `TailGain217` at `D219`).
* Snoc recursion does not close the head: Sub271SignedMainRec proves
  the exact univ cross-moment recursion but its verdict (§3, §6) is
  diagonal→off-diagonal coupling inside `M_{D219}` (no `η219` gain
  there) and the `1/|E_y|` weight breaks snoc orthogonality,
  univ→good costing `≥ α⁻¹(2K)^{r-1}` against budget. The `A219_succ219`
  recursion restated in §2 is the tail-side reason `D219` works outside
  `closure(D)`; inside `M_{D219}` it gives no gain. Hence exactly one
  core remains, stated in §3.
* KM: `KMInput230le265` is now unconditional
  (`Sub412KMFinal.exists_KMInput412`, §4). At produced tuples Sub366
  `hp1_restricted` applies it at representatives `M = N`, `|T| = |S|`,
  with `ℓ = log(2N/|S|) ≤ 1000·log kf + 3000` (proved in-tree,
  Sub366/Sub263 `budget_at_produced257`), **not** `ℓ ≈ log N ≈ kf^13`:
  the `kf^13/2048` scale is `log|S|` (Sub227), which cancels in
  `log(2N/|S|)`. The assignment's `D^12 ≈ kf^156 ≫ 363kf` fear
  conflates `log N` with `log(2N/|S|)`. The actual KM blockage,
  formalized in-tree (Sub370 §2/§4, restated in §4), is different:
  (i) KM's signed content at produced tuples is level 0 only
  (`km_level0_only279`: one fibre `T=S`, `r=0`, main term essentially
  cancelled `Re(err215 S S) ≥ -α|S|²`); (ii) the crude absolute
  conversion exceeds the `SignedMainInput257` allowance by
  `≥ 4·exp(kf^13/2048)` (`absBound_exceeds_allowance_exp279`), the
  `|S|` slack going the wrong way. So KM alone does not discharge
  `CoreS416`; the core is the genuine signed-cancellation statement.

## What is proved here

* §1: verbatim `SignedMainInput257416` + `Iff.rfl` to Sub263's def.
* §2: Sub219 audit restatements (`A219_succ219` snoc recursion,
  `A219_le_of_not_mem_closure219` outside gain,
  `specB219_le_A219_div219`, `tailGain217_at_produced219` packaged as
  `exists_D219_tail416`), the exact `part216 = main0 + Re(err)` split,
  and the signed bound ⇔ Σ_y triple-sum form
  (`signed_iff_tripleSum416`, via Sub218 `part216_eq_weightedTriple218`).
* §3: `CoreS416` (the single signed core at produced `D219` tuples,
  verbatim `Re ≥ -(1/4)ατ(r)#good_r` over `M_{D219}∖{0}`), and
  `signedMain257_discharge416 : CoreS416 kf →` (∃η D219 with all Sub219
  data + `TailGain217` + `SignedMainInput257` at that `D`), hence
  `weightedAt416_of_coreS416 : CoreS416 kf → WeightedAt kf` (Sub370).
  Also `weightedAt_of_tripleTau219_D219416`: the weaker triple core
  `(3/4)`-Part form at `D219` + Sub219 tail ⇒ `WeightedAt` directly
  (via Sub263 `PartLower257`/`avgPairWeak_level_of_partLower257`), and
  the abstract counterexample showing triple ⇏ signed.
* §4: KM restatements: unconditional existence (Sub412), level-0-only
  content at produced tuples (Sub370 `km_level0_only279`), the
  `≥4exp(kf^13/2048)` absolute-conversion failure (Sub370
  `absBound_exceeds_allowance_exp279`), the produced budget
  (`log(2N/|S|) ≤ 1000 log kf + 3000`, Sub263), and Sub415's
  `fourier_pair413` identity (the signed sum is
  `N²Σ_ψ Ŝ(ψ+ψ)conj(Ê_y ψ)²`, no `σ∈{±1}` weight form).

## What is NOT proved

`CoreS416` itself, from KM or otherwise. By §2/§4 the tail half is
Sub219-proved, the head (inside `M_{D219}`) is exactly `CoreS416`;
KM supplies only level 0 and the absolute route loses
`≥4exp(kf^13/2048)`. Sub415's `Hfourier413` is a stronger
per-fibre absolute sufficient condition, not supplied by Chang/sampling.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub222TripleTau219
open Erdos787Analytic.Sub263SignedMain
open Erdos787Analytic.Sub370WeightedAt
open Erdos787Analytic.Sub302KmAssembly
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub417SignedMain

set_option maxRecDepth 8192

/-! ## §1. `SignedMainInput257` verbatim (Sub263SignedMain §1, lines 87-93) -/

/-- **Verbatim restatement** of Sub263SignedMain `SignedMainInput257`
(lines 83-93): `∀ r, 1 ≤ r → r < kf → -((1/4)·α·τ(r)·#good_r) ≤
Re(errSumPart215 S τ₁ K r ((mainSet215 D).filter (· ≠ 0)))`, where
`α = |S|/N`, `τ(r) = tau44 τ₁ K r`. (The assignment attributed this
def to Sub218; in-tree it is Sub263, the level restriction of Sub216
`SignedMain216`. Sub218's contribution is the triple-count rewrite
`part216_eq_weightedTriple218` used in §2.) -/
def SignedMainInput257416 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    -((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re

/-- The verbatim copy is definitionally the in-tree definition. -/
theorem signedMainInput257416_iff_257 {kf N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (D : Finset (AddChar (ZMod N) ℂ)) :
    SignedMainInput257416 (kf := kf) S τ₁ K D
      ↔ SignedMainInput257 (kf := kf) S τ₁ K D :=
  Iff.rfl

/-- Level-unrestricted form (`SignedMain216`, Sub216 §4 lines 563-569),
restated: the `∀ r ≥ 1` version of the same signed bound. -/
def SignedMain216416 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ)
    (D : Finset (AddChar (ZMod N) ℂ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    -((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re

theorem signedMainInput257416_of_signedMain216416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {D : Finset (AddChar (ZMod N) ℂ)}
    (h : SignedMain216416 S τ₁ K D) :
    SignedMainInput257416 (kf := kf) S τ₁ K D :=
  fun r hr1 _ => h r hr1

/-! ## §2. Sub219 audit: snoc recursion, outside gain, tail at D219, split -/

/-- **Snoc recursion (Sub219 `A219_succ219` restated)**:
`A_{r+1}(ψ) = N Σ_χ |T̂(ψ-χ)|² A_r(χ)`, `T = 2S`,
`A_r(ψ) = Σ_{y∈univ^r}|Ê_y(ψ)|²`. This is the exact recursion behind
Sub219's tail gain; it is an *unweighted univ* identity (the
`1/|E_y|`-weighted good-fibre sum is not preserved by it, cf. Sub271). -/
theorem snoc_recursion416 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ : AddChar (ZMod N) ℂ) :
    A219 S (r + 1) ψ
      = (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2
            * A219 S r χ :=
  A219_succ219 S r ψ

/-- **Outside gain (Sub219 `A219_le_of_not_mem_closure219` restated)**:
if the `η`-large spectrum of `S` lies in `closure(D)` then for
`2ψ ∉ closure(D)`, `A_r(ψ) ≤ (r+1)η²·|S|^{r+2}/N²`. The hypothesis
`2ψ ∉ closure(D)` is essential: inside `M_D` (i.e. `2ψ ∈ closure(D)`)
Sub219 gives no bound — that region is exactly `CoreS416`. -/
theorem outside_gain416 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (D : Finset (AddChar (ZMod N) ℂ)) {η : ℝ} (hη : 0 ≤ η)
    (hspan : ∀ χ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => η ≤ ‖fourierCoeff (densityOfSubset S) ψ‖),
      χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)))
    (r : ℕ) (ψ : AddChar (ZMod N) ℂ)
    (hψ : ψ + ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ))) :
    A219 S r ψ ≤ ((r : ℝ) + 1) * η ^ 2 * ((S.card : ℝ) ^ (r + 2) / (N : ℝ) ^ 2) :=
  A219_le_of_not_mem_closure219 hNodd S D hη hspan r ψ hψ

/-- `B_{r,ψ} ≤ A_r(ψ)/τ(r)` (Sub219 `specB219_le_A219_div219` restated):
the bridge from the univ second moment `A_r` to the good-fibre
spectral weights `B`. Note the direction: it upper-bounds `B` by the
univ quantity, losing the good/univ ratio — the loss quantified in
Sub370 §2 / §4 below. -/
theorem specB_le_A_div416 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K) {r : ℕ} (hr : 1 ≤ r)
    (ψ : AddChar (ZMod N) ℂ) :
    specB215 S τ₁ K r ψ
      ≤ A219 S r ψ / Sub44Propagation.tau44 τ₁ K r :=
  specB219_le_A219_div219 hτ₁pos hKpos hr ψ

/-- **The `D219` package (Sub219 `tailGain217_at_produced219` restated)**:
at a produced tuple there is a single tiny-`η219` Chang set `D`
(dissociated, `‖Ŝ‖ ≤ α·η ≤ α/2` outside its closure, `SumSqB217`
levels, `TailGain217`). This is all Sub219 proves about `D219`: the
tail. Its header explicitly does not claim `SignedMain216(D219)`. -/
theorem exists_D219_tail416 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)), 0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
      ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
      ∧ (∀ r : ℕ, 1 ≤ r → r < kf →
          (∑ ψ ∈ outSet216 D,
              (specB215 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r ψ) ^ 2)
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)
                * (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ))) r) ^ 2
                * ((goodPrefixes (X''.image f)
                    (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                      (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) ^ 2)
              / (16 * (N : ℝ) ^ 4))
      ∧ TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D :=
  tailGain217_at_produced219 hprod

/-- **Exact split of `Part216`** (Sub216 §2 definition, restated):
`Part216 = Σ_{good_r} α|E_y| + Re(errSumPart_{M_D∖{0}})`. The first
term is the "main0" of §3; the second is the signed sum in
`SignedMainInput257`. -/
theorem part216_eq_main_add_re416 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (D : Finset (AddChar (ZMod N) ℂ)) :
    part216 S τ₁ K r D
      = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        + (errSumPart215 S τ₁ K r
            ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re :=
  rfl

/-- **Signed bound ⇔ Σ_y triple-sum form** (via Sub218 §1
`part216_eq_weightedTriple218`): at level `r`,
`Re(errSumPart_{M_D∖{0}}) ≥ -(1/4)ατ(r)#good_r` iff
`(|M_D|/N)·Σ_{y∈good_r} Triple_y/|E_y| ≥ Σα|E_y| - (1/4)ατ(r)#good_r`,
where `Triple_y = tripleCount218 S E_y D`
(`#{t∈2S, a,b∈E_y : a+b-t ∈ ann(M_D)}`) and the sum is
`weightedTriple218`. This is the exact `Σ_y`-form of the signed core;
`TripleTau219`'s `(3/4)ατ#good` RHS is weaker because
`Σα|E_y| ≥ ατ#good` (Sub216 `alpha_tau_card_le_main0216`). -/
theorem signed_iff_tripleSum416 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (-((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re)
    ↔ ((∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        - (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((mainSet215 D).card : ℝ) / (N : ℝ) * weightedTriple218 S τ₁ K r D) := by
  classical
  have hdef := part216_eq_main_add_re416 S τ₁ K r D
  have hpart := part216_eq_weightedTriple218 hNodd S τ₁ K r D
  constructor <;> intro h <;> linarith [hdef, hpart, h]

/-! ## §3. The single core `CoreS416` and its discharge -/

/-- **CoreS416 (the one remaining inequality)**: at every produced
tuple, at the Sub219 `D219` witness `D` (dissociated, tiny-`η` tail
bound `‖Ŝ‖ ≤ αη` and `≤ α/2` outside `closure(D)`, `TailGain217`),
the signed main lower bound at levels `1 ≤ r < kf`:
`-((1/4)·α·τ(r)·#good_r) ≤ Re(errSumPart_{M_D∖{0}})`, with
`S = X''.image f`, `α = |S|/N`, `τ₁ = tau1Canon S`,
`K = 8·exp(363·kf)`. By `signed_iff_tripleSum416` this is the Σ_y
triple form `(|M_D|/N)Σ Triple_y/|E_y| ≥ Σα|E_y| - (1/4)ατ#good`.
No other hypothesis is used in the discharge below: tail =
Sub219-proved, head = exactly this. -/
def CoreS416 (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    ∀ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
      0 ≤ η → η ≤ 1 / 2 → DissociatedSet D →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η) →
      (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
        ‖fourierCoeff (ind215 (X''.image f)) ψ‖
          ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) →
      TailGain217 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) D →
      ∀ r : ℕ, 1 ≤ r → r < kf →
        -((1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
            * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ))) r
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ))
          ≤ (errSumPart215 (X''.image f)
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) r
              ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re

/-- **`signedMain257_discharge416`**: modulo exactly `CoreS416`, at
every produced tuple the Sub219 `D219` witness carries
`SignedMainInput257` (verbatim Sub263 form), together with all of
Sub219's proved tail data. Proof: instantiate `CoreS416` at the
`D219` from `tailGain217_at_produced219` (`exists_D219_tail416`);
no further input. -/
theorem signedMain257_discharge416 {kf : ℕ} (hC : CoreS416 kf) :
    ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∃ (η : ℝ) (D : Finset (AddChar (ZMod N) ℂ)),
        0 ≤ η ∧ η ≤ 1 / 2 ∧ DissociatedSet D
        ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
            ‖fourierCoeff (ind215 (X''.image f)) ψ‖
              ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * η)
        ∧ (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
            ‖fourierCoeff (ind215 (X''.image f)) ψ‖
              ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2)
        ∧ TailGain217 (kf := kf) (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) D
        ∧ SignedMainInput257 (kf := kf) (X''.image f)
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) D := by
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨η, D, hηnn, hηle, hdis, hηout, hαhalf, _hsumSq, hTail⟩ :=
    exists_D219_tail416 hprod
  exact ⟨η, D, hηnn, hηle, hdis, hηout, hαhalf, hTail,
    fun r hr1 hrkf => hC hprod η D hηnn hηle hdis hηout hαhalf hTail r hr1 hrkf⟩

/-- **`WeightedAt` modulo exactly `CoreS416`**: via the discharge
above and Sub370 `weightedAt_of_signedMainExists279` (existential-`D`
form; internally Sub263 `PartLower257` + Sub219 tail). This is the
sole remaining input to `Sub401Endpoint.g787_of_KM_and_weighted287`
once KM is discharged (Sub412): `CoreS416` replaces `WeightedAt`. -/
theorem weightedAt416_of_coreS416 {kf : ℕ} (hC : CoreS416 kf) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  apply weightedAt_of_signedMainExists279
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨_η, D, _hηnn, _hηle, _hdis, _hηout, hαhalf, hTail, hSigned⟩ :=
    signedMain257_discharge416 hC hprod
  exact ⟨D, hαhalf, hTail, hSigned⟩

/-- **Signed ⇒ triple (level form, `(3/4)`-Part)**: if the signed
bound holds at level `r` then
`(3/4)ατ#good ≤ Part216` (main0 `≥ ατ#good` by Sub216, signed error
`≥ -(1/4)ατ#good`). This is the proved direction of the assignment's
claimed equivalence (cf. Sub218 `tripleTau218_of_signedMain218`). -/
theorem part_ge_threeQuarters_of_signedLevel416 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {r : ℕ} (hr1 : 1 ≤ r)
    (D : Finset (AddChar (ZMod N) ℂ))
    (hSigned : -((1 / 4) * ((S.card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      ≤ (errSumPart215 S τ₁ K r
          ((mainSet215 D).filter (fun ψ : AddChar (ZMod N) ℂ => ψ ≠ 0))).re) :
    (3 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ part216 S τ₁ K r D := by
  classical
  have hmain := alpha_tau_card_le_main0216 S τ₁ K hr1
  rw [part216_eq_main_add_re416]
  linarith [hmain, hSigned]

/-- **Triple ⇏ signed (abstract arithmetic counterexample)**: the
`(3/4)`-Part lower bound `main0 + Re ≥ (3/4)X` does not imply the
signed bound `Re ≥ -(1/4)X` when `main0` is large. Hence
`TripleTau219(D219)` cannot be identified with `SignedMainInput257(D219)`
as the assignment/Sub415 header suggest; only ⇒ holds. (A realized
`S` counterexample is not needed: the implication between the two
inequality *forms* already fails, since `main0` ranges over
`Σα|E_y| ≥ ατ#good` with no upper bound at the `ατ#good` scale.) -/
theorem tripleLower_not_implies_signedLower_arith416 :
    ¬ ∀ main0 X Re : ℝ, 0 ≤ X → (3 / 4) * X ≤ main0 + Re → -((1 / 4) * X) ≤ Re := by
  intro h
  have h1 := h 100 1 (-90) (by norm_num) (by norm_num)
  norm_num at h1

/-- **`WeightedAt` modulo the weaker triple core at `D219`**:
if at every produced tuple some `D219`-data `D` (Chang `α/2` tail,
`TailGain217` — both supplied by Sub219 for its `D219`) carries
`TripleTau219` (`(3/4)`-Part form, Sub222), then `WeightedAt kf`.
Proof: `(3/4) ≤ Part216` implies `PartLower257` (`3/8`, Sub263)
since `ατ#good ≥ 0`; then Sub263
`avgPairWeak_level_of_partLower257` levelwise with `αK ≥ 8`
(Sub216) and `TailGain217` at `D`. Antecedents verbatim Sub370 §1.
Note: this weaker core suffices for `WeightedAt` but, by the
counterexample above, does **not** yield `SignedMainInput257`. -/
theorem weightedAt_of_tripleTau219_D219416 {kf : ℕ}
    (hTripleCore : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      ∃ D : Finset (AddChar (ZMod N) ℂ),
        (∀ ψ ∉ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)),
          ‖fourierCoeff (ind215 (X''.image f)) ψ‖
            ≤ (((X''.image f).card : ℝ) / (N : ℝ)) / 2) ∧
        TailGain217 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D ∧
        TripleTau219 (kf := kf) (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) D) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨D, hDtail, hTailGain, hTriple⟩ := hTripleCore hprod
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4))) hNpos
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  -- (3/4)-Part (TripleTau219, Sub222) ⇒ (3/8)-Part (PartLower257, Sub263)
  have hTriplePart : (3 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
      ≤ part216 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r D :=
    (tripleTau219_iff_part219 hNodd _ _ _ D).mp hTriple r hr1 hrkf
  have hαnn : (0 : ℝ) ≤ ((X''.image f).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hXnn : (0 : ℝ) ≤ (((X''.image f).card : ℝ) / (N : ℝ))
      * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r
      * ((goodPrefixes (X''.image f)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ) :=
    mul_nonneg (mul_nonneg hαnn
      (Sub44Propagation.tau44_pos hτpos hKpos r).le) (Nat.cast_nonneg _)
  have hPart38 : (3 / 8) * (((X''.image f).card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
      ≤ part216 (X''.image f) (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r D := by
    linarith [hTriplePart, hXnn]
  exact avgPairWeak_level_of_partLower257 hNodd hSpos hτpos hKpos hr1 D
    hDtail hαK8 hPart38 (hTailGain r hr1 hrkf)

/-! ## §4. KM attempt: unconditional, level-0 only, absolute conversion fails -/

/-- **KM is unconditional** (Sub412KMFinal `exists_KMInput412` restated):
`∃ C, 0 < C ∧ KMInput230le265 C`, no hypotheses. -/
theorem exists_KMInput416 : ∃ C : ℝ, 0 < C ∧ KMInput230le265 C :=
  Erdos787Analytic.Sub412KMFinal.exists_KMInput412

/-- Produced budget (Sub263 `budget_at_produced257` restated):
`8 ≤ αK`, density floor, and the key log-ratio bound
`log(2N/|S|) ≤ 1000·log kf + 3000` with `0 ≤ log(2N/|S|)`. This is the
correct `ℓ` in KM's exponent at produced tuples: `ℓ = log(2N/|S|)`,
bounded by `O(log kf)` via the density floor `α ≥ 1/(17(Dd kf)^4)`,
not by `log N ≈ log|S| ≥ kf^13/2048` (Sub227). The `kf^13` scale
cancels in the ratio `2N/|S|`. -/
theorem budget_at_produced416 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (8 : ℝ) ≤ (((X''.image f).card : ℝ) / (N : ℝ))
        * (8 * Real.exp (363 * (kf : ℝ)))
      ∧ 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
        ≤ ((X''.image f).card : ℝ) / (N : ℝ)
      ∧ 0 ≤ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
      ∧ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
        ≤ 1000 * Real.log (kf : ℝ) + 3000 :=
  budget_at_produced257 hprod

/-- Exponent monotonicity at produced scale: if
`ℓ = log(2N/|S|) ≤ B = 1000·log kf + 3000` (previous theorem) and
`0 ≤ C`, then `C·ℓ^12 ≤ C·B^12`. KM's `exp(-Cℓ^12)` at produced
tuples is therefore controlled by the budget
`C·B^12 + 3 ≤ 363·kf` of Sub366 `hp1_restricted` — the
`(log kf)^12 ≪ kf` regime, not the assignment's feared
`kf^156` regime, which came from substituting `log N` for `ℓ`. -/
theorem km_exponent_mono416 {C ℓ B : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ)
    (hℓB : ℓ ≤ B) : C * ℓ ^ 12 ≤ C * B ^ 12 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ hℓB 12) hC

/-- **KM at produced tuples is level-0 only** (Sub370 `km_level0_only279`
restated): `KMInput230le265 C` + budget `C(1000 log kf+3000)^12+3 ≤ 363kf`
gives hp1 `|S|²/(8exp(363kf)) ≤ midRepSum44 S` (Sub366 `hp1_restricted`,
at representatives `M=N`, `|T|=|S|`) whose entire signed content is
`Re(err215 S S) ≥ -α|S|²` — one fibre `T=S`, all characters, `r=0`,
main term essentially cancelled. It gives no `1 ≤ r` weighted bound
over `good_r` and none restricted to `M_{D219}`; hence it does not
yield `CoreS416`. (The budget is eventual in `kf` for fixed `C`;
its eventuality is not reproved here — Sub370 states it as a
hypothesis, Sub366 consumes it.) -/
theorem km_level0_only416 {C : ℝ} (hC : 0 < C) (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hk2 : 2 ≤ kf)
    (hbudget : C * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (((X''.image f).card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)
      ∧ -((((X''.image f).card : ℝ) / (N : ℝ))
          * (((X''.image f).card : ℝ)) ^ 2)
        ≤ (err215 (X''.image f) (X''.image f)).re :=
  km_level0_only279 hC hKM hk2 hbudget hprod

/-- **Absolute-conversion failure, formalized** (Sub370
`absBound_exceeds_allowance_exp279` restated): at produced tuples the
crude absolute bound `|S|^{r+3}/τ(r)` for `‖errSumPart‖` exceeds the
`SignedMainInput257` allowance `(1/4)ατ(r)#good_r` by a factor
`≥ 4·exp(kf^13/2048)` (using Sub227 `log|S| ≥ kf^13/2048`). So no
triangle/`2·midCount - |S|²`-type conversion from KM's midpoint count
can close `CoreS416`: the signed sum in `errSumPart215` is
`Σ_y |E_y|⁻¹ N² Σ_ψ Ŝ(2ψ)conj(Ê_y ψ)²` (Sub415 `fourier_pair413`
below), a signed Fourier sum over `M_{D219}∖{0}` at `1 ≤ r < kf`
weighted over `good_r` — not `Σ_z σ(z)r(z)` with `σ∈{±1}` at level 0.
The recentring must be signed cancellation inside `M_{D219}`, i.e.
exactly `CoreS416`. -/
theorem km_abs_conversion_fails416 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {r : ℕ} (hr : 1 ≤ r) (hrkf : r < kf) :
    (((1 / 4) * (((X''.image f).card : ℝ) / (N : ℝ))
        * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) r
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ))
      * (4 * Real.exp ((kf : ℝ) ^ 13 / 2048)))
    ≤ ((X''.image f).card : ℝ) ^ (r + 3)
      / Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) r :=
  absBound_exceeds_allowance_exp279 hprod hr hrkf

/-- Fourier pair identity (Sub415 `fourier_pair413` restated, = Sub215
`pairRel215_fourier`): `(pair_S(T):ℂ) = N²Σ_ψ Ŝ(ψ+ψ)conj(T̂(ψ))²`.
The signed main sum is this identity summed over `good_r` with
weights `|E_y|⁻¹` and restricted to `M_{D219}∖{0}` — a genuinely
signed (complex) sum, to which a real midpoint count `Σσ(z)r(z)`
conversion would have to supply cancellation inside `M_{D219}`,
not merely size at level 0. -/
theorem fourier_pair416 {N : ℕ} [NeZero N] (hNodd : Odd N) (S T : Finset (ZMod N)) :
    ((pairRel215 S T : ℕ) : ℂ)
      = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (ind215 S) (ψ + ψ)
            * ((starRingEnd ℂ) (fourierCoeff (ind215 T) ψ)) ^ 2 :=
  Erdos787Analytic.Sub415WeightedFourier.fourier_pair413 hNodd S T

end Erdos787Analytic.Sub417SignedMain

#print axioms Erdos787Analytic.Sub417SignedMain.signedMainInput257416_iff_257
#print axioms Erdos787Analytic.Sub417SignedMain.snoc_recursion416
#print axioms Erdos787Analytic.Sub417SignedMain.outside_gain416
#print axioms Erdos787Analytic.Sub417SignedMain.exists_D219_tail416
#print axioms Erdos787Analytic.Sub417SignedMain.signed_iff_tripleSum416
#print axioms Erdos787Analytic.Sub417SignedMain.signedMain257_discharge416
#print axioms Erdos787Analytic.Sub417SignedMain.weightedAt416_of_coreS416
#print axioms Erdos787Analytic.Sub417SignedMain.part_ge_threeQuarters_of_signedLevel416
#print axioms Erdos787Analytic.Sub417SignedMain.tripleLower_not_implies_signedLower_arith416
#print axioms Erdos787Analytic.Sub417SignedMain.weightedAt_of_tripleTau219_D219416
#print axioms Erdos787Analytic.Sub417SignedMain.exists_KMInput416
#print axioms Erdos787Analytic.Sub417SignedMain.km_level0_only416
#print axioms Erdos787Analytic.Sub417SignedMain.km_abs_conversion_fails416
