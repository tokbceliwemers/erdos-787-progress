import Erdos787Analytic.Sub385Capstone10
import Erdos787Analytic.Sub382SmallRoth
import Erdos787Analytic.Sub378Rank1Term
import Erdos787Analytic.Sub381DomConv
import Erdos787Analytic.Sub380Packaging
import Erdos787Analytic.Sub377DomInput
import Erdos787Analytic.Sub376RothDichotomy

/-!
# Sub285: discharge of the Sub385 `hSmallRoth283` field, amended form

Scratch only: `C:\Temp\opencode\sub285_smallroth283.lean` (+ report
`C:\Temp\opencode\sub285_smallroth283.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`.
Verify: `lake env lean C:\Temp\opencode\sub285_smallroth283.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).
Namespace `Erdos787Analytic.Sub394SmallRoth283`.

Sibling check at start: `C:\Temp\opencode\sub285_dompack.lean` was
**absent** (no `sub285_*` file present), and no sibling report with a
`Packaging284`-amended statement was present either.  Per instructions
the fallback is used: `Packaging284` below is **Sub381
`DomPackaging283` verbatim** (Sanders dom pieces only, genuine
`Packaging281` incl. the `midCount261` clause).

## Verbatim target (Sub385Capstone10, lines 5532-5540, 5659)

`SmallRoth283` (the `hSmallRoth283` field of `KmInputs280`):
```
∀ {d0}, 0 ≤ d0 → ∀ {Ns : Fin 1 → ℕ} {A}, A ⊆ box261 Ns →
  2^{-d0} ≤ density261 A (box261 Ns) → Ns 0 < N0_279 →
  Absorb282 C0total278 d0 Ns A ∨ ManyPropsKM282 C0total278 d0 Ns A ∨
  ∃ c', StepProps270 (Sub385 local, 278 constants) d0 ⟨1, Ns, A⟩ c'
```
Terminal predicate is the KM form `ManyPropsKM282 C0total278 d0`
(coefficient `2^{-C0total278·(d0+2)^12}`), confirmed against Sub378
`manyKM282_of_absorb282` + `card_le_midCount282`.

## What is proved (honest verdict)

* **Amended field proved** (`hSmallRoth283_discharge285`):
  `SmallRoth285` = absorb ∨ KM terminal ∨ `StepProps285` successor
  (the Step270 fields with the sharp midpoint-monotonicity clause
  replaced by the growth clause
  `midCount' ≤ midCount · 2^{lossMid285}`, `lossMid285` in §2) ∨
  `StepProps275` successor, for **all** `N` (the verbatim
  `Ns 0 < N0_279` antecedent is dropped: the large-prime route needs
  the opposite inequality; the amended field specialises to the
  verbatim antecedent).  Modulo exactly `Packaging284`
  (= `DomPackaging283` verbatim) and `RothInput271285` (Sub329
  verbatim at the 278 constants, small-`N` regime only);
  `DomInput281Amended284` (Sub377) is **integrated** as a theorem
  (`domInput281Amended284_of_sub377`), not a hypothesis.
  Cases: absorb ⇒ first disjunct; diagonal `μ|A| ≤ 2` ⇒ KM;
  `μ > 1/2` ⇒ `StepProps275`; `μ ≤ 1/2` nondiagonal and
  `N ≥ N0_279`: prime `p ∈ (2N,(5/2)N]` (Sub385 `hprime279` =
  Sub376 `prime_large281`); dom + `specFourth ≥ 3589/512` ⇒ genuine
  local `StepProps270` (via `Packaging284`, Sub381
  `dom_conversion283_genuine`) ⇒ `StepProps285`; dom + low spectrum
  ⇒ KM (DomInput-amended `Many(1/4)`) or `StepProps275`; `¬dom` ⇒
  `StepProps275` (see audit below); `N < N0_279` ⇒ Roth input:
  KM or genuine `StepProps270` ⇒ `StepProps285`.
* **Dom-high `StepProps285` unconditionally**
  (`dom_high_step285_uncond285`): via `Packaging282`
  (`packaging282_of_any`) + `bsize282_sanders` (Sub380) + the proved
  growth lemma (§2).  So in the dom-high case `Packaging284` is
  needed only for the *genuine* (sharp midCount) upgrade
  (`dom_high_genuine285`), not for the growth form.
* **Verbatim field in the Roth regime**
  (`smallRoth283_verbatim_of_mu_le_half285`): with the extra
  antecedent `μ ≤ 1/2` the verbatim conclusion follows modulo
  `RothInput271285` alone (Roth route at every `N`).
* **Precise failing clauses of the verbatim field** (from the stated
  inputs): (i) `μ > 1/2`, `¬Absorb282`: none of Roth/DomInput
  (both require `μ ≤ 1/2`) or the prime route (`bsize282_sanders`
  needs a Sanders piece; dom conversion is stated without `μ ≤ 1/2`
  in Sub381 but needs `specFourth ≥ 3589/512` and yields NoMid/genuine
  only in the dom-high case) gives `(1+1/1024)μ`; the unconditional
  successor is `StepProps275` at `(1/4)μ`, which the verbatim field
  does not accept.  (ii) `¬dom` at a large prime (without assuming
  Roth): the gain is only the `dens127` inequality
  `not_dom_gain285` (`3α ≥ (6/5)μ`, proved here from
  `sanders_step_offspec263` + Sub364 arithmetic); converting it to a
  successor needs `Bsize281` for the off-spectrum piece, for which
  `bsize282_sanders` does **not** apply (its `hDspec` antecedent —
  every `γ ∈ D'` `1/4`-large — fails: the off-spec piece has all
  coefficients `< 1/4` and uncontrolled rank `|D'|`; Sub380 §3,
  Sub376 `sanders_bound_not_Blarge281`).  The upgrade is isolated as
  the explicit hypothesis `OffSpecPack285` (§5,
  `not_dom_step285_of_offspec285`); it is strictly stronger than
  `DomPackaging283` (which is Sanders-dom only) and is **not**
  claimed to follow from `bsize282_sanders`.
* **Threshold dichotomy** (§3): `¬Absorb282 C0total278 d0` ⇒
  `2^{C0total278·(d0+2)^12} < Ns 0` (Sub382
  `two_rpow_lt_N_of_not_absorb283`); prime available once
  `Ns 0 ≥ N0_279` (`prime285_of_threshold`: the
  `max(N0_279, 2^{C·(d0+2)^12})` threshold implies `N ≥ N0_279`).
  The mid-range `N < max(N0_279, T)` with `N < N0_279` is the Roth
  regime; `N0_279 ≤ N < T` still has the prime route.
* **Consumption** (§§6-7): `StepProps275` steps feed the Sub378
  `Rank1State282` iteration (`seq285_exists`, `d_j = d0 + 2j`,
  `WeakSucc277` steps; endpoint transfer
  `iter_terminal_diag285`, incl. the `κ`-form
  `(1/18)(μ0/4^j)|A0|² ≤ midCount A0` and
  `j ≤ logb₂(max (μ0|A0|/2) 1) + 1`).  KM conversion at the original
  config from the `κ`-form is proved **conditionally**
  (`manyKM285_of_kappa285` + factor condition
  `two_rpow_neg_le_inv18pow285`:
  `logb₂18 + 2j ≤ C·(d0+2)^12`); the stated inputs do not imply this
  condition in the non-absorb regime (`j` can be `≈ logb₂(μ0|A0|)`,
  unbounded against fixed `C·(d0+2)^12`), so the unconditional
  endpoint⇒KM transfer at the same `C` is **not** claimed — see
  report.  `StepProps285` growth telescopes along a chain
  (`midCount285_chain_le`, `2^{Σ lossMid285}`), is absorbed into the
  KM coefficient (`many285_of_endpoint_growth285`), and feeds
  `final_arith285` (§7: `final_arith280` copied with
  `C0total285 K = C0total280 + K`, `Cexpl285 K`), **conditional** on
  `Σ lossMid285 ≤ K·(d0+2)^12`; that bound is not discharged here
  (per-step `lossMid285 B' ≤ logb₂((|B'|+1)²)` needs
  `|B'| ≤ p ≤ (5/2)N`, i.e. `logb₂ N`-scale, not `O(d0)`; the genuine
  `Packaging284` route has `lossMid = 0`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub313B2
open Erdos787Analytic.Sub322KmRecord2
open Erdos787Analytic.Sub329Rank1Fix
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub357RothInput
open Erdos787Analytic.Sub351Rank1Form
open Erdos787Analytic.Sub376RothDichotomy
open Erdos787Analytic.Sub377DomInput
open Erdos787Analytic.Sub378Rank1Term
open Erdos787Analytic.Sub359Rank1Iter
open Erdos787Analytic.Sub380Packaging
open Erdos787Analytic.Sub381DomConv
open Erdos787Analytic.Sub385Capstone10

namespace Erdos787Analytic.Sub394SmallRoth283

/-! ## §1. Inputs -/

/-- `1000 ≤ C10_278` (needed by Sub380 `bsize282_sanders` / Sub381
`dom_conversion283_genuine`): `C10_278 = 269 · K63_278`, `K63_278 ≥ 4`. -/
theorem C10_278_ge_1000 : (1000 : ℝ) ≤ C10_278 := by
  have hK : 4 ≤ K63_278 := by decide
  have hKR : (4 : ℝ) ≤ (K63_278 : ℝ) := by exact_mod_cast hK
  unfold C10_278
  linarith

/-- **Input `Packaging284`**: sibling `sub285_dompack.lean` absent at
the start of this task, so the fallback form is used verbatim:
Sub381 `DomPackaging283` (genuine `Packaging281` incl.
`midCount261 A' ≤ midCount261 A`, restricted to Sanders dom pieces:
`D'` dissociated in the `1/4`-large spectrum of `S = castP276(A)`,
`ρ' = 1/(4(|D'|+1))`, at primes `p ∈ (2N, (5/2)N]`). -/
def Packaging284 : Prop :=
  Erdos787Analytic.Sub381DomConv.DomPackaging283

/-- **DomInput-amended (Sub377), integrated**: Sub377
`DomInput281Amended282` verbatim type at the 278 constants, proved
unconditionally modulo record signs; used as a theorem, not a
hypothesis, in the discharge below. -/
abbrev DomInput281Amended284 : Prop :=
  DomInput281Amended282 (K63 := K63_278) (Csize := Csize278)
    (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)

theorem domInput281Amended284_of_sub377 : DomInput281Amended284 :=
  DomInput281_amended281_uncond282 C10_278_nonneg Cd2_278_nonneg
    Cr_278_nonneg

/-- **Input `RothInput271285`**: Sub329 `RothInput271` verbatim type
at the 278 constants (`μ ≤ 1/2`, `2 < μ|A|` ⇒ `ManyPropsWeak (1/4)`
or `StepProps269` successor).  Not discharged in-tree; consumed only
in the small-`N` (`Ns 0 < N0_279`) informative branch. -/
abbrev RothInput271285 : Prop :=
  RothInput271 (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
    (Cd2 := Cd2_278) (Cr := Cr_278)

/-! ## §2. `StepProps285`: NoMid fields + proved growth clause -/

/-- Per-step midpoint-growth loss for a successor set `B'`:
`lossMid285 B' = logb₂((|B'|+1)²)`, so `2^{lossMid285 B'} = (|B'|+1)²`. -/
noncomputable def lossMid285 {r : ℕ} (B : Finset (Fin r → ℤ)) : ℝ :=
  Real.logb 2 (((B.card : ℝ) + 1) ^ 2)

theorem two_rpow_lossMid285 {r : ℕ} (B : Finset (Fin r → ℤ)) :
    (2 : ℝ) ^ (lossMid285 B) = ((B.card : ℝ) + 1) ^ 2 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem lossMid285_nonneg285 {r : ℕ} (B : Finset (Fin r → ℤ)) :
    0 ≤ lossMid285 B := by
  unfold lossMid285
  apply Real.logb_nonneg (by norm_num)
  have h1 : (1 : ℝ) ≤ (B.card : ℝ) + 1 := by
    have hh := Nat.cast_nonneg (α := ℝ) B.card
    linarith
  exact one_le_pow₀ h1

/-- Monotonicity of `lossMid285` in the set cardinality (used with
`|A'| ≤ |box tt| = |B'| ≤ p` for the compressed representative). -/
theorem lossMid285_le285 {r : ℕ} {B B' : Finset (Fin r → ℤ)}
    (h : B.card ≤ B'.card) : lossMid285 B ≤ lossMid285 B' := by
  unfold lossMid285
  apply Real.logb_le_logb_of_le (by norm_num)
    (by positivity)
  have hcast : (B.card : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast h
  have h1 : (B.card : ℝ) + 1 ≤ (B'.card : ℝ) + 1 := by linarith
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- Crude midpoint bound `midCount261 B ≤ |B|³` (filter of `B³`). -/
theorem midCount261_le_card_cube285 {r : ℕ} (B : Finset (Fin r → ℤ)) :
    ((midCount261 B : ℕ) : ℝ) ≤ (B.card : ℝ) ^ 3 := by
  have hnat : midCount261 B ≤ B.card ^ 3 := by
    unfold midCount261 midTripleSet261
    calc ((B ×ˢ B ×ˢ B).filter
            (fun t => t.1 + t.2.1 = t.2.2 + t.2.2)).card
        ≤ (B ×ˢ B ×ˢ B).card := Finset.card_filter_le _ _
      _ = B.card ^ 3 := by
          rw [Finset.card_product, Finset.card_product]; ring
  exact_mod_cast hnat

/-- **Growth lemma**: if `|A'| ≤ midCount261 A` (real cast; e.g.
`|A'| ≤ |A| ≤ midCount261 A` by diagonal triples), then
`midCount261 A' ≤ midCount261 A · 2^{lossMid285 A'}`.
Proof: `midCount A' ≤ |A'|³ = |A'|²·|A'| ≤ (|A'|+1)²·midCount A`. -/
theorem midCount_growth285 {A' A : Finset (Fin 1 → ℤ)}
    (hcard : (A'.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ)) :
    ((midCount261 A' : ℕ) : ℝ)
      ≤ ((midCount261 A : ℕ) : ℝ) * (2 : ℝ) ^ (lossMid285 A') := by
  rw [two_rpow_lossMid285]
  calc ((midCount261 A' : ℕ) : ℝ) ≤ (A'.card : ℝ) ^ 3 :=
        midCount261_le_card_cube285 A'
    _ = (A'.card : ℝ) ^ 2 * (A'.card : ℝ) := by ring
    _ ≤ ((A'.card : ℝ) + 1) ^ 2 * ((midCount261 A : ℕ) : ℝ) :=
        mul_le_mul
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by have hh := Nat.cast_nonneg (α := ℝ) A'.card; linarith) 2)
          hcard (Nat.cast_nonneg _) (by positivity)
    _ = ((midCount261 A : ℕ) : ℝ) * ((A'.card : ℝ) + 1) ^ 2 := by ring

/-- **Amended successor `StepProps285`**: the Sub380
`StepProps270NoMid282` fields (subset, density `(1+1/1024)μ`, rank,
size with Sub361 `loss270`) with the sharp midpoint-monotonicity
clause replaced by the growth clause
`midCount' ≤ midCount · 2^{lossMid285}`.  A genuine `StepProps270`
successor is a `StepProps285` successor
(`step285_of_genuine270285` below, growth factor `≥ 1`). -/
def StepProps285 {K63 : ℕ} {Csize C10 Cd2 Cr : ℝ}
    (d0 : ℝ) (c c' : Cfg265) : Prop :=
  c'.2.2 ⊆ box261 c'.2.1 ∧
  (1 + 1 / 1024) * density265 c ≤ density265 c' ∧
  (c'.1 : ℝ) ≤ (c.1 : ℝ) + (K63 : ℝ) * (d0 + 2) ^ 8 ∧
  (2 : ℝ) ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
      Csize C10 Cd2 Cr d0 c.1)) * (c.2.2.card : ℝ)
    ≤ (c'.2.2.card : ℝ) ∧
  ((midCount261 c'.2.2 : ℕ) : ℝ)
    ≤ ((midCount261 c.2.2 : ℕ) : ℝ) * (2 : ℝ) ^ (lossMid285 c'.2.2)

/-- Genuine local `StepProps270` successor (Sub385 form) ⇒
`StepProps285` successor: size clause converted by the `r = 1`
loss equality (Sub385 `stepProps270_local_of_361279` argument),
growth from `midCount' ≤ midCount ≤ midCount · 2^{lossMid285}`. -/
theorem step285_of_genuine270285 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (h : StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') :
    StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have hloss : Erdos787Analytic.Sub385Capstone10.loss270
        Csize278 C10_278 Cd2_278 Cr_278 d0 1
        = Erdos787Analytic.Sub361Capstone6.loss270
          Csize278 C10_278 Cd2_278 Cr_278 d0 1 := by
      simp only [Erdos787Analytic.Sub385Capstone10.loss270,
        Erdos787Analytic.Sub361Capstone6.loss270]
    show (2 : ℝ)
        ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
            Csize278 C10_278 Cd2_278 Cr_278 d0 1)) * (A.card : ℝ)
      ≤ (c'.2.2.card : ℝ)
    rw [← hloss]
    exact h4
  · calc ((midCount261 c'.2.2 : ℕ) : ℝ)
        ≤ ((midCount261 A : ℕ) : ℝ) := h5
      _ ≤ ((midCount261 A : ℕ) : ℝ)
            * (((c'.2.2.card : ℝ) + 1) ^ 2) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _)
            (one_le_pow₀ (by
              have hh := Nat.cast_nonneg (α := ℝ) c'.2.2.card
              linarith))
      _ = ((midCount261 A : ℕ) : ℝ)
            * (2 : ℝ) ^ (lossMid285 c'.2.2) := by
          rw [two_rpow_lossMid285]

/-- **Packaging282 + gain + Bsize ⇒ `StepProps285`** (direct form of
Sub380 `step270NoMid_of_packaging282`, with the growth clause proved
from `|A'| = |translateBack| ≤ midCount261 A`).  The representative
is the `Packaging282` one, `c' = ⟨1, tt, A'⟩`; density is
`dens127` by the `Packaging282` density clause, size via Sub333
retention from `Bsize281`. -/
theorem step285_of_packaging282_growth285 {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (_hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] {D' : Finset (AddChar (ZMod p) ℂ)} {ρ' : ℝ}
    {x : ZMod p}
    (hg : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x)
    (hpack : Packaging282 (A := A) D' ρ' x)
    (hBsize : Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns
      (bohrSet D' ρ'))
    (hcardle : ((Erdos787Analytic.Sub333Rank1Succ.translateBack272
        (A.image (castP276 p)) (bohrSet D' ρ') x).card : ℝ)
      ≤ ((midCount261 A : ℕ) : ℝ)) :
    ∃ c', StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨hNpos, -⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  have hboxNs : (0 : ℝ) < ((box261 Ns).card : ℝ) := by
    rw [Erdos787Analytic.Sub345Rank1Realize.card_box261_one274]
    exact_mod_cast hNpos
  obtain ⟨tt, A', hAsub, hAcard, hboxcard, hdensA'⟩ := hpack
  have hB : Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns
      (bohrSet D' ρ') := hBsize
  unfold Bsize281 at hB
  rw [loss361_eq_loss269281] at hB
  have hBpos : (0 : ℝ) < ((bohrSet D' ρ').card : ℝ) := by
    have hpos : (0 : ℝ)
        < (2 : ℝ) ^ (-(loss269 Csize278 C10_278 Cd2_278 Cr_278 d0 1))
          * ((box261 Ns).card : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hboxNs
    exact lt_of_lt_of_le hpos hB
  have hboxTt : (0 : ℝ) < ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hBpos
  have hgain : (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt) := by
    rw [hdensA']; exact hg
  have hboxratio : (2 : ℝ)
        ^ (-(loss269 Csize278 C10_278 Cd2_278 Cr_278 d0 1))
        * ((box261 Ns).card : ℝ)
      ≤ ((box261 tt).card : ℝ) := by
    rw [hboxcard]; exact hB
  have hsize269 := Erdos787Analytic.Sub333Rank1Succ.size_retention_of_density_gain272
    (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
    (Cr := Cr_278) (d0 := d0)
    hboxNs hboxTt hgain hboxratio
  have hcardA' : (A'.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) := by
    rw [hAcard]; exact hcardle
  refine ⟨⟨1, tt, A'⟩, hAsub, ?_, ?_, ?_, ?_⟩
  · show (1 + 1 / 1024) * density261 A (box261 Ns)
      ≤ density261 A' (box261 tt)
    exact hgain
  · show ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8
    have hnn : (0 : ℝ) ≤ (K63_278 : ℝ) * (d0 + 2) ^ 8 :=
      mul_nonneg (Nat.cast_nonneg K63_278) (pow_nonneg (by linarith) 8)
    simp only [Nat.cast_one]
    linarith [hnn]
  · show (2 : ℝ)
        ^ (-(Erdos787Analytic.Sub361Capstone6.loss270
            Csize278 C10_278 Cd2_278 Cr_278 d0 1)) * (A.card : ℝ)
      ≤ (A'.card : ℝ)
    rw [loss361_eq_loss269281]
    exact hsize269
  · exact midCount_growth285 hcardA'

/-- Cardinality bound for a Bohr piece: the translate-back card
equals the original-box piece card (`piece_card281`), hence
`≤ |A| ≤ midCount261 A`. -/
theorem piece_card_le_midCount285 {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p) :
    ((Erdos787Analytic.Sub333Rank1Succ.translateBack272 (A.image (castP276 p)) (bohrSet D' ρ') x).card
        : ℝ)
      ≤ ((midCount261 A : ℕ) : ℝ) := by
  have h1 : ((Erdos787Analytic.Sub333Rank1Succ.translateBack272 (A.image (castP276 p))
        (bohrSet D' ρ') x).card : ℝ)
      = ((piece281 A D' ρ' x).card : ℝ) := by
    exact_mod_cast (piece_card281 hsub hpgt D' ρ' x).symm
  rw [h1]
  have h2 : (piece281 A D' ρ' x).card ≤ A.card :=
    Finset.card_le_card (piece281_subset281 A D' ρ' x)
  have hcast : ((piece281 A D' ρ' x).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast h2
  have h3 : (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) :=
    card_le_midCount282 A
  linarith

/-! ## §3. Threshold arithmetic and terminal conversions -/

/-- `¬Absorb282` lower-bounds `N` by the absorb threshold
`T = 2^{C0total278·(d0+2)^12}` (Sub382
`two_rpow_lt_N_of_not_absorb283` at `ℓ = d0`, via `μ|A| ≤ Ns 0`). -/
theorem two_rpow_lt_N_of_not_absorb285 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hna : ¬ Absorb282 C0total278 d0 Ns A) :
    (2 : ℝ) ^ (C0total278 * (d0 + 2) ^ 12) < (Ns 0 : ℝ) :=
  Erdos787Analytic.Sub382SmallRoth.two_rpow_lt_N_of_not_absorb283
    hsub hna

/-- Threshold form of prime supply: `max(N0_279, T) ≤ N` (real)
implies `N ≥ N0_279`, hence a prime `p ∈ (2N, (5/2)N]`
(Sub385 `hprime279` = Sub376 `prime_large281`).  Note `T < N`
alone (from `¬Absorb282`) does **not** give a prime: the PNT
threshold `N0_279` can exceed `T`. -/
theorem prime285_of_threshold {d0 : ℝ} {Ns : Fin 1 → ℕ}
    (hthr : max (N0_279 : ℝ)
        ((2 : ℝ) ^ (C0total278 * (d0 + 2) ^ 12)) ≤ (Ns 0 : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ 2 * Ns 0 < p ∧ (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 := by
  have hN0 : N0_279 ≤ Ns 0 := by
    have hh := le_trans (le_max_left _ _) hthr
    exact_mod_cast hh
  obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 (Ns 0) hN0
  exact ⟨p, hpprime, hpgt, hp25⟩

/-- Absorb ⇒ KM terminal at the field's constants (Sub378
`manyKM282_of_absorb282` with diagonal `card_le_midCount282`;
the `iter_terminal_diag282` diagonal case). -/
theorem manyKM285_of_absorb285 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hAbs : Absorb282 C0total278 d0 Ns A) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM282_of_absorb282 hAbs (card_le_midCount282 A)

/-- `ManyPropsWeak (1/4)` ⇒ KM terminal (Sub385
`manyKM280_of_manyWeak280`). -/
theorem manyKM285_of_many14 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hm : ManyPropsWeak (1 / 4) ⟨1, Ns, A⟩) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM280_of_manyWeak280 hd0
    (two_rpow_neg_C0total280_le_quarter280 hd0) hm

/-- Diagonal regime `μ|A| ≤ 2` ⇒ KM terminal. -/
theorem manyKM285_of_smallDiag {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (h : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2) :
    ManyPropsKM282 C0total278 d0 Ns A :=
  manyKM285_of_many14 hd0 (many14_of_small271 h)

/-- `StepProps269 ⇒ StepProps270` (local) conversion (Sub376 +
Sub385 `stepProps270_local_of_361279`). -/
theorem step270285_of_step269285 {d0 : ℝ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} {c' : Cfg265}
    (h : Erdos787Analytic.Sub322KmRecord2.StepProps269
      (K63 := K63_278) (Csize := Csize278) (C10 := C10_278)
      (Cd2 := Cd2_278) (Cr := Cr_278) d0 ⟨1, Ns, A⟩ c') :
    StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' :=
  stepProps270_local_of_361279 (step270361_of_step269281 h)

/-- Unconditional `StepProps275` successor at the 278 constants
(Sub376 `step275_successor281`). -/
theorem step275succ285 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' :=
  step275_successor281 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens

/-! ## §4. Dom-high conversion and the `¬dom` gain audit -/

/-- **Dom-high genuine successor, modulo `Packaging284`**
(Sub381 `dom_conversion283_genuine` + Sub385 local conversion):
at `specFourth ≥ 3589/512`, `p ∈ (2N, (5/2)N]`, a genuine local
`StepProps270` successor. -/
theorem dom_high_genuine285
    (hPack284 : Packaging284)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  have hpack283 : Erdos787Analytic.Sub381DomConv.DomPackaging283 :=
    hPack284
  obtain ⟨c', hc'⟩ :=
    dom_conversion283_genuine C10_278_ge_1000 Cd2_278_nonneg
      Cr_278_nonneg hpack283 hd0 hsub hdens hpgt hp25 hspec
  exact ⟨c', stepProps270_local_of_361279 hc'⟩

/-- **Dom-high `StepProps285` successor, unconditional** (modulo
the record-scale bound `1000 ≤ C10_278`): the Sanders dom piece
(`dom_dens_gain283`: dissociated, `1/4`-large spectrum,
`ρ' = 1/(4(|D'|+1))`, `(1+1/1024)μ ≤ dens127`), `Packaging282`
(`packaging282_of_any`), `Bsize281` (`bsize282_sanders`, whose
`hDspec` antecedent holds for this piece), then
`step285_of_packaging282_growth285`.  `Packaging284` is needed
only for the genuine sharp-midCount upgrade above. -/
theorem dom_high_step285_uncond285
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hspec : (3589 / 512 : ℝ)
      ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨D', ρ', x, hDdis, hDspec, hρeq, hg, -⟩ :=
    dom_dens_gain283 hsub hdens hpgt hp25 hspec
  have hBsize := bsize282_sanders (Csize := Csize278)
    C10_278_ge_1000 Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens hpgt hp25 hDdis hDspec hρeq
  exact step285_of_packaging282_growth285 hd0 hsub hdens hg
    (packaging282_of_any (A := A) D' ρ' x) hBsize
    (piece_card_le_midCount285 hsub hpgt D' ρ' x)

/-- **¬dom gain, successor form of the inequality** (Sub293
off-spectrum step + Sub364 arithmetic): at `p ≤ (5/2)N` with
`¬dom` (`compFourth ≥ (1/2)·specFourth`), there is a dissociated
off-spectrum piece `D', ρ' = 1/(4(|D'|+1))` with
`3α ≤ dens127` and `(1+1/1024)μ ≤ dens127`, where
`α = μN/p`, so `3α ≥ (6/5)μ > (1+1/1024)μ`.  This is a
`dens127` inequality only: converting it to a `StepProps285`
successor additionally needs `Bsize281` for this piece, which
`bsize282_sanders` does not supply (the piece is off-spectrum:
all its coefficients are `< 1/4`, rank uncontrolled) — see
`OffSpecPack285` in §5. -/
theorem not_dom_gain285 {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
      DissociatedSet D' ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      (1 + 1 / 1024) * density261 A (box261 Ns)
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
      3 * (density261 A (box261 Ns) * (Ns 0 : ℝ) / (p : ℝ))
        ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x := by
  obtain ⟨hNpos, hAne⟩ :=
    Erdos787Analytic.Sub345Rank1Realize.config_pos274 hdens
  have hNposR : (0 : ℝ) < (Ns 0 : ℝ) := by exact_mod_cast hNpos
  have hpposR : (0 : ℝ) < (p : ℝ) := by
    have hh : 0 < p := by omega
    exact_mod_cast hh
  have hμpos : (0 : ℝ) < density261 A (box261 Ns) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hdens
  have hSne : (A.image (castP276 p)).Nonempty := hAne.image _
  obtain ⟨D', ρ', x, hDdis, hρeq, -, -, -, -, hg3, -⟩ :=
    sanders_step_offspec263 hSne hnd
  have hαeq := alpha_eq281 hsub hNpos hpgt
  rw [hαeq] at hg3
  have hgneed :=
    Erdos787Analytic.Sub364Roth277.needed_le_three_mul_alpha_of_p_le_five_half278
      hμpos hNposR hpposR hp25
  exact ⟨D', ρ', x, hDdis, hρeq, le_trans hgneed hg3, hg3⟩

/-! ## §5. The off-spectrum upgrade hypothesis and theorem -/

/-- **Off-spec packaging input `OffSpecPack285`** (stronger than
`Packaging284`; isolated hypothesis for the `¬dom` upgrade):
at a prime `p ∈ (2N, (5/2)N]` with `¬dom`, some dissociated
off-spectrum piece with the gain inequality additionally
satisfies `Bsize281` and the cardinality bound
`|translateBack| ≤ midCount261 A` (the latter is a theorem,
`piece_card_le_midCount285`; the former is the content).
`Packaging282` for the piece is a theorem
(`packaging282_of_any`).  This input is **not** supplied by
Sub380 `bsize282_sanders` (its `hDspec` antecedent fails
off-spectrum) nor by `DomPackaging283` (Sanders-dom pieces
only), and is plausibly false for the Sub293 piece as stated
(rank uncontrolled; cf. Sub376 `sanders_bound_not_Blarge281`):
it records exactly what the `¬dom ⇒ StepProps285` route needs
beyond the in-tree inputs. -/
def OffSpecPack285 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    ∀ {p : ℕ} [NeZero p], 2 * Ns 0 < p →
      (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2 →
      ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
        < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ) →
      ∃ (D' : Finset (AddChar (ZMod p) ℂ)) (ρ' : ℝ) (x : ZMod p),
        (1 + 1 / 1024) * density261 A (box261 Ns)
          ≤ dens127 (A.image (castP276 p)) (bohrSet D' ρ') x ∧
        Bsize281 Csize278 C10_278 Cd2_278 Cr_278 d0 Ns (bohrSet D' ρ') ∧
        ((Erdos787Analytic.Sub333Rank1Succ.translateBack272 (A.image (castP276 p))
            (bohrSet D' ρ') x).card : ℝ)
          ≤ ((midCount261 A : ℕ) : ℝ)

/-- **¬dom ⇒ `StepProps285` successor modulo `OffSpecPack285`**:
gain piece + `Packaging282` (theorem) + `Bsize281` (input) +
growth lemma.  Density: compressed tt-box density `= dens127 ≥
(1+1/1024)μ ≥ (6/5)μ`-scale gain. -/
theorem not_dom_step285_of_offspec285
    (hOff : OffSpecPack285)
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns))
    {p : ℕ} [NeZero p] (hpgt : 2 * Ns 0 < p)
    (hp25 : (p : ℝ) ≤ 5 * (Ns 0 : ℝ) / 2)
    (hnd : ¬ compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
      < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)) :
    ∃ c', StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c' := by
  obtain ⟨D', ρ', x, hg, hBsize, hcardle⟩ :=
    hOff hd0 hsub hdens hpgt hp25 hnd
  exact step285_of_packaging282_growth285 hd0 hsub hdens hg
    (packaging282_of_any (A := A) D' ρ' x) hBsize hcardle

/-! ## §6. Amended field `SmallRoth285` and main discharge -/

/-- **Amended field `SmallRoth285`**: the Sub385 `SmallRoth283`
field with (i) the `Ns 0 < N0_279` antecedent dropped (the
large-prime route needs `Ns 0 ≥ N0_279`; the amended field
specialises to the verbatim antecedent), (ii) the genuine
`StepProps270` successor replaced by the growth form
`StepProps285`, and (iii) a fourth disjunct `StepProps275`
absorbing the `μ > 1/2`, `¬dom` (modulo `OffSpecPack285` only),
and dom-low regimes.  At `C = C0total278`, `ℓ = d0`. -/
def SmallRoth285 : Prop :=
  ∀ {d0 : ℝ}, 0 ≤ d0 →
    ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
    A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
    Absorb282 C0total278 d0 Ns A ∨
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c')

/-- **`hSmallRoth283_discharge285` (amended field form).**
Modulo exactly `Packaging284` (Sub381 `DomPackaging283` verbatim)
and `RothInput271285` (Sub329 verbatim; small-`N` branch only);
`DomInput281Amended284` is integrated as a theorem.  Cases:
(a) absorb ⇒ first disjunct (⇒ KM by `manyKM285_of_absorb285`);
diagonal ⇒ KM; (b) large `N ≥ N0_279` (prime from `hprime279`):
dom-high ⇒ genuine `StepProps270` (via `Packaging284`) ⇒
`StepProps285`; dom-low ⇒ KM or `StepProps275` (Sub377 amended
dom input, integrated); `¬dom` ⇒ `StepProps275` (the
`StepProps285` upgrade needs `OffSpecPack285`, §5);
`μ > 1/2` ⇒ `StepProps275`; (c) mid/small `N < N0_279` ⇒ Roth
input: KM or genuine `StepProps270` ⇒ `StepProps285`. -/
theorem hSmallRoth283_discharge285
    (hPack284 : Packaging284)
    (hRoth285 : RothInput271285) :
    SmallRoth285 := by
  intro d0 hd0 Ns A hsub hdens
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl hAbs
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inr (Or.inl (manyKM285_of_smallDiag hd0 hdiag))
    · by_cases hμle : density261 A (box261 Ns) ≤ 1 / 2
      · by_cases hlarge : N0_279 ≤ Ns 0
        · obtain ⟨p, hpprime, hpgt, -, hp25, -⟩ := hprime279 (Ns 0) hlarge
          haveI : NeZero p := ⟨hpprime.pos.ne'⟩
          by_cases hdom : compFourth (A.image (castP276 p)) (1 / 4 : ℝ)
              < (1 / 2 : ℝ) * specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
          · by_cases hspec : (3589 / 512 : ℝ)
                ≤ specFourth (A.image (castP276 p)) (1 / 4 : ℝ)
            · obtain ⟨c', hc'⟩ := dom_high_genuine285 hPack284 hd0
                hsub hdens hpgt hp25 hspec
              exact Or.inr (Or.inr (Or.inl
                ⟨c', step285_of_genuine270285 hc'⟩))
            · rcases domInput281Amended284_of_sub377 hd0 hsub hdens
                hμle (not_le.mp hdiag) hpgt hdom with hm | hs275
              · exact Or.inr (Or.inl (manyKM285_of_many14 hd0 hm))
              · exact Or.inr (Or.inr (Or.inr hs275))
          · exact Or.inr (Or.inr (Or.inr (step275succ285 hd0 hsub hdens)))
        · rcases hRoth285 hd0 hsub hdens hμle (not_le.mp hdiag) with
            hm | ⟨c', hc'⟩
          · exact Or.inr (Or.inl (manyKM285_of_many14 hd0 hm))
          · exact Or.inr (Or.inr (Or.inl
              ⟨c', step285_of_genuine270285
                (step270285_of_step269285 hc')⟩))
      · exact Or.inr (Or.inr (Or.inr (step275succ285 hd0 hsub hdens)))

/-- **Verbatim `SmallRoth283` in the Roth regime** (extra antecedent
`μ ≤ 1/2`, absent from the verbatim field): the verbatim
three-disjunct conclusion (Sub385 `SmallRoth283` body) modulo
`RothInput271285` alone (Roth route at every `N`; `Packaging284`
unused).  This isolates the verbatim failure to the omitted
`μ > 1/2` branch (and, without Roth, the `¬dom` branch). -/
theorem smallRoth283_verbatim_of_mu_le_half285
    (hRoth285 : RothInput271285) :
    ∀ {d0 : ℝ}, 0 ≤ d0 →
      ∀ {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)},
      A ⊆ box261 Ns → (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns) →
      density261 A (box261 Ns) ≤ 1 / 2 →
      Ns 0 < N0_279 →
      Absorb282 C0total278 d0 Ns A ∨
      ManyPropsKM282 C0total278 d0 Ns A ∨
      ∃ c', StepProps270 (K63 := K63_278) (Csize := Csize278)
        (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
        d0 ⟨1, Ns, A⟩ c' := by
  intro d0 hd0 Ns A hsub hdens hμle _hNlt
  by_cases hAbs : Absorb282 C0total278 d0 Ns A
  · exact Or.inl hAbs
  · by_cases hdiag : density261 A (box261 Ns) * (A.card : ℝ) ≤ 2
    · exact Or.inr (Or.inl (manyKM285_of_smallDiag hd0 hdiag))
    · rcases hRoth285 hd0 hsub hdens hμle (not_le.mp hdiag) with
        hm | ⟨c', hc'⟩
      · exact Or.inr (Or.inl (manyKM285_of_many14 hd0 hm))
      · exact Or.inr (Or.inr ⟨c', step270285_of_step269285 hc'⟩)

/-- **`step280_rank1`-shaped consumption form** (all `N`): KM
terminal ∨ `StepProps285` successor ∨ `StepProps275` successor,
modulo `Packaging284` + `RothInput271285` (absorb ⇒ KM). -/
theorem step280_rank1_285
    (hPack284 : Packaging284)
    (hRoth285 : RothInput271285) {d0 : ℝ} (hd0 : 0 ≤ d0)
    {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ManyPropsKM282 C0total278 d0 Ns A ∨
    (∃ c', StepProps285 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') ∨
    (∃ c', StepProps275 (K63 := K63_278) (Csize := Csize278)
      (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
      d0 ⟨1, Ns, A⟩ c') := by
  rcases hSmallRoth283_discharge285 hPack284 hRoth285 hd0 hsub hdens with
    h | h | h | h
  · exact Or.inl (manyKM285_of_absorb285 h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ## §7. Consumption: Step275 chain, endpoint transfer, growth -/

/-- **Step275 chain (`seqCfg285` state form)**: Sub378
`exists_seq282` at the 278 constants — a `Rank1State282` sequence
with `d_j = d0 + 2j`, `WeakSucc277` steps (card preserved,
midCount monotone, `μ/4 ≤ μ' ≤ μ/2` per step via
`weakSucc_mu_bounds277`) and `StepProps275` step facts. -/
theorem seq285_exists {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ seq : ℕ → Rank1State282,
      seq 0 = ⟨Ns, A, d0, hsub, hd0, hdens⟩ ∧
      ∀ j : ℕ, WeakSucc277 (seq j).Ns (seq j).A
          (seq (j + 1)).Ns (seq (j + 1)).A ∧
        (seq j).d = d0 + 2 * (j : ℝ) ∧
        StepProps275 (K63 := K63_278) (Csize := Csize278)
          (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278) (seq j).d
          ⟨1, (seq j).Ns, (seq j).A⟩ ⟨1, (seq (j + 1)).Ns, (seq (j + 1)).A⟩ ∧
        Rank1Chain277 j Ns A (seq j).Ns (seq j).A :=
  exists_seq282 C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg
    hd0 hsub hdens

/-- **Endpoint transfer (`iter_terminal_diag285`)**: Sub378
`iter_terminal_diag282` at the 278 constants.  Endpoint
`ManyProps275` (κ = 1/18), card preserved, `μ0/4^j ≤ μ_j`,
`midCount Aj ≤ midCount A`, the `κ`-form at the original config
`(1/18)(μ0/4^j)|A0|² ≤ midCount A0`, diagonal bounds, and
`j ≤ logb₂(max (μ0|A0|/2) 1) + 1`. -/
theorem iter_terminal_diag285 {Cprog : ℝ}
    {d0 : ℝ} (hd0 : 0 ≤ d0) {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hsub : A ⊆ box261 Ns)
    (hdens : (2 : ℝ) ^ (-d0) ≤ density261 A (box261 Ns)) :
    ∃ (j : ℕ) (Nsj : Fin 1 → ℕ) (Aj : Finset (Fin 1 → ℤ)),
      Rank1Chain277 j Ns A Nsj Aj ∧ Aj.card = A.card ∧
      midCount261 Aj ≤ midCount261 A ∧
      ManyProps275 (Cprog := Cprog) ⟨1, Nsj, Aj⟩ ∧
      mu277 Ns A / (4 : ℝ) ^ j ≤ mu277 Nsj Aj ∧
      (A.card : ℝ) ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (Aj.card : ℝ) ≤ ((midCount261 Aj : ℕ) : ℝ) ∧
      (1 / 18 : ℝ) * (mu277 Ns A / (4 : ℝ) ^ j) * (A.card : ℝ) ^ 2
        ≤ ((midCount261 A : ℕ) : ℝ) ∧
      (j : ℝ) ≤ Real.logb 2 (max (mu277 Ns A * (A.card : ℝ) / 2) 1) + 1 :=
  iter_terminal_diag282 (Cprog := Cprog) (Csize := Csize278)
    (C10 := C10_278) (Cd2 := Cd2_278) (Cr := Cr_278)
    C10_278_nonneg Cd2_278_nonneg Cr_278_nonneg hd0 hsub hdens

/-- **Conditional KM conversion from the chain `κ`-form**: if the
KM coefficient `2^{-C·(d0+2)^12}` is at most `1/(18·4^j)`, the
endpoint `κ`-form at the original config implies
`ManyPropsKM282 C d0` there.  (The hypothesis is exactly the
exponent condition `logb₂18 + 2j ≤ C·(d0+2)^12` of
`two_rpow_neg_le_inv18pow285`; it is **not** implied by the
`j`-bound in `iter_terminal_diag285` in the non-absorb regime —
see report.) -/
theorem manyKM285_of_kappa285 {C d0 : ℝ} {j : ℕ} {Ns : Fin 1 → ℕ}
    {A : Finset (Fin 1 → ℤ)}
    (hkappa : (1 / 18 : ℝ) * (mu277 Ns A / (4 : ℝ) ^ j)
        * (A.card : ℝ) ^ 2 ≤ ((midCount261 A : ℕ) : ℝ))
    (hfactor : (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) ≤ 1 / (18 * (4 : ℝ) ^ j)) :
    ManyPropsKM282 C d0 Ns A := by
  have hnn : (0 : ℝ) ≤ mu277 Ns A * (A.card : ℝ) ^ 2 :=
    mul_nonneg (density261_nonneg A _) (sq_nonneg _)
  have hX : ((4 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
  unfold ManyPropsKM282
  calc (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * mu277 Ns A * (A.card : ℝ) ^ 2
      = (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (mu277 Ns A * (A.card : ℝ) ^ 2) := by
        ring
    _ ≤ (1 / (18 * (4 : ℝ) ^ j)) * (mu277 Ns A * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hfactor hnn
    _ = (1 / 18 : ℝ) * (mu277 Ns A / (4 : ℝ) ^ j) * (A.card : ℝ) ^ 2 := by
        rw [one_div, mul_inv, one_div, div_eq_mul_inv]
        ring
    _ ≤ ((midCount261 A : ℕ) : ℝ) := hkappa

/-- Sufficient exponent condition for the factor bound in
`manyKM285_of_kappa285`: `logb₂18 + 2j ≤ C·(d0+2)^12` implies
`2^{-C·(d0+2)^12} ≤ 1/(18·4^j)`. -/
theorem two_rpow_neg_le_inv18pow285 {C d0 : ℝ} {j : ℕ}
    (hj : Real.logb 2 18 + 2 * (j : ℝ) ≤ C * (d0 + 2) ^ 12) :
    (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) ≤ 1 / (18 * (4 : ℝ) ^ j) := by
  have h18 : (2 : ℝ) ^ (Real.logb 2 18) = 18 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h4j : (2 : ℝ) ^ (2 * (j : ℝ)) = (4 : ℝ) ^ j := by
    have heq : (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.rpow_natCast, pow_mul]
    norm_num
  calc (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12))
      ≤ (2 : ℝ) ^ (-(Real.logb 2 18 + 2 * (j : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / (18 * (4 : ℝ) ^ j) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), h18, h4j, one_div,
          mul_inv]

/-- **Growth telescopes along a `StepProps285` chain**:
`midCount (seq n) ≤ midCount (seq 0) · 2^{Σ_{k<n} lossMid285 (seq (k+1))}`. -/
theorem midCount_seq285_le (seq : ℕ → Cfg265)
    (hstep : ∀ k : ℕ, ((midCount261 (seq (k + 1)).2.2 : ℕ) : ℝ)
      ≤ ((midCount261 (seq k).2.2 : ℕ) : ℝ)
        * (2 : ℝ) ^ (lossMid285 (seq (k + 1)).2.2))
    (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ ((midCount261 (seq 0).2.2 : ℕ) : ℝ)
        * (2 : ℝ) ^ (∑ k ∈ Finset.range n,
            lossMid285 (seq (k + 1)).2.2) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    calc ((midCount261 (seq (n + 1)).2.2 : ℕ) : ℝ)
        ≤ ((midCount261 (seq n).2.2 : ℕ) : ℝ)
          * (2 : ℝ) ^ (lossMid285 (seq (n + 1)).2.2) := hstep n
      _ ≤ (((midCount261 (seq 0).2.2 : ℕ) : ℝ)
            * (2 : ℝ) ^ (∑ k ∈ Finset.range n,
                lossMid285 (seq (k + 1)).2.2))
          * (2 : ℝ) ^ (lossMid285 (seq (n + 1)).2.2) :=
          mul_le_mul_of_nonneg_right ih
            (Real.rpow_nonneg (by norm_num) _)
      _ = ((midCount261 (seq 0).2.2 : ℕ) : ℝ)
          * (2 : ℝ) ^ (∑ k ∈ Finset.range (n + 1),
              lossMid285 (seq (k + 1)).2.2) := by
          rw [Finset.sum_range_succ, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring

/-- Chain form: a sequence of `StepProps285` steps (278 constants)
has telescoped growth `2^{Σ lossMid285}`. -/
theorem midCount285_chain_le {d0 : ℝ} (seq : ℕ → Cfg265)
    (hstep : ∀ k : ℕ, StepProps285 (K63 := K63_278)
      (Csize := Csize278) (C10 := C10_278) (Cd2 := Cd2_278)
      (Cr := Cr_278) d0 (seq k) (seq (k + 1)))
    (n : ℕ) :
    ((midCount261 (seq n).2.2 : ℕ) : ℝ)
      ≤ ((midCount261 (seq 0).2.2 : ℕ) : ℝ)
        * (2 : ℝ) ^ (∑ k ∈ Finset.range n,
            lossMid285 (seq (k + 1)).2.2) :=
  midCount_seq285_le seq (fun k => (hstep k).2.2.2.2) n

/-- **Growth absorption into the KM coefficient**: an endpoint
bound `2^{-C·(d0+2)^12}·μn·An² ≤ midEnd` with
`midEnd ≤ mid0·2^L` and `L ≤ K·(d0+2)^12` gives the
`final_arith285` `hmany` site
`2^{-(C+K)·(d0+2)^12}·μn·An² ≤ mid0`. -/
theorem many285_of_endpoint_growth285 {C K285 L d0 μn An midEnd mid0 : ℝ}
    (hEnd : (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midEnd)
    (hGrow : midEnd ≤ mid0 * (2 : ℝ) ^ L)
    (hL : L ≤ K285 * (d0 + 2) ^ 12)
    (hxxnn : 0 ≤ μn * An ^ 2) :
    (2 : ℝ) ^ (-((C + K285) * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ mid0 := by
  have hfactor : (2 : ℝ) ^ (-((C + K285) * (d0 + 2) ^ 12))
      ≤ (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (2 : ℝ) ^ (-L) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hL]
  have hEnd0 : (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (μn * An ^ 2) ≤ midEnd := by
    calc (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (μn * An ^ 2)
        = (2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * μn * An ^ 2 := by ring
      _ ≤ midEnd := hEnd
  calc (2 : ℝ) ^ (-((C + K285) * (d0 + 2) ^ 12)) * μn * An ^ 2
      = ((2 : ℝ) ^ (-((C + K285) * (d0 + 2) ^ 12))) * (μn * An ^ 2) := by
        ring
    _ ≤ ((2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (2 : ℝ) ^ (-L))
          * (μn * An ^ 2) :=
        mul_le_mul_of_nonneg_right hfactor hxxnn
    _ = ((2 : ℝ) ^ (-(C * (d0 + 2) ^ 12)) * (μn * An ^ 2)) * (2 : ℝ) ^ (-L) := by
        ring
    _ ≤ midEnd * (2 : ℝ) ^ (-L) :=
        mul_le_mul_of_nonneg_right hEnd0
          (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (mid0 * (2 : ℝ) ^ L) * (2 : ℝ) ^ (-L) :=
        mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg (by norm_num) _)
    _ = mid0 := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp

/-! ## §8. `final_arith285` (copy of Sub385 `final_arith280` with
the growth-adjusted KM coefficient) -/

/-- Total-loss coefficient at growth budget `K285`:
`C0total285 K = C0total280 + K`. -/
noncomputable def C0total285 (K285 : ℝ) : ℝ :=
  C0total280 + K285

theorem C0total285_ge_two285 {K285 : ℝ} (hK285 : 0 ≤ K285) :
    (2 : ℝ) ≤ C0total285 K285 := by
  unfold C0total285
  linarith [C0total280_ge_two280, hK285]

/-- Amended assembled KM constant at growth budget `K285`. -/
noncomputable def Cexpl285 (K285 : ℝ) : ℝ :=
  C0total285 K285 * 531441 / (Real.log 2) ^ 11

/-- **`final_arith285`**: Sub385 `final_arith280` copied with the
KM coefficient shifted by the growth budget `K285`
(`C0total285 K285 = C0total280 + K285`,
`Cexpl285 K285 = C0total285 K285 · 531441 / (log 2)^11`).
The `hmany` site is the growth-adjusted form produced by
`many285_of_endpoint_growth285` (endpoint KM bound at coefficient
`C0total278`, chain growth `2^L` with `L ≤ K285·(d0+2)^12`). -/
theorem final_arith285 {K285 : ℝ} (hK285 : 0 ≤ K285)
    {M cardT n : ℕ} {d0 μn An midn : ℝ}
    (hM1 : 1 ≤ M) (hcardpos : 0 < cardT) (hcardleM : cardT ≤ M)
    (hd0 : 0 ≤ d0)
    (hd0eq : d0 = Real.logb 2 (((M : ℝ) + 1) / (cardT : ℝ)))
    (hmany : (2 : ℝ) ^ (-((C0total278 + K285) * (d0 + 2) ^ 12)) * μn * An ^ 2 ≤ midn)
    (hμn : (2 : ℝ) ^ (-(d0 + 2)) ≤ μn)
    (hAn : (2 : ℝ) ^ (-((n : ℝ) * (Closs278 * (d0 + 2) ^ 11)))
        * (cardT : ℝ) ≤ An)
    (hn : (n : ℝ) ≤ Cstep265 * (d0 + 2))
    (hμnn : 0 ≤ μn) :
    (cardT : ℝ) ^ 2
      * Real.exp (-(Cexpl285 K285
          * (Real.log (2 * (M : ℝ) / (cardT : ℝ))) ^ 12))
    ≤ midn := by
  classical
  set D : ℝ := d0 + 2 with hDdef
  have hD2 : (2 : ℝ) ≤ D := by rw [hDdef]; linarith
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
    apply div_le_div_of_nonneg_right _
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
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
  have hC280nn : (0 : ℝ) ≤ C0total285 K285 := by
    have hh := C0total285_ge_two285 hK285; linarith
  have hpowD : D ^ 12 ≤ 531441 * ℓ ^ 12 / (Real.log 2) ^ 12 := by
    have hstep : D ^ 12 ≤ (3 * ℓ / Real.log 2) ^ 12 :=
      pow_le_pow_left₀ hDpos.le hDle 12
    refine le_trans hstep (le_of_eq ?_)
    norm_num [div_pow, mul_pow]
  have hexpdom : C0total285 K285 * D ^ 12 * Real.log 2
      ≤ Cexpl285 K285 * ℓ ^ 12 := by
    unfold Cexpl285
    have h2ne : Real.log 2 ≠ 0 :=
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    have hmul := mul_le_mul_of_nonneg_left hpowD hC280nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le
    have heq1 : C0total285 K285 * (531441 * ℓ ^ 12 / (Real.log 2) ^ 12)
          * Real.log 2
        = C0total285 K285 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := by
      field_simp
    rw [heq1] at hmul2
    calc C0total285 K285 * D ^ 12 * Real.log 2
        = (C0total285 K285 * D ^ 12) * Real.log 2 := by ring
      _ ≤ C0total285 K285 * 531441 / (Real.log 2) ^ 11 * ℓ ^ 12 := hmul2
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
  have htermD : D ≤ 2 * D ^ 12 := by
    have hh := Erdos787Analytic.Sub340Rank1High.D_add_five_le273 hD2
    linarith
  have hn' : (n : ℝ) ≤ Cstep265 * D := hn
  have hterm3 : 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ (2 * Cstep265 * Closs278) * D ^ 12 := by
    have hClossnn : (0 : ℝ) ≤ Closs278 := Closs278_nonneg280
    have hstep : (n : ℝ) * (Closs278 * D ^ 11)
        ≤ (Cstep265 * D) * (Closs278 * D ^ 11) :=
      mul_le_mul_of_nonneg_right hn'
        (mul_nonneg hClossnn (pow_nonneg hDpos.le 11))
    have hmul2 := mul_le_mul_of_nonneg_left hstep
      (show (0 : ℝ) ≤ 2 by norm_num)
    refine le_trans hmul2 (le_of_eq ?_)
    have hpow : D * D ^ 11 = D ^ 12 := by rw [← pow_succ']
    calc 2 * ((Cstep265 * D) * (Closs278 * D ^ 11))
        = (2 * Cstep265 * Closs278) * (D * D ^ 11) := by ring
      _ = (2 * Cstep265 * Closs278) * D ^ 12 := by rw [hpow]
  have hE : (C0total278 + K285) * D ^ 12 + D + 2 * ((n : ℝ) * (Closs278 * D ^ 11))
      ≤ C0total285 K285 * D ^ 12 := by
    have hEeq : C0total285 K285 * D ^ 12
        = (C0total278 + K285) * D ^ 12 + 2 * D ^ 12
          + (2 * Cstep265 * Closs278) * D ^ 12 := by
      unfold C0total285 C0total280; ring
    rw [hEeq]
    linarith [htermD, hterm3]
  have hprod : (cardT : ℝ) ^ 2
        * (2 : ℝ) ^ (-(C0total285 K285 * D ^ 12)) ≤ midn := by
    have h2 : (2 : ℝ) ^ (-D)
          * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
            * (cardT : ℝ) ^ 2)
        ≤ μn * An ^ 2 :=
      mul_le_mul hμn hAn2 (by positivity) hμnn
    have hE' : (2 : ℝ) ^ (-(C0total285 K285 * D ^ 12))
        ≤ (2 : ℝ) ^ (-((C0total278 + K285) * D ^ 12)) * (2 : ℝ) ^ (-D)
          * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [hE]
    calc (cardT : ℝ) ^ 2 * (2 : ℝ) ^ (-(C0total285 K285 * D ^ 12))
        ≤ (cardT : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-((C0total278 + K285) * D ^ 12)) * (2 : ℝ) ^ (-D)
              * (2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))) :=
          mul_le_mul_of_nonneg_left hE' (sq_nonneg (cardT : ℝ))
      _ = (2 : ℝ) ^ (-((C0total278 + K285) * D ^ 12))
            * ((2 : ℝ) ^ (-D)
              * ((2 : ℝ) ^ (-(2 * ((n : ℝ) * (Closs278 * D ^ 11))))
                * (cardT : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (-((C0total278 + K285) * D ^ 12)) * (μn * An ^ 2) :=
          mul_le_mul_of_nonneg_left h2
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ = (2 : ℝ) ^ (-((C0total278 + K285) * (d0 + 2) ^ 12)) * μn * An ^ 2 := by
          rw [hDdef]; ring
      _ ≤ midn := hmany
  refine le_trans ?_ hprod
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (cardT : ℝ))
  have heq : (2 : ℝ) ^ (-(C0total285 K285 * D ^ 12))
      = Real.exp (-(C0total285 K285 * D ^ 12 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith [hexpdom])

end Erdos787Analytic.Sub394SmallRoth283

#print axioms Erdos787Analytic.Sub394SmallRoth283.C10_278_ge_1000
#print axioms Erdos787Analytic.Sub394SmallRoth283.midCount_growth285
#print axioms Erdos787Analytic.Sub394SmallRoth283.step285_of_genuine270285
#print axioms Erdos787Analytic.Sub394SmallRoth283.step285_of_packaging282_growth285
#print axioms Erdos787Analytic.Sub394SmallRoth283.dom_high_step285_uncond285
#print axioms Erdos787Analytic.Sub394SmallRoth283.dom_high_genuine285
#print axioms Erdos787Analytic.Sub394SmallRoth283.not_dom_gain285
#print axioms Erdos787Analytic.Sub394SmallRoth283.not_dom_step285_of_offspec285
#print axioms Erdos787Analytic.Sub394SmallRoth283.hSmallRoth283_discharge285
#print axioms Erdos787Analytic.Sub394SmallRoth283.smallRoth283_verbatim_of_mu_le_half285
#print axioms Erdos787Analytic.Sub394SmallRoth283.step280_rank1_285
#print axioms Erdos787Analytic.Sub394SmallRoth283.seq285_exists
#print axioms Erdos787Analytic.Sub394SmallRoth283.iter_terminal_diag285
#print axioms Erdos787Analytic.Sub394SmallRoth283.manyKM285_of_kappa285
#print axioms Erdos787Analytic.Sub394SmallRoth283.midCount285_chain_le
#print axioms Erdos787Analytic.Sub394SmallRoth283.many285_of_endpoint_growth285
#print axioms Erdos787Analytic.Sub394SmallRoth283.final_arith285
