import Erdos787Analytic.Sub521Gapcon
import Erdos787Analytic.Sub517Stanley
import Erdos787Analytic.Sub518Evens

/-!
# Sub490 scratch: is `EquidPiece488` / `EquidAtProduced489` true at produced
# tuples?  The Stanley-holed-interval would-be counterexample is killed by
# the evens obstruction (and, independently at genuine near-ambient, by the
# top-block counting obstruction); the literal `∀ R` form of
# `EquidAtProduced489` in Sub521 is moreover unusable at any produced tuple.

Scratch only: `C:\Temp\opencode\sub490_equid.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub490_equid.lean` (retry once).
Namespace `Erdos787Analytic.Sub526Equid`. No `sorry`.

## Reading (exact defs quoted in §0 and in the `.md`)

* `pairCount259 W B = #{(a,b) ∈ B² : a + b ∈ W.image (z ↦ z + z)}`
  (`Sub272SandersAudit.lean:137-143`), `translateBox260 t Box = Box.image (t + ·)`
  (`Sub274BogolyubovGap.lean:205-206`), `parityVec259 coord a = fun i => coord a i % 2`
  (`Sub272SandersAudit.lean:285-286`).
* `EquidPiece488` (`Sub514Freiman.lean:658-667`): single translate `T = {a₀}`,
  `∀ A ⊆ Xpp, ∀ t ∈ {a₀}, ∀ p, pairCount259 (t + Box) A_{t,p} ≤ R * pairCount259 Xpp A_{t,p}`.
* `GAPContain485` (`Sub498Fibreuni.lean:305-323`): same field with budget
  `d·log 2 + ET + ER ≤ 363·kf + log 8`, `#T ≤ exp ET`, `R ≤ exp ER`.
* `EquidAtProduced489` (`Sub521Gapcon.lean:525-534`): for every produced tuple
  (`ProducedTuple209`, `Sub209Hp1Prod.lean:598-617`, containing
  `ThresholdData`, `TuranConflict.lean:11830-11840`: `hno`, near
  `|Y| ≤ (1+kf⁻²⁹)|X|`, `hkbig`) with `kf ≥ 10^12`, and **every** `R` and every
  `GapRep488` datum, `EquidPiece488` — note: no lower bound / budget on `R`.

## Verdict (§§1-4 below; details + python tables in the `.md`)

1. **The literal `∀ R` statement is false at any produced tuple**
   (`not_equidAtProduced_of_produced490`, §1): taking `R = 0` and a nonempty
   parity class (box pair count `= |B|² > 0` by Sub521, RHS `= 0`) contradicts
   it. So Sub521's `EquidAtProduced489` is usable only in the budgeted form
   (the form in which Sub514's Freiman package consumes it:
   `(2^d)·R ≤ 8·exp(363·kf)`, and the `(Dd kf)^198` analogue used below).
2. **Decisive finite instance (§2, `m = 3`).** The holed interval
   `Xpp3 = [0,26] \ {2,5,6,7,8,11}` (midpoints of distinct Stanley₃ pairs)
   contains the even Stanley class `B3 = {0,4,10,12}` with box pair count
   `16 = |B3|²` and `pairCount259 Xpp3 B3 = 4` (diagonal only): ratio `4`,
   violating equidistribution at `R = 27/8` (`not_equid_Xpp3_490`). But
   `Xpp3` admits **no** produced-like data at `kf ≤ 5`: the evens set
   `K3 = {0,18,20,24,26}` has all pair midpoints in `Xpp3`
   (`no_hno_diag_Xpp3_490`, via Sub517 `false_of_evens_obstruction488`).
3. **General `m` dichotomy (§3, `stanley_holed_equid490`).** For the holed
   intervals `Xp488 (m+1)` of Sub517 (python: `m = 1..7`, ratio `= |B| = 2^{m-1}`
   for the even Stanley class, top run `[3^m, 3^{m+1})` fully present): either
   `kf ≤ 2^m + 1` and Sub517's evens obstruction (`no_produced_Xp488`, which
   is the `K488` set `{0} ∪ {2·3^m + 2i}`) shows no `diag + hno` data exist at
   all, or `kf > 2^m + 1` and `|B| ≤ 2^{m+1} ≤ (Dd kf)^198`
   (Sub517 `stanley_card_le_dd198_488`), so `|B|² ≤ (Dd kf)^198 · pairCount`
   by the diagonal pairs. Hence the Stanley-holed-interval family does
   **not** refute equidistribution at produced tuples, at loss `(Dd kf)^198`.
   At genuine scale `kf ≈ (log|X|)^{1/13}` (from `thr`), the evens branch
   always applies (`kf ≪ 2^m`), while the log-ratio `(m-1)·log 2` would
   eventually beat `198·log(Dd kf) ≈ 2772·log m` — the would-be violation
   is exactly what evens excludes.
4. **Independent top-block obstruction (§4, `top_block490`).** Counting
   `Y`-pairs two ways (Sub253 `yPair_lower_large253` vs `≤ |T|·|Y∖X|` by
   injecting `(a,b) ↦ (a, a+b)`): if `T ⊆ X` has all distinct pair sums
   outside `X` and `|Y∖X| < |T|/(4kf)`, then `hno` on `X` is impossible.
   At genuine near-ambient `|Y∖X| ≤ kf⁻²⁹|X|` this applies to any top block
   of relative size `≫ kf⁻²⁷` (for `Xpp3`, `kf = 3`: `|Y∖Xpp3| ≤ 1` already
   kills `hno`, `top_no_hno_Xpp3_490`). The lower-half variant
   `[0,(3^m-1)/2] \ H` collapses to Stanley itself (python, `m ≤ 7`:
   sizes `2^m`), whose doubling ratio `(3/2)^m` and density `(2/3)^m`
   violate the genuine `Dd kf` / `α`-floor scalings at large `m` (`.md` §3).

Scope honesty: §§2-3 settle the Stanley/interval-holed families in the
prompt's scope (`Box = [0,L]`, `d = 1`). A general proof of budgeted
`EquidAtProduced` for arbitrary produced `X''` is *not* claimed: it is the
in-tree open `YTransfer253` input (Sub518 §3 boundary warning), and §1 shows
the `∀R` formulation in Sub521 cannot be the right statement. No
produced-analogue counterexample was found in the python search (`.md` §2:
holed interval, lower-half/Stanley, checkerboard, two-piece, random, greedy
AP-free — every violator carries either an evens `K` with `|K| ≥ kf` at
genuine-scale `kf`, or a top block contradicting near-`hno`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub272SandersAudit
open Erdos787Analytic.Sub274BogolyubovGap
open scoped Pointwise

namespace Erdos787Analytic.Sub526Equid

set_option maxRecDepth 10000

/-! ## §0. Exact definitions quoted -/

/-- `pairSetMid259` quoted (`Sub272SandersAudit.lean:137-138`). -/
theorem pairSetMid259_spec490 (W B : Finset ℤ) :
    pairSetMid259 W B =
      (B ×ˢ B).filter (fun p => p.1 + p.2 ∈ W.image (fun z => z + z)) := rfl

/-- `pairCount259` quoted (`Sub272SandersAudit.lean:142-143`):
`#{pairs in B with sum in 2W}` as a real cast. -/
theorem pairCount259_spec490 (W B : Finset ℤ) :
    pairCount259 W B = ((pairSetMid259 W B).card : ℝ) := rfl

/-- `translateBox260` quoted (`Sub274BogolyubovGap.lean:205-206`). -/
theorem translateBox260_spec490 (t : ℤ) (Box : Finset ℤ) :
    translateBox260 t Box = Box.image (fun z => t + z) := rfl

/-- `parityVec259` quoted (`Sub272SandersAudit.lean:285-286`). -/
theorem parityVec259_spec490 {d : ℕ} (coord : ℤ → Fin d → ℤ) (a : ℤ) :
    parityVec259 coord a = fun i => coord a i % 2 := rfl

/-- `EquidPiece488` quoted (`Sub514Freiman.lean:658-667`). -/
theorem equidPiece488_spec490 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ} :
    Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
        (lo := lo) (hi := hi) (coord := coord) (R := R) ↔
      ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ ({a₀} : Finset ℤ), ∀ p : Fin d → ℤ,
        pairCount259
            (Sub274BogolyubovGap.translateBox260 t (gapBox259 step lo hi))
            (A.filter (fun a => (fun _ : ℤ => a₀) a = t
              ∧ parityVec259 coord a = p))
          ≤ R * pairCount259 Xpp
            (A.filter (fun a => (fun _ : ℤ => a₀) a = t
              ∧ parityVec259 coord a = p)) :=
  Iff.rfl

/-- `GAPContain485` field `hEquidPiece` quoted via Sub521
(`Sub498Fibreuni.lean:317-321`, budget `:322-323`): the same statement with
`∀ t ∈ T` and `(d:ℝ)·log 2 + ET + ER ≤ 363·kf + log 8`. -/
theorem gapContain485_spec490 {kf : ℕ} {Xp Xpp : Finset ℤ} :
    Sub498Fibreuni.GAPContain485 (kf := kf) (Xp := Xp) (Xpp := Xpp) ↔
      ∃ (d : ℕ) (T : Finset ℤ) (step lo hi : Fin d → ℤ) (pieceOf : ℤ → ℤ)
          (coord : ℤ → Fin d → ℤ) (R ET ER : ℝ),
        0 ≤ R ∧
        Set.InjOn (gapEval259 step)
          ↑(Fintype.piFinset fun i => Finset.Icc (lo i) (hi i)) ∧
        (∀ a ∈ Xp, ∃ t ∈ T, ∃ v ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i)),
          a = t + gapEval259 step v) ∧
        (∀ a ∈ Xpp, pieceOf a ∈ T
          ∧ coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
          ∧ a = pieceOf a + gapEval259 step (coord a)) ∧
        (Xp.card : ℝ) / 2 ≤ (Xpp.card : ℝ) ∧
        (∀ (A : Finset ℤ), A ⊆ Xpp → ∀ t ∈ T, ∀ p : Fin d → ℤ,
          pairCount259 (translateBox260 t (gapBox259 step lo hi))
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))
            ≤ R * pairCount259 Xpp
              (A.filter (fun a => pieceOf a = t ∧ parityVec259 coord a = p))) ∧
        (T.card : ℝ) ≤ Real.exp ET ∧ R ≤ Real.exp ER ∧
        (d : ℝ) * Real.log 2 + ET + ER ≤ 363 * (kf : ℝ) + Real.log 8 :=
  Sub521Gapcon.gapContain485_spec489

/-- **Single-piece reduction** (Sub521 `equidPiece488_iff489`): for
`T = {a₀}`, `EquidPiece488` ⟺ `|B|² ≤ R · pairCount259 Xpp B` for every
parity class `B` (box pair count is `|B|²`, Sub521
`pairCount_box_eq_card_sq489`). -/
theorem equidPiece488_iff490 {Xpp : Finset ℤ} {a₀ : ℤ} {d : ℕ}
    {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ} {R : ℝ}
    (hrep : ∀ a ∈ Xpp, coord a ∈ Fintype.piFinset (fun i => Finset.Icc (lo i) (hi i))
      ∧ a = a₀ + gapEval259 step (coord a)) :
    Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀) (step := step)
        (lo := lo) (hi := hi) (coord := coord) (R := R) ↔
      ∀ (A : Finset ℤ), A ⊆ Xpp → ∀ p : Fin d → ℤ,
        ((A.filter (fun a => parityVec259 coord a = p)).card : ℝ) ^ 2
          ≤ R * pairCount259 Xpp
              (A.filter (fun a => parityVec259 coord a = p)) :=
  Sub521Gapcon.equidPiece488_iff489 hrep

/-! ## §1. The literal `∀ R` form of `EquidAtProduced489` (Sub521) is false
at any produced tuple: it must be read with the budget on `R`. -/

/-- **Sub521's `EquidAtProduced489` cannot hold at a produced tuple**:
its `∀ {R}` has no lower bound (`Sub521Gapcon.lean:525-534`). At `R = 0`
a nonempty parity class has box pair count `|B|² > 0 = R · pairCount`.
Hence the statement is only usable in budgeted form (as consumed by
Sub514's Freiman package, `(2^d)·R ≤ 8·exp(363·kf)`); as stated it is
equivalent (given a `GapRep488` datum) to the nonexistence of produced
tuples — it is not an equidistribution input. -/
theorem not_equidAtProduced_of_produced490 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp Xpp : Finset ℤ} {d0 : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp Xpp d0 f)
    (hkf : 10 ^ 12 ≤ kf)
    {a₀ : ℤ} {d : ℕ} {step lo hi : Fin d → ℤ} {coord : ℤ → Fin d → ℤ}
    (hGapRep : Sub514Freiman.GapRep488 (Xp := Xp) (Xpp := Xpp)
      a₀ step lo hi coord)
    (hXppne : Xpp.Nonempty) :
    ¬ Sub521Gapcon.EquidAtProduced489 := by
  intro hEq
  have hPiece : Sub514Freiman.EquidPiece488 (Xpp := Xpp) (a₀ := a₀)
      (step := step) (lo := lo) (hi := hi) (coord := coord) (R := (0 : ℝ)) :=
    hEq hprod hkf hGapRep
  rw [equidPiece488_iff490 hGapRep.2.2] at hPiece
  obtain ⟨a₀', ha₀'⟩ := hXppne
  have hle := hPiece Xpp (Finset.Subset.refl _) (parityVec259 coord a₀')
  have hmem : a₀' ∈ Xpp.filter (fun a => parityVec259 coord a = parityVec259 coord a₀') :=
    Finset.mem_filter.mpr ⟨ha₀', rfl⟩
  have hcardpos : 0 < (Xpp.filter
      (fun a => parityVec259 coord a = parityVec259 coord a₀')).card :=
    Finset.card_pos.mpr ⟨a₀', hmem⟩
  rw [zero_mul] at hle
  have hpos : (0 : ℝ) < ((Xpp.filter
      (fun a => parityVec259 coord a = parityVec259 coord a₀')).card : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast hcardpos) 2
  linarith

/-! ## §2. Decisive finite instance at `m = 3`: ratio `4`, but evens-killed -/

/-- The holed interval `[0,26] \ H₃`, `H₃ = {2,5,6,7,8,11}` the midpoints of
distinct same-parity Stanley₃ pairs (python §2 of the `.md`; equals
`Sub517Stanley.Xp488 3`, see `Xpp3_eq_Xp488_490`). -/
def Xpp3_490 : Finset ℤ :=
  {0, 1, 3, 4, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26}

/-- Even parity class of Stanley₃. -/
def B3_490 : Finset ℤ := {0, 4, 10, 12}

/-- Evens obstruction set (Sub517 `K488 2 = {0} ∪ {18+2i : i ∈ Stanley₂}`). -/
def K3_490 : Finset ℤ := {0, 18, 20, 24, 26}

theorem Xpp3_card490 : Xpp3_490.card = 21 := by decide
theorem B3_card490 : B3_490.card = 4 := by decide
theorem K3_card490 : K3_490.card = 5 := by decide

theorem B3_subset_Xpp3_490 : B3_490 ⊆ Xpp3_490 := by decide
theorem B3_subset_S489_490 : B3_490 ⊆ Sub521Gapcon.S489 := by decide
theorem K3_subset_Xpp3_490 : K3_490 ⊆ Xpp3_490 := by decide

/-- `B3` is midpoint-free with respect to `Xpp3` (finite check): every
`Xpp3`-midpoint pair in `B3` is diagonal. -/
theorem B3_apfree_Xpp3_490 : ∀ a ∈ B3_490, ∀ b ∈ B3_490, ∀ z ∈ Xpp3_490,
    a + b = z + z → a = b := by decide

theorem Xpp3_bounds490 : ∀ a ∈ Xpp3_490, 0 ≤ a ∧ a ≤ 26 := by decide

/-- `pairCount259 Xpp3 B3 = 4` (diagonal only), by the card-bij pattern of
Sub517 `intPair488`. -/
theorem pairCount_Xpp3_B3_490 : pairCount259 Xpp3_490 B3_490 = 4 := by
  have hcard : (pairSetMid259 Xpp3_490 B3_490).card
      = (B3_490.image (fun a => (a, a))).card := by
    apply Finset.card_bij (fun p _ => p)
    · intro p hp
      rw [pairSetMid259_spec490, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨ha, hb⟩, hmem⟩ := hp
      obtain ⟨z, hzX, hz⟩ := Finset.mem_image.mp hmem
      have hab : p.1 = p.2 :=
        B3_apfree_Xpp3_490 p.1 ha p.2 hb z hzX hz.symm
      exact Finset.mem_image.mpr ⟨p.1, ha, Prod.ext rfl hab⟩
    · intro p _ q _ hpq
      exact hpq
    · intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨a, ha, rfl⟩ := hq
      refine ⟨(a, a), ?_, rfl⟩
      rw [pairSetMid259_spec490, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha, ha⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨a, B3_subset_Xpp3_490 ha, rfl⟩
  have himg : (B3_490.image (fun a => (a, a))).card = 4 := by decide
  rw [pairCount259_spec490, hcard, himg]
  norm_num

/-- Box pair count of the parity class `B3` is `|B3|² = 16` (Sub521
`pairCount_box_eq_card_sq489` in the interval datum of Sub521 §3). -/
theorem pairCount_box_B3_490 :
    pairCount259 (translateBox260 0
      (gapBox259 Sub521Gapcon.step489 Sub521Gapcon.lo489 Sub521Gapcon.hi489)) B3_490
      = 16 := by
  have hcoordB : ∀ a ∈ B3_490,
      Sub521Gapcon.coord489 a ∈ Fintype.piFinset
          (fun i => Finset.Icc (Sub521Gapcon.lo489 i) (Sub521Gapcon.hi489 i))
        ∧ a = 0 + gapEval259 Sub521Gapcon.step489 (Sub521Gapcon.coord489 a) :=
    fun a ha => ⟨Sub521Gapcon.coord489_mem489 (B3_subset_S489_490 ha),
      by simp [Sub521Gapcon.gapEval489, Sub521Gapcon.coord489]⟩
  have hparB : ∀ a ∈ B3_490, ∀ b ∈ B3_490,
      parityVec259 Sub521Gapcon.coord489 a = parityVec259 Sub521Gapcon.coord489 b := by
    decide
  rw [Sub521Gapcon.pairCount_box_eq_card_sq489 hcoordB hparB, B3_card490]
  norm_num

/-- **The datum violates equidistribution at `R = 27/8`** (ratio `16/4 = 4 >
27/8`), with `A = B3 ⊆ Xpp3`, `t = 0`, `p ≡ 0`. This is Sub521's
`not_equid489` with `Xpp` replaced by the holed interval — the violator
class sits inside the larger `Xpp3`. -/
theorem not_equid_Xpp3_490 : ¬ Sub514Freiman.EquidPiece488
    (Xpp := Xpp3_490) (a₀ := 0)
    (step := Sub521Gapcon.step489) (lo := Sub521Gapcon.lo489)
    (hi := Sub521Gapcon.hi489) (coord := Sub521Gapcon.coord489)
    (R := 27 / 8) := by
  intro h
  set Bf : Finset ℤ := B3_490.filter
    (fun a => (fun _ : ℤ => 0) a = 0
      ∧ parityVec259 Sub521Gapcon.coord489 a = fun _ => 0) with hBfdef
  have hle := h B3_490 B3_subset_Xpp3_490 0 (Finset.mem_singleton_self 0)
    (fun _ => 0)
  have hBeq : Bf = B3_490 := by decide
  have hleB : pairCount259 (translateBox260 0
        (gapBox259 Sub521Gapcon.step489 Sub521Gapcon.lo489 Sub521Gapcon.hi489)) Bf
      ≤ (27 / 8) * pairCount259 Xpp3_490 Bf := hle
  rw [hBeq, pairCount_box_B3_490, pairCount_Xpp3_B3_490] at hleB
  norm_num at hleB

/-- `Xpp3` is Sub517's holed interval `Xp488 3` (finite check). -/
theorem Xpp3_eq_Xp488_490 : Xpp3_490 = Sub517Stanley.Xp488 3 := by decide

/-- **Evens obstruction at `m = 3`**: every pair of distinct elements of
`K3 = {0,18,20,24,26}` has its midpoint in `Xpp3` (finite check; the
general-`m` form is Sub517 `K488_midpoints_Xp488`). -/
theorem K3_midpoints490 : ∀ a ∈ K3_490, ∀ b ∈ K3_490, a ≠ b →
    ∃ z ∈ Xpp3_490, a + b = z + z := by decide

/-- **No produced-like data on `Xpp3` at `kf = 5`** (hence at any
`kf ≤ 5` by subset, `no_hno_diag_Xpp3_le490`): `hno` on any `X ⊇ Xpp3`
plus diagonal avoidance on `Xpp3` is contradictory, by Sub517
`false_of_evens_obstruction488`. So the ratio-`4` datum above cannot
occur at a produced tuple with `kf ≤ 5` — and at genuine scale
`kf ≈ (log|X|)^{1/13} ≪ 5` is impossible too since genuine `kf` is huge,
but then `kf > 5` puts us in the dichotomy branch of §3 where the budget
`(Dd kf)^198` already exceeds the ratio. -/
theorem no_hno_diag_Xpp3_490 {X Y : Finset ℤ}
    (hXpX : Xpp3_490 ⊆ X)
    (hdiag : ∀ a ∈ Xpp3_490, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = 5 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    False :=
  Sub517Stanley.false_of_evens_obstruction488 hXpX K3_subset_Xpp3_490
    K3_card490 hdiag hno K3_midpoints490

/-- Evens obstruction at every `kf ≤ 5` on `Xpp3`. -/
theorem no_hno_diag_Xpp3_le490 {kf : ℕ} (hkf : kf ≤ 5) {X Y : Finset ℤ}
    (hXpX : Xpp3_490 ⊆ X)
    (hdiag : ∀ a ∈ Xpp3_490, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    False := by
  obtain ⟨K', hK'sub, hK'card⟩ :=
    Finset.exists_subset_card_eq (s := K3_490) (n := kf)
      (by rw [K3_card490]; exact hkf)
  exact Sub517Stanley.false_of_evens_obstruction488 hXpX
    (hK'sub.trans K3_subset_Xpp3_490) hK'card hdiag hno
    (fun a ha b hb hab => K3_midpoints490 a (hK'sub ha) b (hK'sub hb) hab)

/-- The interval GAP datum for `Xpp3` (properness from Sub521). -/
theorem gapRep_Xpp3_490 : Sub514Freiman.GapRep488 (Xp := Xpp3_490)
    (Xpp := Xpp3_490) 0 Sub521Gapcon.step489 Sub521Gapcon.lo489
    Sub521Gapcon.hi489 Sub521Gapcon.coord489 := by
  have hcoordmem : ∀ a ∈ Xpp3_490,
      Sub521Gapcon.coord489 a ∈ Fintype.piFinset
        (fun i => Finset.Icc (Sub521Gapcon.lo489 i) (Sub521Gapcon.hi489 i)) := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h := Xpp3_bounds490 a ha
    simp only [Sub521Gapcon.lo489, Sub521Gapcon.hi489, Sub521Gapcon.coord489]
    exact h
  refine ⟨Sub521Gapcon.proper489, ?_, ?_⟩
  · intro a ha
    exact ⟨Sub521Gapcon.coord489 a, hcoordmem a ha,
      by simp [Sub521Gapcon.gapEval489, Sub521Gapcon.coord489]⟩
  · intro a ha
    exact ⟨hcoordmem a ha,
      by simp [Sub521Gapcon.gapEval489, Sub521Gapcon.coord489]⟩

/-! ## §3. General-`m` dichotomy for the Stanley-holed intervals -/

/-- **Dichotomy**: at data with `Xp488 (m+1) ⊆ X`, diagonal avoidance on
`Xp488 (m+1)` and `hno` on `X` at scale `kf`, every `B ⊆ Xp488 (m+1)` with
`|B| ≤ 2^{m+1}` (in particular every parity class of Stanley_{m+1}, whose
`Xpp`-pair count is exactly `|B|` — python §2, and §2 above at `m = 3`)
satisfies `|B|² ≤ (Dd kf)^198 · pairCount259 (Xp488 (m+1)) B`.

Proof: if `kf ≤ 2^m + 1`, Sub517's evens set `K488 m` (card `2^m + 1`)
contradicts `hno` + diag (`no_produced_Xp488`). Else
`|B| ≤ 2^{m+1} ≤ (Dd kf)^198` (Sub517 `stanley_card_le_dd198_488`) and
`pairCount ≥ |B|` by diagonal pairs (Sub253). So the holed-interval
family — whose ratio is `|B|`, growing like `2^{m-1}` and eventually
beating any `(Dd kf)^198` with `kf ≈ (log|X|)^{1/13}` — is never a
produced counterexample: the evens branch is exactly the genuine one. -/
theorem stanley_holed_equid490 {m kf : ℕ} {X Y B : Finset ℤ}
    (hXpX : Sub517Stanley.Xp488 (m + 1) ⊆ X)
    (hdiag : ∀ a ∈ Sub517Stanley.Xp488 (m + 1), a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hBXp : B ⊆ Sub517Stanley.Xp488 (m + 1))
    (hBcard : B.card ≤ 2 ^ (m + 1)) :
    (B.card : ℝ) ^ 2 ≤ (Sub69MdblBound.Dd kf) ^ 198
      * pairCount259 (Sub517Stanley.Xp488 (m + 1)) B := by
  by_cases hkf : kf ≤ 2 ^ m + 1
  · exact False.elim (Sub517Stanley.no_produced_Xp488 hkf hXpX hdiag hno)
  · push Not at hkf
    have hBle : (B.card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
      have h1 : (B.card : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hBcard
      exact le_trans h1 (Sub517Stanley.stanley_card_le_dd198_488 hkf)
    have hdiagpairs : (B.card : ℝ)
        ≤ pairCount259 (Sub517Stanley.Xp488 (m + 1)) B := by
      have h := Sub253UniformHno.card_le_intPairCount253 hBXp
      rwa [Sub272SandersAudit.intPairCount_eq_pairCount259] at h
    calc (B.card : ℝ) ^ 2 = (B.card : ℝ) * (B.card : ℝ) := by ring
      _ ≤ (Sub69MdblBound.Dd kf) ^ 198
            * pairCount259 (Sub517Stanley.Xp488 (m + 1)) B :=
          mul_le_mul hBle hdiagpairs (Nat.cast_nonneg _)
            (le_trans (Nat.cast_nonneg _) hBle)

/-- Stanley_{m+1} (in ℤ) lies in the holed interval `Xp488 (m+1)`:
Stanley points are not midpoints of distinct Stanley pairs (3-AP-free).
Hence every parity class `B` of Stanley_{m+1} meets the hypotheses of
`stanley_holed_equid490` with `|B| ≤ 2^{m+1}` (Sub518
`stanleyInt489_card`). -/
theorem stanleyInt_subset_Xp488_490 (m : ℕ) :
    Sub518Evens.stanleyInt489 (m + 1) ⊆ Sub517Stanley.Xp488 (m + 1) := by
  intro z hz
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
  rw [Sub517Stanley.mem_Xp488_iff (Sub512Uniform2.stanley487_lt hs)]
  intro hmid
  unfold Sub517Stanley.mid488 at hmid
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hmid
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨ha, hb⟩, hne, heven⟩ := hp
  have hsum : p.1 + p.2 = 2 * s := by omega
  exact hne (Sub512Uniform2.stanley487_ap_free ha hb hs hsum)

/-- **Sharpness for general `m`**: for `B ⊆ Stanley_{m+1}` (in ℤ),
`pairCount259 (Xp488 (m+1)) B = |B|` exactly (diagonal only). Indeed a
witness `a + b = z + z` with `z ∈ Xp488 (m+1)` and distinct
`a, b ∈ Stanley` would put `z` (as a natural) in `mid488 (m+1)`,
contradicting `z ∈ Xp488` (Sub517 `mem_Xp488_iff`). Hence the ratio in
`stanley_holed_equid490` is exactly `|B|` for Stanley classes (python:
`|B| = 2^{m-1}` for the even class, `m = 1..7`; Lean at `m = 3`:
`pairCount_Xpp3_B3_490`). -/
theorem pairCount_stanley_Xp488_eq490 {m : ℕ} {B : Finset ℤ}
    (hB : B ⊆ Sub518Evens.stanleyInt489 (m + 1)) :
    pairCount259 (Sub517Stanley.Xp488 (m + 1)) B = (B.card : ℝ) := by
  have hcard : (pairSetMid259 (Sub517Stanley.Xp488 (m + 1)) B).card = B.card := by
    have hbij : (pairSetMid259 (Sub517Stanley.Xp488 (m + 1)) B).card
        = (B.image (fun a => (a, a))).card := by
      apply Finset.card_bij (fun p _ => p)
      · intro p hp
        obtain ⟨a, b⟩ := p
        rw [pairSetMid259_spec490, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨ha, hb⟩, hmem⟩ := hp
        obtain ⟨z, hzX, hz⟩ := Finset.mem_image.mp hmem
        -- Cast `a, b` to naturals in Stanley.
        obtain ⟨a', ha', haeq⟩ := Finset.mem_image.mp (hB ha)
        obtain ⟨b', hb', hbeq⟩ := Finset.mem_image.mp (hB hb)
        -- Cast `z` to a natural using `Xp488 ⊆ Icc 0 _`.
        have hzIcc : z ∈ Finset.Icc (0 : ℤ) ((3 : ℤ) ^ (m + 1) - 1) :=
          (Finset.mem_sdiff.mp hzX).1
        rw [Finset.mem_Icc] at hzIcc
        obtain ⟨hz0, hz1⟩ := hzIcc
        set z' := z.toNat with hz'def
        have hz'eq : ((z' : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
        have hz'lt : z' < 3 ^ (m + 1) := by
          have hcast : ((z' : ℕ) : ℤ) ≤ (3 : ℤ) ^ (m + 1) - 1 := by
            rw [hz'eq]; exact hz1
          have h3 : ((3 ^ (m + 1) : ℕ) : ℤ) = (3 : ℤ) ^ (m + 1) := by push_cast; ring
          have hltZ : ((z' : ℕ) : ℤ) < ((3 ^ (m + 1) : ℕ) : ℤ) := by
            rw [h3]; linarith
          exact_mod_cast hltZ
        have hz'notmid : z' ∉ Sub517Stanley.mid488 (m + 1) := by
          rw [← Sub517Stanley.mem_Xp488_iff hz'lt, hz'eq]
          exact hzX
        have haa : a = ((a' : ℕ) : ℤ) := haeq.symm
        have hbb : b = ((b' : ℕ) : ℤ) := hbeq.symm
        have hsumN : a' + b' = 2 * z' := by
          have hZ : ((a' : ℤ) + (b' : ℤ)) = ((2 * z' : ℕ) : ℤ) := by
            push_cast
            rw [haeq, hbeq, hz'eq]
            linarith [hz]
          exact_mod_cast hZ
        have hab : a' = b' := by
          by_contra hne
          apply hz'notmid
          unfold Sub517Stanley.mid488
          exact Finset.mem_image.mpr ⟨(a', b'), by
            rw [Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨ha', hb'⟩, hne, by omega⟩, by dsimp only; omega⟩
        exact Finset.mem_image.mpr ⟨a, ha, Prod.ext rfl
          (by show a = b; rw [haa, hbb, hab])⟩
      · intro p _ q _ hpq
        exact hpq
      · intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨a, ha, rfl⟩ := hq
        refine ⟨(a, a), ?_, rfl⟩
        rw [pairSetMid259_spec490, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨ha, ha⟩, ?_⟩
        exact Finset.mem_image.mpr
          ⟨a, stanleyInt_subset_Xp488_490 m (hB ha), rfl⟩
    rw [hbij]
    exact Finset.card_image_of_injective _
      (fun a b h => by simpa using congrArg Prod.fst h)
  rw [pairCount259_spec490, hcard]

/-! ## §4. Top-block counting obstruction (near-ambient `hno` form) -/

/-- **Top-block lemma**: let `T ⊆ X` with all distinct pair sums outside
`X` (e.g. a top block `T ⊆ (max X / 2, max X]`), `X ⊆ Y`, `hno` on `X` at
scale `kf`, `4·kf ≤ |T|`, and `|Y ∖ X| < |T|/(4·kf)`. Then `False`:
Sub253 `yPair_lower_large253` gives `|T|²/(4kf) ≤ yPairCount T Y`, while
`(a,b) ↦ (a, a+b)` injects the `Y`-pairs of `T` into `T × (Y∖X)`, giving
`yPairCount ≤ |T|·|Y∖X|`. At genuine near-ambient
`|Y∖X| ≤ kf⁻²⁹·|X|` this kills `hno` whenever a top block has relative
size `≫ kf⁻²⁷` — the top-`kf` obstruction of Sub517 §1, counting form. -/
theorem top_block490 {kf : ℕ} {X Y T : Finset ℤ} (hk : 1 ≤ kf)
    (hTX : T ⊆ X)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hTop : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a + b ∉ X)
    (hTlarge : 4 * (kf : ℝ) ≤ (T.card : ℝ))
    (hsmall : ((Y \ X).card : ℝ) < (T.card : ℝ) / (4 * (kf : ℝ))) :
    False := by
  have hkpos : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast hk
  have h4 : (0 : ℝ) < 4 * (kf : ℝ) := by linarith
  have hTpos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le h4 hTlarge
  -- Lower bound (Sub253 Step 1).
  have hlower := Sub253UniformHno.yPair_lower_large253 hk hTX hno hTlarge
  -- Upper bound by injection into T × (Y ∖ X).
  have hnat : ((T ×ˢ T).filter
        (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card
      ≤ T.card * (Y \ X).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (f := fun p : ℤ × ℤ => (p.1, p.1 + p.2))
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      show (p.1, p.1 + p.2) ∈ ↑(T ×ˢ (Y \ X))
      rw [Finset.mem_product]
      exact ⟨hp.1.1, Finset.mem_sdiff.mpr
        ⟨hp.2.2, hTop p.1 hp.1.1 p.2 hp.1.2 hp.2.1⟩⟩
    · intro p _ q _ h
      dsimp only at h
      rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact Prod.ext h1 (by linarith)
  have hupper : Sub253UniformHno.yPairCount253 T Y
      ≤ (T.card : ℝ) * ((Y \ X).card : ℝ) := by
    have hcast : ((((T ×ˢ T).filter
          (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card : ℕ) : ℝ)
        ≤ ((T.card * (Y \ X).card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hle : (T.card : ℝ) ^ 2 / (4 * (kf : ℝ))
      ≤ (T.card : ℝ) * ((Y \ X).card : ℝ) :=
    le_trans hlower hupper
  have hE4 : ((Y \ X).card : ℝ) * (4 * (kf : ℝ)) < (T.card : ℝ) :=
    (lt_div_iff₀ h4).mp hsmall
  have hle2 : (T.card : ℝ) ^ 2
      ≤ ((Y \ X).card : ℝ) * (T.card : ℝ) * (4 * (kf : ℝ)) := by
    have h := (div_le_iff₀ h4).mp hle
    calc (T.card : ℝ) ^ 2 ≤ ((T.card : ℝ) * ((Y \ X).card : ℝ)) * (4 * (kf : ℝ)) := h
      _ = ((Y \ X).card : ℝ) * (T.card : ℝ) * (4 * (kf : ℝ)) := by ring
  have hlt2 : ((Y \ X).card : ℝ) * (T.card : ℝ) * (4 * (kf : ℝ))
      < (T.card : ℝ) ^ 2 := by
    calc ((Y \ X).card : ℝ) * (T.card : ℝ) * (4 * (kf : ℝ))
        = (((Y \ X).card : ℝ) * (4 * (kf : ℝ))) * (T.card : ℝ) := by ring
      _ < (T.card : ℝ) * (T.card : ℝ) :=
          mul_lt_mul_of_pos_right hE4 hTpos
      _ = (T.card : ℝ) ^ 2 := by ring
  linarith

/-- Top block of `Xpp3`: the full run `{14,…,26}` (python: top run of the
holed interval; all distinct pair sums lie in `[29,51]`, outside `Xpp3`). -/
def T3_490 : Finset ℤ :=
  {14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26}

theorem T3_card490 : T3_490.card = 13 := by decide
theorem T3_subset_Xpp3_490 : T3_490 ⊆ Xpp3_490 := by decide
theorem T3_top490 : ∀ a ∈ T3_490, ∀ b ∈ T3_490, a ≠ b → a + b ∉ Xpp3_490 := by
  decide

/-- **Near-ambient kills `hno` on `Xpp3` at `kf = 3` with `|Y∖Xpp3| ≤ 1`**
(independent of diagonal avoidance; genuine near gives
`|Y∖X| ≤ kf⁻²⁹|X| < 1`). -/
theorem top_no_hno_Xpp3_490 {Y : Finset ℤ} (hE : (Y \ Xpp3_490).card ≤ 1)
    (hno : ∀ K ⊆ Xpp3_490, K.card = 3 →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :
    False := by
  apply top_block490 (kf := 3) (X := Xpp3_490) (T := T3_490) (by norm_num)
    T3_subset_Xpp3_490 hno T3_top490
  · rw [T3_card490]; norm_num
  · rw [T3_card490]
    have hcast : ((Y \ Xpp3_490).card : ℝ) ≤ 1 := by exact_mod_cast hE
    norm_num
    linarith

end Erdos787Analytic.Sub526Equid

#print axioms Erdos787Analytic.Sub526Equid.pairCount259_spec490
#print axioms Erdos787Analytic.Sub526Equid.equidPiece488_spec490
#print axioms Erdos787Analytic.Sub526Equid.gapContain485_spec490
#print axioms Erdos787Analytic.Sub526Equid.equidPiece488_iff490
#print axioms Erdos787Analytic.Sub526Equid.not_equidAtProduced_of_produced490
#print axioms Erdos787Analytic.Sub526Equid.pairCount_Xpp3_B3_490
#print axioms Erdos787Analytic.Sub526Equid.pairCount_box_B3_490
#print axioms Erdos787Analytic.Sub526Equid.not_equid_Xpp3_490
#print axioms Erdos787Analytic.Sub526Equid.Xpp3_eq_Xp488_490
#print axioms Erdos787Analytic.Sub526Equid.no_hno_diag_Xpp3_le490
#print axioms Erdos787Analytic.Sub526Equid.gapRep_Xpp3_490
#print axioms Erdos787Analytic.Sub526Equid.stanley_holed_equid490
#print axioms Erdos787Analytic.Sub526Equid.stanleyInt_subset_Xp488_490
#print axioms Erdos787Analytic.Sub526Equid.pairCount_stanley_Xp488_eq490
#print axioms Erdos787Analytic.Sub526Equid.top_block490
#print axioms Erdos787Analytic.Sub526Equid.top_no_hno_Xpp3_490
