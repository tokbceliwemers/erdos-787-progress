import Erdos787Analytic.Sub529Dens490
import Erdos787Analytic.Sub518Evens
import Erdos787Analytic.Sub503Transfer
import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub515Dom

/-!
# Sub492 — Row489 kept-mass via bad rows + Meshalkin + evens (direct route)

Scratch only: `C:\Temp\opencode\sub492_dens490.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub535Dens490km`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub492_dens490.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Context (Sub529 interface, read in-tree)

Sub529Dens490 (`kept491_card_ge_trim491`) proves kept mass from
`Dens490Avg491`: averaged pair lower bound **plus** the order-1 row upper
bound `rowCount(x) ≤ (1+εup)γ0|X0|`.  The prompt for this file flags the
order-1 upper bound as false worst-case (`rowMean` up to `1/γ0`), so the
Markov route of Sub529 cannot be fed.  This file takes the direct route:
assume bad mass `≥ η|X0|` for `η = 1/(10000·9216k²)`, drive a
Kelley–Meka density increment on the bad set to a dense piece, find a
long AP there by Meshalkin counting, transfer it to `ℤ`, and contradict
the evens obstruction (`Sub518Evens.no_fullAP_produced489`).

## What is proved unconditionally here

* §1 Bad-row violators, quantified: `x ∈ bad491` iff
  `rowCount(x) < γ0(1-1/(9216k²))|X0|` (`mem_bad492`); the bad pairs
  `(x,y) ∈ Bad×X0` with `x+y ∉ W0 = 2X0` number at least
  `|Bad||X0|(1-γ0(1-1/(9216k²)))` (`bad_pairs_lower492`); their distinct
  midpoints (ZMod halving, `N` odd) number at least
  `|Bad||X0|(1-γ0(1-1/(9216k²)))` counted against multiplicity `|Bad|`
  (`bad_midpoints_lower492`).
* §2 Meshalkin counting, generic additive group: APs indexed by
  starts `a ∈ P0` and differences `d ∈ D`, all points landing in `P`;
  if `(P∖A)·L < |P0|` holes-worth, some AP with `d ≠ 0` lies entirely in
  `A` (`exists_AP_avoid492`).  Bohr pieces supply the AP family
  (`nsmul_mem_bohr492`, `ap_mem_translate_bohr492`: radii add,
  `ρ1 + j·ρ2 ≤ ρbig`), and the density form
  `holes ≤ |P|/(16·kf·log(2kf)) ⇒ holes·(2kf) < |P|` for `kf ≥ 2`
  (`holes_count_lt492`, via `log 4 > 1`).
* §3 Transfer: a ZMod AP in `X''.image f` (`f` order-2 Freiman iso,
  Sub503 `midpoint_iff486`) lifts to a `ℤ` AP in `X''`
  (`exists_intAP_of_zmodAP492`), which contradicts the evens lemma at a
  produced tuple (`false_of_zmodAP492`, via Sub518
  `no_fullAP_produced489`).  Hence a dense piece in the sense of
  `DensePiece492` is already impossible at produced tuples
  (`false_of_densePiece492`).
* §4 KM dichotomy in ℤ-box form, from the unconditional in-tree step
  (Sub412 `uniformStep412` : `UniformStep407 B407`, iterated by Sub410
  `iter407`): for `A0` in a box of density `≥ 2^{-d0}`, either the
  terminal many-midpoint-triples bound for `A0`, or a sub-box piece of
  density `≥ 1-ε` with the Sub410 size/rank accounting
  (`km_dichotomy492`).
* §5 Kept mass modulo the KM interface `KM492` (§5 below):
  `kept_mass492_of_KM492`: at a produced tuple with `X0 = X''.image f`,
  if bad mass `≥ η|X0|` yields a `DensePiece492`, then
  `|kept491| ≥ (1-η)|X0|`, `η = 1/(10000·9216k²)`.

## The interface, and why it is not discharged here (honest flags)

`KM492` (§5) says: bad mass `≥ η|X0|` ⇒ `DensePiece492` (a Bohr-style
piece `P0 → P` in ZMod with AP family `D`, holes `(P∖X0)·(2kf) < |P0|`).
Three gaps separate this from the in-tree KM material, and the `.md`
details each:

1. **Boxes vs Bohr pieces.**  §4's dense piece lives in a `ℤ^s` box and
   its conclusion data (density, size, `midCount`) carry no Freiman map
   back to `X''`; an AP in that box does not give an AP in `X0`.  Sub405
   `density_increment` is in product `∏ ZMod (Ns' i)` with distinct
   prime moduli and a `knormLoc261` deviation trigger, not single
   `ZMod N` with the Sub505 spectral Bohr set `Γ`.  Neither supplies
   `DensePiece492` as stated.
2. **The many-triples branch.**  The averaging route (terminal bound on
   `Bad∩J` for a dyadic `J`, `Fin 1` lift identification
   `midCount261 =` integer triple count, `ℤ`/`ZMod` row-count transfer,
   and `γ0 ≪ 2^{-t}` against the `O(log kf)` dyadic descent length) is
   sketched in the `.md` but not formalized; the descent itself
   (bad-density `≥ 1/2` interval with `|J| ≥ exp(kf^13/1024 - O(log²kf))`)
   is not in-tree either.
3. **Tightness.**  By §3, `DensePiece492` alone is false at produced
   tuples, so `KM492` is (over the produced base, given §2–§3) equivalent
   to the kept-mass conclusion: the interface is exact, not a weakening.
   Discharging it is precisely the KM-increment-to-dense-ZMod-piece
   theorem; §4 is the ℤ-box shadow of that theorem.

Constants: the generic Meshalkin bound needs only
`holes·L < |P0|` (pair counting: bad pairs `≤ holes·L·|D∖{0}|`); the
prompt's `|P0|²/(8kf)` AP count and `1/(16kf·log(2kf))` density are
sufficient but not necessary — `holes_count_lt492` records the
conversion at `kf ≥ 2`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub518Evens
open Erdos787Analytic.Sub503Transfer
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub410Iteration
open Erdos787Analytic.Sub411ArbitraryBox
open Erdos787Analytic.Sub412KMFinal

namespace Erdos787Analytic.Sub535Dens490km

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. The trim density `η = 1/(10000·9216k²)` -/

/-- Trim discard density for the kept-mass conclusion. -/
noncomputable def eta492 (k : ℕ) : ℝ := 1 / (10000 * (9216 * (k : ℝ) ^ 2))

theorem eta492_pos {k : ℕ} (hk : 0 < k) : 0 < eta492 k := by
  unfold eta492
  positivity

/-! ## §1. Bad rows: membership, bad-pair count, distinct bad midpoints -/

/-- Bad pairs for the kept-mass argument: `(x,y) ∈ Bad ×ˢ X0` with
`x + y ∉ W0of X0` (i.e. the ZMod midpoint `(x+y)/2` is outside `X0`). -/
noncomputable def badPairs492 {k N : ℕ} (X0 : Finset (ZMod N)) (γ0 : ℝ) :
    Finset (ZMod N × ZMod N) :=
  ((bad491 (k := k) X0 (W0of X0) γ0) ×ˢ X0).filter
    (fun p => p.1 + p.2 ∉ W0of X0)

/-- Distinct bad midpoints: image of `badPairs492` under ZMod halving. -/
noncomputable def badMidpoints492 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    (X0 : Finset (ZMod N)) (γ0 : ℝ) : Finset (ZMod N) :=
  (badPairs492 (k := k) X0 γ0).image (fun p => midZ490 hNodd p.1 p.2)

/-- **Bad-row membership**: `x` is bad iff it lies in `X0` and its row
count is below the Row489 threshold `γ0(1-1/(9216k²))|X0|`. -/
theorem mem_bad492 {k N : ℕ} [NeZero N] {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) {x : ZMod N} :
    x ∈ bad491 (k := k) X0 (W0of X0) γ0 ↔
      x ∈ X0 ∧ (rowCount489 X0 (W0of X0) x : ℝ) <
        γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by
  classical
  have hnR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hpos : (0 : ℝ) < (X0.card : ℝ) * γ0 := mul_pos hnR hγ0
  simp only [bad491, Finset.mem_filter, rowMeanZ491, not_le]
  constructor
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, ?_⟩
    rw [div_lt_iff₀ hpos] at hlt
    have e : (1 - 1 / (9216 * (k : ℝ) ^ 2)) * ((X0.card : ℝ) * γ0) =
        γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by ring
    rwa [e] at hlt
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, ?_⟩
    rw [div_lt_iff₀ hpos]
    have e : (1 - 1 / (9216 * (k : ℝ) ^ 2)) * ((X0.card : ℝ) * γ0) =
        γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by ring
    rwa [e]

/-- Row count as a sum of indicators (per row). -/
theorem rowCount_eq_sum492 {N : ℕ} (X0 : Finset (ZMod N)) (x : ZMod N) :
    (rowCount489 X0 (W0of X0) x : ℝ) =
      ∑ y ∈ X0, (if x + y ∈ W0of X0 then (1 : ℝ) else 0) := by
  classical
  unfold rowCount489
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ∈ W0of X0 <;> simp [h]

/-- **Bad-pair lower bound**: bad rows have too few good pairs, so the
number of pairs `(x,y) ∈ Bad×X0` with `x+y ∉ 2X0` is at least
`|Bad||X0|(1 - γ0(1-1/(9216k²)))` (with `γ0 ≤ 1` this is
`≥ |Bad||X0|(1-γ0)`). -/
theorem bad_pairs_lower492 {k N : ℕ} [NeZero N] {X0 : Finset (ZMod N)}
    {γ0 : ℝ} (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) :
    ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) * (X0.card : ℝ) *
        (1 - γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2))) ≤
      ((badPairs492 (k := k) X0 γ0).card : ℝ) := by
  classical
  set Bad : Finset (ZMod N) := bad491 (k := k) X0 (W0of X0) γ0 with hBaddef
  set W0 : Finset (ZMod N) := W0of X0 with hWdef
  have hpair : ∀ x y : ZMod N,
      (if x + y ∈ W0 then (1 : ℝ) else 0) +
        (if x + y ∉ W0 then (1 : ℝ) else 0) = 1 := by
    intro x y
    by_cases h : x + y ∈ W0 <;> simp [h]
  have htot : (∑ x ∈ Bad, ∑ y ∈ X0, (if x + y ∈ W0 then (1 : ℝ) else 0)) +
        (∑ x ∈ Bad, ∑ y ∈ X0, (if x + y ∉ W0 then (1 : ℝ) else 0)) =
      (Bad.card : ℝ) * (X0.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ Bad, (∑ y ∈ X0, (if x + y ∈ W0 then (1 : ℝ) else 0)) +
        (∑ y ∈ X0, (if x + y ∉ W0 then (1 : ℝ) else 0)) = (X0.card : ℝ) := by
      intro x _
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun y _ => hpair x y)]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hgood : (∑ x ∈ Bad, ∑ y ∈ X0, (if x + y ∈ W0 then (1 : ℝ) else 0)) =
      ∑ x ∈ Bad, (rowCount489 X0 W0 x : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => (rowCount_eq_sum492 X0 x).symm
  have hsumle : (∑ x ∈ Bad, (rowCount489 X0 W0 x : ℝ)) ≤
      (Bad.card : ℝ) * (γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ)) := by
    have hterm : ∀ x ∈ Bad, (rowCount489 X0 W0 x : ℝ) ≤
        γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by
      intro x hx
      exact ((mem_bad492 hX0 hγ0).mp hx).2.le
    calc (∑ x ∈ Bad, (rowCount489 X0 W0 x : ℝ))
        ≤ ∑ _x ∈ Bad, γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (Bad.card : ℝ) *
            (γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hQeq : ((badPairs492 (k := k) X0 γ0).card : ℝ) =
      ∑ x ∈ Bad, ∑ y ∈ X0, (if x + y ∉ W0 then (1 : ℝ) else 0) := by
    rw [badPairs492, Finset.card_filter]
    push_cast
    rw [Finset.sum_product]
  have he : (Bad.card : ℝ) * (X0.card : ℝ) *
        (1 - γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2))) =
      (Bad.card : ℝ) * (X0.card : ℝ) -
        (Bad.card : ℝ) *
          (γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ)) := by ring
  rw [he, hQeq]
  linarith [htot, hgood ▸ hsumle]

/-- **Distinct bad midpoints**: each bad midpoint has at most `|Bad|`
preimages in `badPairs492` (the first coordinate determines the pair),
so `|badPairs| ≤ |badMidpoints| · |Bad|`. -/
theorem bad_pairs_le_midpoints_mul492 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} :
    (badPairs492 (k := k) X0 γ0).card ≤
      (badMidpoints492 (k := k) hNodd X0 γ0).card *
        (bad491 (k := k) X0 (W0of X0) γ0).card := by
  classical
  set Bad : Finset (ZMod N) := bad491 (k := k) X0 (W0of X0) γ0 with hBaddef
  set Q : Finset (ZMod N × ZMod N) := badPairs492 (k := k) X0 γ0 with hQdef
  set M : Finset (ZMod N) := badMidpoints492 (k := k) hNodd X0 γ0 with hMdef
  have hfiber : ∀ z ∈ M, (Q.filter (fun p => midZ490 hNodd p.1 p.2 = z)).card ≤
      Bad.card := by
    intro z _
    refine Finset.card_le_card_of_injOn (fun p : ZMod N × ZMod N => p.1) ?_ ?_
    · intro p hp
      have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
      rw [hQdef, badPairs492, Finset.mem_filter, Finset.mem_product] at hpQ
      exact hpQ.1.1
    · intro p hp q hq hpq
      have hpz : midZ490 hNodd p.1 p.2 = z := (Finset.mem_filter.mp hp).2
      have hqz : midZ490 hNodd q.1 q.2 = z := (Finset.mem_filter.mp hq).2
      have hpp := midZ490_add_self hNodd p.1 p.2
      have hqq := midZ490_add_self hNodd q.1 q.2
      have hsum : p.1 + p.2 = q.1 + q.2 := by
        rw [← hpp, ← hqq, hpz, hqz]
      have hpq1 : p.1 = q.1 := hpq
      rw [hpq1] at hsum
      exact Prod.ext hpq1 (add_left_cancel_iff.mp hsum)
  have hsum : Q.card =
      ∑ z ∈ M, (Q.filter (fun p => midZ490 hNodd p.1 p.2 = z)).card :=
    Finset.card_eq_sum_card_fiberwise (s := Q) (t := M)
      (f := fun p : ZMod N × ZMod N => midZ490 hNodd p.1 p.2)
      (fun p hp => by
        rw [hMdef, badMidpoints492, ← hQdef]
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  rw [hsum]
  refine le_trans (Finset.sum_le_sum hfiber) ?_
  simp [Finset.sum_const, smul_eq_mul]

/-- **Bad midpoints lower bound** (combined): 
`|Bad||X0|(1-γ0(1-1/(9216k²))) ≤ |badMidpoints|·|Bad|`. -/
theorem bad_midpoints_lower492 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) :
    ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) * (X0.card : ℝ) *
        (1 - γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2))) ≤
      ((badMidpoints492 (k := k) hNodd X0 γ0).card : ℝ) *
        ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) := by
  have h1 := bad_pairs_lower492 (k := k) hX0 hγ0
  have h2 := bad_pairs_le_midpoints_mul492 (k := k) hNodd (X0 := X0) (γ0 := γ0)
  have h2R : ((badPairs492 (k := k) X0 γ0).card : ℝ) ≤
      ((badMidpoints492 (k := k) hNodd X0 γ0).card : ℝ) *
        ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) := by
    exact_mod_cast h2
  linarith

/-! ## §2. Meshalkin counting (generic), Bohr AP families, density form -/

/-- **Meshalkin counting** (generic additive group): starts in `P0`,
differences in `D`, all AP points land in `P`.  If the holes
`P ∖ A` satisfy `|holes|·L < |P0|`, some AP of length `L` with nonzero
difference lies entirely in `A`.  Proof: bad pairs
`≤ |holes|·L·|D∖{0}|` via the surjection
`(h,j,d) ↦ (h - j•d, d)`; total pairs `|P0|·|D∖{0}|`. -/
theorem exists_AP_avoid492 {G : Type*} [AddCommGroup G] [DecidableEq G]
    {P0 P A D : Finset G} {L : ℕ} (_hL : 0 < L)
    (hAP : ∀ a ∈ P0, ∀ d ∈ D, ∀ j < L, a + j • d ∈ P)
    (_hA : A ⊆ P) (hDne : (D \ {0}).Nonempty)
    (hdense : (P \ A).card * L < P0.card) :
    ∃ a ∈ P0, ∃ d ∈ D, d ≠ 0 ∧ ∀ j < L, a + j • d ∈ A := by
  classical
  set D' : Finset G := D \ {0} with hD'def
  set pairs : Finset (G × G) := P0 ×ˢ D' with hpairsdef
  set badp : Finset (G × G) := pairs.filter
    (fun p => ∃ j < L, p.1 + j • p.2 ∈ P \ A) with hbadpdef
  have hD'pos : 0 < D'.card := Finset.card_pos.mpr hDne
  have hcardbad : badp.card ≤ (P \ A).card * L * D'.card := by
    have hsub : badp ⊆ (((P \ A) ×ˢ Finset.range L) ×ˢ D').image
        (fun t => (t.1.1 - t.1.2 • t.2, t.2)) := by
      intro p hp
      obtain ⟨a, d⟩ := p
      rw [hbadpdef, Finset.mem_filter] at hp
      obtain ⟨hpairs, j, hjL, hjmem⟩ := hp
      rw [hpairsdef, Finset.mem_product] at hpairs
      obtain ⟨haP0, hdD'⟩ := hpairs
      refine Finset.mem_image.mpr ⟨((a + j • d, j), d), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hjmem, Finset.mem_range.mpr hjL⟩, hdD'⟩
      · simp
    calc badp.card ≤ (((P \ A) ×ˢ Finset.range L) ×ˢ D').card :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le)
      _ = (P \ A).card * L * D'.card := by
          simp [Finset.card_product, Finset.card_range, mul_assoc]
  have hlt : badp.card < pairs.card := by
    have hmul : ((P \ A).card * L) * D'.card < P0.card * D'.card :=
      mul_lt_mul_of_pos_right hdense hD'pos
    calc badp.card ≤ (P \ A).card * L * D'.card := hcardbad
      _ = ((P \ A).card * L) * D'.card := by rw [mul_assoc]
      _ < P0.card * D'.card := hmul
      _ = pairs.card := by rw [hpairsdef, Finset.card_product]
  obtain ⟨p, hppairs, hpbad⟩ : ∃ p ∈ pairs, p ∉ badp := by
    by_contra hcon
    push_neg at hcon
    have hle : pairs.card ≤ badp.card := Finset.card_le_card hcon
    exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
  obtain ⟨a, d⟩ := p
  rw [hpairsdef, Finset.mem_product] at hppairs
  obtain ⟨haP0, hdD'⟩ := hppairs
  have hdD : d ∈ D := (Finset.mem_sdiff.mp hdD').1
  have hd0 : d ≠ 0 := by
    have h := (Finset.mem_sdiff.mp hdD').2
    simpa using h
  refine ⟨a, haP0, d, hdD, hd0, fun j hj => ?_⟩
  have hmemP : a + j • d ∈ P := hAP a haP0 d hdD j hj
  have hpairmem : (a, d) ∈ pairs := by
    rw [hpairsdef]
    exact Finset.mem_product.mpr ⟨haP0, hdD'⟩
  have hnotmem : a + j • d ∉ P \ A := by
    intro hmem
    refine hpbad ?_
    rw [hbadpdef, Finset.mem_filter]
    exact ⟨hpairmem, j, hj, hmem⟩
  by_contra hnotA
  exact hnotmem (Finset.mem_sdiff.mpr ⟨hmemP, hnotA⟩)

/-- `j • d` in a Bohr set costs radius `j·ρ` (induction via
`add_mem_bohrSet`). -/
theorem nsmul_mem_bohr492 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {d : G}
    (hd : d ∈ bohrSet Γ ρ) (j : ℕ) :
    j • d ∈ bohrSet Γ ((j : ℝ) * ρ) := by
  induction j with
  | zero => simpa using zero_mem_bohrSet (G := G) (Γ := Γ) (ρ := (0 : ℝ)) le_rfl
  | succ j ih =>
      rw [succ_nsmul]
      have h := add_mem_bohrSet ih hd
      have he : ((j + 1 : ℕ) : ℝ) * ρ = (j : ℝ) * ρ + ρ := by push_cast; ring
      rw [he]
      exact h

/-- **Bohr APs stay in the widened translate**: starts in
`x0 + Bohr(Γ,ρ1)`, differences in `Bohr(Γ,ρ2)`, land in
`x0 + Bohr(Γ,ρbig)` whenever `ρ1 + j·ρ2 ≤ ρbig`. -/
theorem ap_mem_translate_bohr492 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {x0 : ZMod N} {ρ1 ρ2 ρbig : ℝ}
    {a d : ZMod N} {j : ℕ}
    (ha : a ∈ (bohrSet Γ ρ1).image (fun w => x0 + w))
    (hd : d ∈ bohrSet Γ ρ2) (hj : ρ1 + (j : ℝ) * ρ2 ≤ ρbig) :
    a + j • d ∈ (bohrSet Γ ρbig).image (fun w => x0 + w) := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_image.mpr ⟨u + j • d, ?_, by simp [add_assoc]⟩
  exact bohrSet_mono hj (add_mem_bohrSet hu (nsmul_mem_bohr492 hd j))

theorem one_lt_log492 {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) < Real.log (2 * (k : ℝ)) := by
  have h1 : Real.log 4 ≤ Real.log (2 * (k : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2 : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    have h := Real.log_two_gt_d9
    linarith
  linarith

/-- **Density conversion**: holes of density
`≤ 1/(16·kf·log(2kf))` in a nonempty piece satisfy
`holes·(2kf) < |P|` (the Meshalkin hypothesis at `L = 2kf`), `kf ≥ 2`. -/
theorem holes_count_lt492 {k N : ℕ} [NeZero N] {P A : Finset (ZMod N)}
    (hk : 2 ≤ k) (hP : P.Nonempty)
    (hdens : ((P \ A).card : ℝ) ≤
      (P.card : ℝ) / (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))) :
    (P \ A).card * (2 * k) < P.card := by
  have hkR : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 0 < k)
  have hlog := one_lt_log492 hk
  have hlogpos : (0 : ℝ) < Real.log (2 * (k : ℝ)) := by linarith
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hdenpos : (0 : ℝ) < 16 * (k : ℝ) * Real.log (2 * (k : ℝ)) := by positivity
  have hmul := (le_div_iff₀ hdenpos).mp hdens
  have hHnn : (0 : ℝ) ≤ ((P \ A).card : ℝ) := Nat.cast_nonneg _
  have hlt : (((P \ A).card * (2 * k) : ℕ) : ℝ) < (P.card : ℝ) := by
    push_cast
    have hstep : ((P \ A).card : ℝ) * (2 * (k : ℝ)) ≤
        (((P \ A).card : ℝ) * (16 * (k : ℝ) * Real.log (2 * (k : ℝ)))) / 8 := by
      have hle : (2 : ℝ) * (k : ℝ) ≤
          (16 * (k : ℝ) * Real.log (2 * (k : ℝ))) / 8 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
        nlinarith [hkR, hlog]
      have := mul_le_mul_of_nonneg_left hle hHnn
      linarith [this]
    have hstep2 : (((P \ A).card : ℝ) * (16 * (k : ℝ) *
        Real.log (2 * (k : ℝ)))) / 8 ≤ (P.card : ℝ) / 8 := by linarith
    have h8 : (P.card : ℝ) / 8 < (P.card : ℝ) := by linarith
    linarith
  exact_mod_cast hlt

/-! ## §3. ZMod AP ⇒ ℤ AP (Freiman transfer) ⇒ evens contradiction -/

/-- **ZMod AP lifts to a ℤ AP**: points of the ZMod progression lie in
`X''.image f` (`f` an order-2 Freiman iso onto the image, Sub503);
their preimages in `X''` satisfy `yᵢ + yⱼ = 2yₖ` for `i+j = 2k`
(Sub503 `midpoint_iff486`), hence form a `ℤ` progression with common
difference `y₁ - y₀ ≠ 0`. -/
theorem exists_intAP_of_zmodAP492 {N₀ : ℕ} [NeZero N₀] {X'' : Finset ℤ}
    {f : ℤ → ZMod N₀}
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {a d : ZMod N₀} {L : ℕ} (hd : d ≠ 0) (hL2 : 2 ≤ L)
    (hAP : ∀ j < L, a + j • d ∈ X''.image f) :
    ∃ x0 step : ℤ, step ≠ 0 ∧ ∀ j < L, x0 + (j : ℤ) * step ∈ X'' := by
  classical
  have hex : ∀ j : ℕ, ∃ z : ℤ, j < L → z ∈ X'' ∧ f z = a + j • d := by
    intro j
    by_cases hj : j < L
    · obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp (hAP j hj)
      exact ⟨z, fun _ => ⟨hz, hfz⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose y hy using hex
  have hrel : ∀ {i j k : ℕ}, i < L → j < L → k < L → i + j = 2 * k →
      y i + y j = y k + y k := by
    intro i j k hi hj hk hijk
    have hmod : f (y i) + f (y j) = f (y k) + f (y k) := by
      rw [(hy i hi).2, (hy j hj).2, (hy k hk).2]
      have e1 : (a + i • d) + (a + j • d) = (a + a) + (i + j) • d := by
        rw [add_nsmul]; abel
      have e2 : (a + k • d) + (a + k • d) = (a + a) + (2 * k) • d := by
        rw [show (2 * k) = k + k by ring, add_nsmul]; abel
      rw [e1, e2, hijk]
    exact (midpoint_iff486 hf (hy i hi).1 (hy j hj).1 (hy k hk).1).mp hmod
  set step : ℤ := y 1 - y 0 with hstepdef
  have hstepne : step ≠ 0 := by
    intro hstep
    have hy10 : y 1 = y 0 := sub_eq_zero.mp hstep
    have h00 : (0 : ℕ) < L := by omega
    have h11 : (1 : ℕ) < L := hL2
    have hfeq := congrArg f hy10
    rw [(hy 1 h11).2, (hy 0 h00).2] at hfeq
    simp only [one_nsmul, zero_nsmul, add_zero] at hfeq
    exact hd (by simpa using hfeq)
  have hAPy : ∀ j < L, y j = y 0 + (j : ℤ) * step := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      by_cases hj1 : j = 1
      · subst hj1
        rw [hstepdef]
        push_cast
        ring
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        have hj' : j' < L := by omega
        have hj'1 : j' + 1 < L := by omega
        have h1 := ih j' (by omega) hj'
        have h2 := ih (j' + 1) (by omega) hj'1
        have hr := hrel hj' hj (k := j' + 1) (by omega) (by ring)
        rw [h1, h2] at hr
        push_cast at hr ⊢
        linarith
  refine ⟨y 0, step, hstepne, fun j hj => ?_⟩
  have hmem := (hy j hj).1
  rwa [hAPy j hj] at hmem

/-- **No ZMod AP at a produced tuple**: a ZMod AP of length `2kf` in
`X''.image f` with nonzero difference lifts to a `ℤ` AP in `X''`,
contradicting the evens obstruction (Sub518). -/
theorem false_of_zmodAP492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {a d : ZMod N₀} (hd : d ≠ 0)
    (hAP : ∀ j < 2 * kf, a + j • d ∈ X''.image f) : False := by
  have hkf1 : 1 ≤ kf := (Sub518Evens.produced_chain489 hprod).2.2.2.2
  obtain ⟨x0, step, hstep, hpts⟩ :=
    exists_intAP_of_zmodAP492 hf hd (by omega) hAP
  exact Sub518Evens.no_fullAP_produced489 hprod hstep
    (show 2 * kf ≤ (2 * kf - 1) + 2 by omega)
    (fun j hj => hpts j (by omega))

/-! ## §4. Dense pieces: definition, Bohr construction, impossibility -/

/-- **Dense piece datum** (the KM output the direct route needs):
starts `P0`, landing piece `P`, differences `D` with all length-`2kf`
AP points in `P`, a nonzero difference available, and holes
`P ∖ X0` few enough for Meshalkin (`holes·(2kf) < |P0|`). -/
def DensePiece492 {k N : ℕ} [NeZero N] (X0 : Finset (ZMod N)) : Prop :=
  ∃ P0 P D : Finset (ZMod N),
    (∀ a ∈ P0, ∀ d ∈ D, ∀ j < 2 * k, a + j • d ∈ P) ∧
    (D \ {0}).Nonempty ∧
    ((P \ (X0 ∩ P)).card * (2 * k) < P0.card)

/-- Meshalkin on a dense piece: a length-`2kf` AP in `X0` with
nonzero ZMod difference. -/
theorem exists_zmodAP_of_densePiece492 {k N : ℕ} [NeZero N]
    {X0 : Finset (ZMod N)} (hk : 1 ≤ k) (hdense : DensePiece492 (k := k) X0) :
    ∃ a d : ZMod N, d ≠ 0 ∧ ∀ j < 2 * k, a + j • d ∈ X0 := by
  obtain ⟨P0, P, D, hAP, hDne, hcard⟩ := hdense
  obtain ⟨a, _haP0, d, hdD, hd0, hpts⟩ :=
    exists_AP_avoid492 (P0 := P0) (P := P) (A := X0 ∩ P) (D := D) (L := 2 * k)
      (by omega) hAP Finset.inter_subset_right hDne hcard
  exact ⟨a, d, hd0, fun j hj => (Finset.mem_inter.mp (hpts j hj)).1⟩

/-- **Dense pieces are impossible at produced tuples** (Meshalkin +
transfer + evens): hence any KM argument producing one from
`Bad mass ≥ η|X0|` proves kept mass by contradiction. -/
theorem false_of_densePiece492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    (hdense : DensePiece492 (k := kf) (X''.image f)) : False := by
  have hkf1 : 1 ≤ kf := (Sub518Evens.produced_chain489 hprod).2.2.2.2
  obtain ⟨a, d, hd0, hpts⟩ := exists_zmodAP_of_densePiece492 hkf1 hdense
  exact false_of_zmodAP492 hprod hf hd0 hpts

/-- **Bohr dense piece**: translates of Bohr sets supply the AP family
(`ap_mem_translate_bohr492` at radius `ρ1 + (2kf)·ρ2 ≤ ρbig`); the
nonzero-difference and holes hypotheses are the scale inputs. -/
theorem densePiece_of_bohr492 {k N : ℕ} [NeZero N] {X0 : Finset (ZMod N)}
    {Γ : Finset (AddChar (ZMod N) ℂ)} {x0 : ZMod N} {ρ1 ρ2 ρbig : ℝ}
    (hρ2 : 0 ≤ ρ2) (hrad : ρ1 + (2 * (k : ℝ)) * ρ2 ≤ ρbig)
    (hDne : ((bohrSet Γ ρ2) \ {0}).Nonempty)
    (hdense : (((bohrSet Γ ρbig).image (fun w => x0 + w)) \
        (X0 ∩ (bohrSet Γ ρbig).image (fun w => x0 + w))).card * (2 * k) <
      ((bohrSet Γ ρ1).image (fun w => x0 + w)).card) :
    DensePiece492 (k := k) X0 := by
  classical
  refine ⟨(bohrSet Γ ρ1).image (fun w => x0 + w),
    (bohrSet Γ ρbig).image (fun w => x0 + w), bohrSet Γ ρ2, ?_, hDne, hdense⟩
  intro a ha d hd j hj
  refine ap_mem_translate_bohr492 ha hd ?_
  have hjR : (j : ℝ) ≤ 2 * (k : ℝ) := by
    have h : j ≤ 2 * k := by omega
    exact_mod_cast h
  have hmul : (j : ℝ) * ρ2 ≤ (2 * (k : ℝ)) * ρ2 :=
    mul_le_mul_of_nonneg_right hjR hρ2
  linarith

/-! ## §5. KM dichotomy (ℤ-box form, Sub410/Sub412) and kept mass -/

/-- **KM dichotomy, dense-piece branch form** (from Sub410 `iter407`
at the unconditional Sub412 step): for `A0 ⊆ box261 Ns0` of density
`≥ 2^{-d0}` (effective rank `≤ 2`), either the terminal
many-midpoint-triples bound holds for `A0`, or some sub-box piece has
density `≥ 1-ε`, with size loss `2^{-(j·B407·(d0+2)^11)}`, rank growth
`K63_278·(d0+2)⁸` per step, and `j ≤ Cstep265·d0`.  (The ℤ-box piece
carries no map back to `X''`/`X0` — see the header flags.) -/
theorem km_dichotomy492 {r0 : ℕ} {Ns0 : Fin r0 → ℕ} {A0 : Finset (Fin r0 → ℤ)}
    {d0 ε : ℝ} (hd0 : 0 ≤ d0) (hsub0 : A0 ⊆ box261 Ns0)
    (hdens0 : (2 : ℝ) ^ (-d0) ≤ density261 A0 (box261 Ns0))
    (hr0 : ((max 2 r0 : ℕ) : ℝ) ≤ 2) (_hε0 : 0 < ε) (_hε1 : ε < 1) :
    (2 : ℝ) ^ (-(J407 B407 * (d0 + 2) ^ 12)) * (A0.card : ℝ) ^ 2 ≤
        (midCount261 A0 : ℝ)
      ∨ ∃ (j : ℕ) (s : ℕ) (Ms : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
          T ⊆ box261 Ms ∧ 1 - ε ≤ density261 T (box261 Ms) ∧
          (2 : ℝ) ^ (-((j : ℝ) * (B407 * (d0 + 2) ^ 11))) * (A0.card : ℝ) ≤
            (T.card : ℝ) ∧
          ((max 2 s : ℕ) : ℝ) ≤ 2 + (j : ℝ) * (K63_278 : ℝ) * (d0 + 2) ^ 8 ∧
          (midCount261 T : ℝ) ≤ (midCount261 A0 : ℝ) ∧
          (j : ℝ) ≤ Cstep265 * d0 := by
  obtain ⟨j0, hj0⟩ := pow_unbounded_of_one_lt
    ((1 - ε) * (2 : ℝ) ^ d0) (show (1 : ℝ) < 1 + 1 / 1024 by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-d0) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have he : (1 - ε) * (2 : ℝ) ^ d0 * (2 : ℝ) ^ (-d0) = 1 - ε := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, mul_one]
  have hρ : (1 - ε) < (1 + 1 / 1024) ^ j0 * (2 : ℝ) ^ (-d0) := by
    have h := mul_lt_mul_of_pos_right hj0 hpos
    rwa [he] at h
  rcases iter407 B407_nonneg412 hd0 uniformStep412 hsub0 hdens0 hr0 j0 with
    h | h
  · exact Or.inl h
  · obtain ⟨s, Ms, T, hTsub, hdensT, hsize, hrank, hmid, hj⟩ := h
    exact Or.inr ⟨j0, s, Ms, T, hTsub, hρ.le.trans hdensT, hsize, hrank,
      hmid, hj⟩

/-- **KM interface** (isolated, not proved here): bad mass
`≥ η|X0|` yields a dense piece `DensePiece492`.  Over the produced
base this is equivalent to kept mass (§4 tightness); the ℤ-box KM
dichotomy `km_dichotomy492` does not supply it (box piece has no
Freiman map back to `X0`; many-triples branch needs the dyadic
averaging route of the `.md`). -/
def KM492 {k N : ℕ} [NeZero N] (X0 : Finset (ZMod N)) (γ0 : ℝ) : Prop :=
  eta492 k * (X0.card : ℝ) ≤
      ((bad491 (k := k) X0 (W0of X0) γ0).card : ℝ) →
    DensePiece492 (k := k) X0

/-- **Row489 kept mass, direct route**: at a produced tuple with
`X0 = X''.image f`, modulo the KM interface `KM492`, the kept set has
mass `≥ (1 - η)|X0|`, `η = 1/(10000·9216k²)` — the trim budget of
Sub438/Sub529, obtained without the false order-1 row upper bound. -/
theorem kept_mass492_of_KM492 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀} {γ0 : ℝ}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    (hKM : KM492 (k := kf) (X''.image f) γ0) :
    (1 - eta492 kf) * ((X''.image f).card : ℝ) ≤
      ((kept491 (k := kf) (X''.image f) (W0of (X''.image f)) γ0).card : ℝ) := by
  classical
  set X0 : Finset (ZMod N₀) := X''.image f with hX0def
  have hbadlt : ((bad491 (k := kf) X0 (W0of X0) γ0).card : ℝ) <
      eta492 kf * (X0.card : ℝ) := by
    by_contra hcon
    push_neg at hcon
    exact false_of_densePiece492 hprod hf (hKM hcon)
  have hpart : (kept491 (k := kf) X0 (W0of X0) γ0).card +
        (bad491 (k := kf) X0 (W0of X0) γ0).card = X0.card :=
    Finset.card_filter_add_card_filter_not (s := X0)
      (fun x => 1 - 1 / (9216 * (kf : ℝ) ^ 2) ≤
        rowMeanZ491 X0 (W0of X0) γ0 x)
  have hpartR : ((kept491 (k := kf) X0 (W0of X0) γ0).card : ℝ) +
        ((bad491 (k := kf) X0 (W0of X0) γ0).card : ℝ) = (X0.card : ℝ) := by
    exact_mod_cast hpart
  have e : (1 - eta492 kf) * (X0.card : ℝ) =
      (X0.card : ℝ) - eta492 kf * (X0.card : ℝ) := by ring
  rw [e]
  linarith

end

#print axioms Erdos787Analytic.Sub535Dens490km.bad_pairs_lower492
#print axioms Erdos787Analytic.Sub535Dens490km.bad_midpoints_lower492
#print axioms Erdos787Analytic.Sub535Dens490km.exists_AP_avoid492
#print axioms Erdos787Analytic.Sub535Dens490km.holes_count_lt492
#print axioms Erdos787Analytic.Sub535Dens490km.exists_intAP_of_zmodAP492
#print axioms Erdos787Analytic.Sub535Dens490km.false_of_densePiece492
#print axioms Erdos787Analytic.Sub535Dens490km.densePiece_of_bohr492
#print axioms Erdos787Analytic.Sub535Dens490km.km_dichotomy492
#print axioms Erdos787Analytic.Sub535Dens490km.kept_mass492_of_KM492

end Erdos787Analytic.Sub535Dens490km
