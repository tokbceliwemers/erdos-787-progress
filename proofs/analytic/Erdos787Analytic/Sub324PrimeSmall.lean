import Erdos787Analytic.Sub322KmRecord2
import Erdos787Analytic.Sub309PrimeSupply
import Erdos787Analytic.Sub307Prop810

/-!
# Sub270: amended prime supply at small scales (scratch only)

Scratch only: `C:\Temp\opencode\sub270_primesmall.lean` (+ report
`C:\Temp\opencode\sub270_primesmall.md`). No edits outside scratch.
Verify with `lake env lean C:\Temp\opencode\sub270_primesmall.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verbatim field to be discharged (Sub322KmRecord2, lines 249-255)

```
  /-- Prime supply at `ε = 1/512` for every `2 ≤ r` box. ⚠ FALSE at small
  scales (no prime `≤ δNᵢ` when `δNᵢ < 2`); discharger must replace by the
  large-scale form `primeSupply810_at512_large` (Sub313, from Sub309)
  plus a small-box branch in `step269`. Kept here so `step269` compiles;
  the single use site is the `hProp810_v2` call at `r ≥ 2`. -/
  hPrimeSupply269 : ∀ {r : ℕ} {Ns : Fin r → ℕ}, 2 ≤ r →
      PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns
```

Single use site (`step269`, Sub322 line 752-753): the `r ≥ 2` branch calls
`h.hProp810_v2 hr2 hsub (h.hPrimeSupply269 hr2) h.hSmooth269 h.hAlign269`
with the *current* configuration's `Ns` and no lower bound on `δ * Ns i`.

## What is proved here

* `not_hPrimeSupply269_shape`: the verbatim field shape is false
  (`r = 2`, `Ns ≡ 1`, `δ = 1/2048`, interval `[1/4096, 1/2048]` has no prime).
* `exists_primeSupply810_threshold270`: Sub309 large-scale supply, with
  the threshold normalised to `X₀ ≥ 128` (max with 128; monotonicity).
* `hPrimeSupply270_of_309` (the amended field): for that `X₀`, every
  `δ, Ns, A ⊆ box Ns` with all `Ns i > 0` satisfies, coordinatewise,
  `X₀ ≤ δ * Ns i →` an odd prime lies in `[δNs i / 2, δNs i]`, and
  `δ * Ns i < X₀ →` coordinate `i` is slice-fixed in Sub307's sense
  (`exists_slice_ge810`: some slice has `≥ |A| / Ns i` points); and if
  *every* coordinate is large, the full distinct `PrimeSupply810` of
  Sub307/Sub309 holds.
* `exists_simultaneous_sliceFix270` / `exists_smallFixing270`: fixing
  *all* small coordinates at once (Sub307 §3 pigeonhole core, applied to
  the product of the small-coordinate ranges) and collapsing them to
  side `1` loses nothing in density: the projected set has density
  `≥` the original density, is a Freiman-2 image of the slice, and its
  small sides are `1` (contribution factor `1` to the box cardinality).
* `exists_intLength_ge_three_of_ge_six`: the intermediate-scale integer
  length (Sub307 `exists_nat_length810`): for `δN ≥ 6` there is an
  integer `≥ 3` in `[δN/2, δN]`.

## Primality audit of Sub307 `prop810810` (decides composite vs fixing)

In `prop810810` the data `(hp i).1 : Nat.Prime (p i)` and
`(hp i).2.1 : p i ≠ 2` are used at exactly one place: line 1346, to
verify clause (1) `∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2` of `IsNice810`
(Sub294 definition) for the output box `Ns' := p`; clause (2)
`Function.Injective p` is line 1344 (`hpinj`). Everywhere else only the
bounds `δNs i / 2 ≤ p i ≤ δNs i` (`hpbound`, lines 706-708) and
positivity `0 < p i` are used: product bound `∏ p ≥ (δ/2)^r ∏ Ns`
(line 753), `lo810`/`upLen810` positivity (lines 772-806), box-cardinal
positivity (lines 820-821), and the smoothing input is invoked with
bounds only (statement lines 651-654). Hence a composite length ≥ 3
would serve the *averaging core* of `prop810810` unchanged, but the
output would not satisfy `IsNice810` clause (1)/(2) verbatim
(`not_isNice810_of_not_prime` below), and downstream `step269` passes
`IsNice810` clause (1)+(2) into `hB3stage3`, whose statement requires
prime distinct sides. The ZMod-side remark: `ZMod n` is a cyclic
additive group for *every* `n ≥ 1`, and `∏ ZMod (Ns' i)` is cyclic iff
the sides are pairwise coprime (CRT) — distinct primes are sufficient,
not necessary — but none of that relaxes the literal `IsNice810 (1)`
statement. Conclusion: small coordinates must be *fixed/dropped*
(side 1 after slicing), not assigned composite nice sides, unless
`IsNice810`, `hB3stage3` and their dischargers are all re-audited.
See the report for patch instructions.

## Why alternative (2) (invariant `δ * Ns i ≥ X₀` at the use site) fails

`step269` is applied to an arbitrary current configuration `c` with
only `A ⊆ box Ns` and a density hypothesis; neither the initial
configuration nor successors produced inside `step269` carry a lower
bound `δ * Ns i ≥ X₀ ≥ 128`. Successor nice sides are odd primes, hence
`≥ 3`, and `3` already gives `δ * 3 ≤ 3/2048 ≪ 128` at `r = 2`
(`delta269_two_mul_three_lt`, `small_successor_example` below); the
increment-branch and `hNextPack` successor boxes carry no lower bound
at all. So the small branch is genuinely needed.
-/

open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub307Prop810

namespace Erdos787Analytic.Sub324PrimeSmall

/-- The `δ` of the Sub322 field at rank `r`: `(1/512) / (2r)`. -/
noncomputable def delta269 (r : ℕ) : ℝ := (1 / 512) / (2 * (r : ℝ))

/-- An odd prime in the half-interval `[δN/2, δN]` (one coordinate). -/
def OddPrimeInInterval (δ : ℝ) (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ δ * (N : ℝ) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ δ * (N : ℝ)

/-- Coordinate `i` is slice-fixed in `A` in Sub307's §3 sense:
some value `x ∈ [1, Ns i]` whose slice has `≥ |A| / Ns i` points
(the conclusion of `exists_slice_ge810`). -/
def SliceFixedAt {r : ℕ} (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)) (i : Fin r) :
    Prop :=
  ∃ x ∈ Finset.Icc (1 : ℤ) (Ns i : ℤ),
    (A.card : ℝ) / (Ns i : ℝ)
      ≤ ((A.filter (fun a => a i = x)).card : ℝ)

/-- Box sides after fixing the coordinates in `S` to a point: side `1`
on `S`, unchanged off `S`. -/
def fixedSides {r : ℕ} (S : Finset (Fin r)) (Ns : Fin r → ℕ) : Fin r → ℕ :=
  fun i => if i ∈ S then 1 else Ns i

/-- Collapse the coordinates in `S` to `1`, keep the others. -/
def collapseCoord {r : ℕ} (S : Finset (Fin r)) (a : Fin r → ℤ) : Fin r → ℤ :=
  fun i => if i ∈ S then 1 else a i

/-- The `S`-coordinates of `a`, zero elsewhere (the slice label). -/
def sliceValue {r : ℕ} (S : Finset (Fin r)) (a : Fin r → ℤ) : Fin r → ℤ :=
  fun i => if i ∈ S then a i else 0

/-! ## §1. The verbatim field shape is false -/

/-- The Sub322 field shape
`∀ {r} {Ns}, 2 ≤ r → PrimeSupply810 ((1/512)/(2r)) Ns` is false:
at `r = 2`, `Ns ≡ 1` the required prime would lie in `[1/4096, 1/2048]`.
Cf. Sub309 `primeSupply810_false_small` at `δ = 1/40`. -/
theorem not_hPrimeSupply269_shape :
    ¬ ∀ {r : ℕ} {Ns : Fin r → ℕ}, 2 ≤ r →
      PrimeSupply810 ((1 / 512) / (2 * (r : ℝ))) Ns := by
  intro h
  obtain ⟨p, -, hp⟩ := h (r := 2) (Ns := fun _ => 1) (by norm_num)
  set i0 : Fin 2 := ⟨0, by norm_num⟩
  have hprime := (hp i0).1
  have hle := (hp i0).2.2.2
  have h2 : (2 : ℝ) ≤ (p i0 : ℝ) := by exact_mod_cast hprime.two_le
  norm_num at hle
  linarith

/-! ## §2. Large scales: Sub309 supply with normalised threshold -/

/-- Sub309 threshold, normalised: `X₀ ≥ 128` and full distinct
`PrimeSupply810` whenever every `δ * Ns i ≥ X₀`.
(Monotonicity in the threshold over
`Sub309PrimeSupply.exists_primeSupply810_threshold`.) -/
theorem exists_primeSupply810_threshold270 (r : ℕ) :
    ∃ X₀ : ℝ, 128 ≤ X₀ ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ),
      (∀ i, X₀ ≤ δ * (Ns i : ℝ)) → PrimeSupply810 δ Ns := by
  obtain ⟨X₁, hX₁⟩ :=
    Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_threshold r
  refine ⟨max X₁ 128, le_max_right _ _, fun δ Ns h =>
    hX₁ δ Ns fun i => le_trans (le_max_left _ _) (h i)⟩

/-- One-coordinate prime supply at `δN ≥ 4`, via Sub307's Bertrand
lemma `exists_prime810` (distinctness across coordinates is the
Sub309/PNT content; per-coordinate existence is Bertrand). -/
theorem oddPrimeInInterval_of_ge_four {δ : ℝ} {N : ℕ}
    (h : 4 ≤ δ * (N : ℝ)) : OddPrimeInInterval δ N := by
  obtain ⟨p, hp⟩ := exists_prime810 h
  exact ⟨p, hp⟩

/-- Intermediate scale: an integer length `≥ 3` (composite allowed) in
`[δN/2, δN]` when `δN ≥ 6` (Sub307 `exists_nat_length810` + `≥ 3`). -/
theorem exists_intLength_ge_three_of_ge_six {δ : ℝ} {N : ℕ}
    (h : 6 ≤ δ * (N : ℝ)) :
    ∃ n : ℕ, 3 ≤ n ∧ δ * (N : ℝ) / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ δ * (N : ℝ) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_length810 (x := δ * (N : ℝ)) (by linarith)
  refine ⟨n, ?_, h1, h2⟩
  have h3 : (3 : ℝ) ≤ (n : ℝ) :=
    le_trans (show (3 : ℝ) ≤ δ * (N : ℝ) / 2 by linarith) h1
  exact_mod_cast h3

/-! ## §3. The amended field `hPrimeSupply270` -/

/-- Side positivity from a nonempty subset of the box (as in
Sub307 `prop810810`, lines 697-704). -/
theorem Ns_pos_of_nonempty_subset_box {r : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} (hAne : A.Nonempty) (hA : A ⊆ box261 Ns) :
    ∀ i, 0 < Ns i := by
  obtain ⟨a0, ha0⟩ := hAne
  have h := hA ha0
  rw [mem_box261] at h
  intro i
  have hi1 := (h i).1
  have hi2 := (h i).2
  omega

/-- **Amended field `hPrimeSupply270`, proved from Sub309 + Sub307.**
There is a threshold `X₀(r) ≥ 128` such that for every `δ`, every box
sides `Ns`, and every `A ⊆ box261 Ns` with all `Ns i > 0`:

* (large) if `X₀ ≤ δ * Ns i` then an odd prime lies in the interval
  `[δNs i / 2, δNs i]` at coordinate `i`;
* (small) if `δ * Ns i < X₀` then coordinate `i` is slice-fixed in
  Sub307's sense: some slice at `i` has `≥ |A| / Ns i` points
  (`exists_slice_ge810`; slicing works at every scale — smallness is
  the *reason* to slice, not a hypothesis the pigeonhole needs);
* (all-large) if every coordinate is large, the full Sub307
  `PrimeSupply810 δ Ns` holds (distinct odd primes, from Sub309).

This replaces the false `hPrimeSupply269`: the consumer must branch
on the two cases (see report patch instructions for `step269`). -/
theorem hPrimeSupply270_of_309 (r : ℕ) :
    ∃ X₀ : ℝ, 128 ≤ X₀ ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)),
      A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
      (∀ i, X₀ ≤ δ * (Ns i : ℝ) → OddPrimeInInterval δ (Ns i)) ∧
      (∀ i, δ * (Ns i : ℝ) < X₀ → SliceFixedAt Ns A i) ∧
      ((∀ i, X₀ ≤ δ * (Ns i : ℝ)) → PrimeSupply810 δ Ns) := by
  obtain ⟨X₀, h128, hlarge⟩ := exists_primeSupply810_threshold270 r
  refine ⟨X₀, h128, fun δ Ns A hA hN => ⟨?_, ?_, ?_⟩⟩
  · intro i hi
    apply oddPrimeInInterval_of_ge_four
    linarith
  · intro i _
    obtain ⟨x, hx, hle⟩ := exists_slice_ge810 hA hN i
    exact ⟨x, hx, hle⟩
  · intro hall
    exact hlarge δ Ns hall

/-- `hPrimeSupply270` at the Sub322 scale `δ = delta269 r`. -/
theorem hPrimeSupply270_at512 (r : ℕ) :
    ∃ X₀ : ℝ, 128 ≤ X₀ ∧ ∀ (Ns : Fin r → ℕ) (A : Finset (Fin r → ℤ)),
      A ⊆ box261 Ns → (∀ i, 0 < Ns i) →
      (∀ i, X₀ ≤ delta269 r * (Ns i : ℝ) →
        OddPrimeInInterval (delta269 r) (Ns i)) ∧
      (∀ i, delta269 r * (Ns i : ℝ) < X₀ → SliceFixedAt Ns A i) ∧
      ((∀ i, X₀ ≤ delta269 r * (Ns i : ℝ)) →
        PrimeSupply810 (delta269 r) Ns) := by
  obtain ⟨X₀, h128, h⟩ := hPrimeSupply270_of_309 r
  exact ⟨X₀, h128, fun Ns A hA hN => h (delta269 r) Ns A hA hN⟩

/-! ## §4. Simultaneous small-coordinate fixing (density factor 1) -/

/-- **Fixing a set `S` of coordinates simultaneously** (iteration of
Sub307 §3 `exists_slice_ge810` over the product of the `S`-ranges):
some slice of `A` at the `S`-coordinates has
`≥ |A| / ∏_{i∈S} Ns i` points, and collapsing the `S`-coordinates to
`1` gives a Freiman-2 image of the slice inside the box with sides
`fixedSides S Ns` whose density is `≥` the density of `A` in
`box261 Ns`. I.e. fixed coordinates contribute factor `1` to the
density (and drop out of the box cardinality: side `1` there). -/
theorem exists_simultaneous_sliceFix270 {r : ℕ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ box261 Ns) (hN : ∀ i, 0 < Ns i)
    (S : Finset (Fin r)) :
    ∃ (v : Fin r → ℤ) (slice : Finset (Fin r → ℤ)),
      (∀ i, i ∈ S → (1 : ℤ) ≤ v i ∧ v i ≤ (Ns i : ℤ)) ∧
      slice ⊆ A ∧
      (∀ a ∈ slice, ∀ i, i ∈ S → a i = v i) ∧
      (A.card : ℝ) / (∏ i, if i ∈ S then (Ns i : ℝ) else 1)
        ≤ (slice.card : ℝ) ∧
      slice.image (collapseCoord S) ⊆ box261 (fixedSides S Ns) ∧
      density261 A (box261 Ns)
        ≤ density261 (slice.image (collapseCoord S))
            (box261 (fixedSides S Ns)) ∧
      Freiman2Hom261 slice (collapseCoord S) ∧
      Set.InjOn (collapseCoord S) slice ∧
      ((slice.image (collapseCoord S)).card : ℝ) = (slice.card : ℝ) := by
  classical
  set T : Finset (Fin r → ℤ) := Fintype.piFinset
    (fun i => if i ∈ S then Finset.Icc (1 : ℤ) (Ns i : ℤ) else {0}) with hTdef
  have hTne : T.Nonempty := by
    refine ⟨fun i => if i ∈ S then (1 : ℤ) else 0, ?_⟩
    rw [hTdef, Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ S
    · have h1 : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) (Ns i : ℤ) :=
        Finset.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hN i⟩
      simpa [hi] using h1
    · simp [hi]
  have hcardT_nat : T.card = ∏ i, (if i ∈ S then Ns i else 1) := by
    rw [hTdef, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, Int.card_Icc]
    · simp [hi]
  have hcardTR : (T.card : ℝ) = ∏ i, if i ∈ S then (Ns i : ℝ) else 1 := by
    rw [hcardT_nat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin r → ℤ => sliceValue S a) (s := A) (t := T) (by
      intro a ha
      have hab := hA ha
      rw [mem_box261] at hab
      show sliceValue S a ∈ T
      rw [hTdef, Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ S
      · have hval : sliceValue S a i = a i := by simp [sliceValue, hi]
        rw [hval]
        simpa [hi] using Finset.mem_Icc.mpr (hab i)
      · have hval : sliceValue S a i = 0 := by simp [sliceValue, hi]
        rw [hval]
        simpa [hi])
  obtain ⟨v, hvT, hle⟩ := exists_ge_avg810 T hTne
    (fun v => ((A.filter (fun a => sliceValue S a = v)).card : ℝ))
  have hsumr : (∑ x ∈ T,
      ((A.filter (fun a => sliceValue S a = x)).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast hfib.symm
  rw [hsumr, hcardTR] at hle
  set slice : Finset (Fin r → ℤ) :=
    A.filter (fun a => sliceValue S a = v) with hSliceDef
  have hslice_sub : slice ⊆ A := by
    rw [hSliceDef]; exact Finset.filter_subset _ _
  have hslice_fixed : ∀ a ∈ slice, ∀ i, i ∈ S → a i = v i := by
    intro a ha i hi
    rw [hSliceDef] at ha
    have ha2 : sliceValue S a = v := (Finset.mem_filter.mp ha).2
    have h := congrFun ha2 i
    simpa [sliceValue, hi] using h
  have hv_props : ∀ i, i ∈ S → (1 : ℤ) ≤ v i ∧ v i ≤ (Ns i : ℤ) := by
    intro i hi
    rw [hTdef, Fintype.mem_piFinset] at hvT
    have hvi := hvT i
    exact Finset.mem_Icc.mp (by simpa [hi] using hvi)
  have hinj : Set.InjOn (collapseCoord S) slice := by
    intro a ha b hb hab
    have ha' : a ∈ slice := ha
    have hb' : b ∈ slice := hb
    funext i
    by_cases hi : i ∈ S
    · rw [hslice_fixed a ha' i hi, hslice_fixed b hb' i hi]
    · have h := congrFun hab i
      simpa [collapseCoord, hi] using h
  have hfree : Freiman2Hom261 slice (collapseCoord S) := by
    intro x hx y hy u hu z hz hsum
    funext i
    by_cases hi : i ∈ S
    · simp only [Pi.add_apply]
      rw [hslice_fixed x hx i hi, hslice_fixed y hy i hi,
        hslice_fixed u hu i hi, hslice_fixed z hz i hi]
    · have h := congrFun hsum i
      simp only [Pi.add_apply]
      simpa [collapseCoord, hi, Pi.add_apply] using h
  have himg_sub : slice.image (collapseCoord S) ⊆ box261 (fixedSides S Ns) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_box261]
    intro i
    by_cases hi : i ∈ S
    · simp [collapseCoord, fixedSides, hi]
    · have habi := (mem_box261 Ns a).mp (hA (hslice_sub ha)) i
      simpa [collapseCoord, fixedSides, hi] using habi
  have hcardimgR : ((slice.image (collapseCoord S)).card : ℝ)
      = (slice.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn hinj
  have hboxNsR : ((box261 Ns).card : ℝ) = ∏ i, (Ns i : ℝ) := by
    rw [card_box261]; push_cast; rfl
  have hboxFixR : ((box261 (fixedSides S Ns)).card : ℝ)
      = ∏ i, ((fixedSides S Ns i : ℕ) : ℝ) := by
    rw [card_box261]; push_cast; rfl
  have hPfixPos : (0 : ℝ) < ∏ i, ((fixedSides S Ns i : ℕ) : ℝ) := by
    refine Finset.prod_pos fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [fixedSides, hi]
    · have hpos : (0 : ℝ) < (Ns i : ℝ) := by exact_mod_cast hN i
      simpa [fixedSides, hi] using hpos
  have hprod_eq : (∏ i, if i ∈ S then (Ns i : ℝ) else 1)
      * (∏ i, ((fixedSides S Ns i : ℕ) : ℝ)) = ∏ i, (Ns i : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [fixedSides, hi]
  have hdens_ge : density261 A (box261 Ns)
      ≤ density261 (slice.image (collapseCoord S))
          (box261 (fixedSides S Ns)) := by
    unfold density261
    rw [hcardimgR, hboxFixR, hboxNsR]
    have h1 : (A.card : ℝ) / (∏ i, if i ∈ S then (Ns i : ℝ) else 1)
        / (∏ i, ((fixedSides S Ns i : ℕ) : ℝ))
        ≤ (slice.card : ℝ) / (∏ i, ((fixedSides S Ns i : ℕ) : ℝ)) :=
      (div_le_div_iff_of_pos_right hPfixPos).mpr hle
    have h2 : (A.card : ℝ) / (∏ i, if i ∈ S then (Ns i : ℝ) else 1)
        / (∏ i, ((fixedSides S Ns i : ℕ) : ℝ))
        = (A.card : ℝ) / (∏ i, (Ns i : ℝ)) := by
      rw [div_div, hprod_eq]
    rwa [h2] at h1
  exact ⟨v, slice, hv_props, hslice_sub, hslice_fixed, hle, himg_sub,
    hdens_ge, hfree, hinj, hcardimgR⟩

/-- **Small-coordinate fixing at threshold `X₀`** (`S` = the coordinates
with `δ * Ns i < X₀`): the projected box sides are `1` exactly at the
small coordinates and unchanged elsewhere; density does not decrease;
the projection is Freiman-2 and injective on the slice. -/
theorem exists_smallFixing270 {r : ℕ} {δ X₀ : ℝ} {Ns : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ box261 Ns) (hN : ∀ i, 0 < Ns i) :
    ∃ (Ns' : Fin r → ℕ) (A' : Finset (Fin r → ℤ))
      (g : (Fin r → ℤ) → (Fin r → ℤ)) (slice : Finset (Fin r → ℤ)),
      (∀ i, δ * (Ns i : ℝ) < X₀ → Ns' i = 1) ∧
      (∀ i, ¬ δ * (Ns i : ℝ) < X₀ → Ns' i = Ns i) ∧
      slice ⊆ A ∧
      A' ⊆ box261 Ns' ∧
      density261 A (box261 Ns) ≤ density261 A' (box261 Ns') ∧
      Freiman2Hom261 slice g ∧
      Set.InjOn g slice ∧
      (A'.card : ℝ) = (slice.card : ℝ) := by
  classical
  set S : Finset (Fin r) :=
    Finset.univ.filter (fun i => δ * (Ns i : ℝ) < X₀) with hSdef
  have hmem : ∀ i, i ∈ S ↔ δ * (Ns i : ℝ) < X₀ := by
    intro i
    simp [hSdef]
  obtain ⟨v, slice, -, hslice_sub, -, -, himg_sub, hdens, hfree, hinj,
    hcardimg⟩ := exists_simultaneous_sliceFix270 hA hN S
  refine ⟨fixedSides S Ns, slice.image (collapseCoord S), collapseCoord S,
    slice, ?_, ?_, hslice_sub, himg_sub, hdens, hfree, hinj, hcardimg⟩
  · intro i hi
    simp [fixedSides, (hmem i).mpr hi]
  · intro i hi
    have hiS : i ∉ S := fun h => hi ((hmem i).mp h)
    simp [fixedSides, hiS]

/-! ## §5. Composite lengths do not give `IsNice810` (audit obstructions) -/

/-- `4` is not prime: a composite length `≥ 3` in the interval still
fails `IsNice810` clause (1) at that coordinate. -/
theorem not_prime_four : ¬ Nat.Prime 4 := by norm_num

/-- If some output side fails `Prime ∧ ≠ 2`, the configuration is not
`IsNice810` (clause (1), Sub294 definition; cf. Sub307 line 1346). -/
theorem not_isNice810_of_not_prime {r : ℕ} {δ : ℝ} {p : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)} {i : Fin r}
    (hp : ¬ (Nat.Prime (p i) ∧ p i ≠ 2)) : ¬ IsNice810 δ p A :=
  fun h => hp (h.1 i)

/-- If the output sides are not injective, the configuration is not
`IsNice810` (clause (2); cf. Sub307 line 1344). -/
theorem not_isNice810_of_not_injective {r : ℕ} {δ : ℝ} {p : Fin r → ℕ}
    {A : Finset (Fin r → ℤ)}
    (hp : ¬ Function.Injective p) : ¬ IsNice810 δ p A :=
  fun h => hp h.2.1

/-! ## §6. Alternative (2) fails: no large-scale invariant at `step269` -/

/-- At `r = 2` a successor side `3` (the smallest odd prime) gives
`delta269 2 * 3 = 3/2048 < 128 ≤ X₀`: the large-scale hypothesis
`∀ i, X₀ ≤ δ * Ns i` is not available at the `step269` use site. -/
theorem delta269_two_mul_three_lt {X₀ : ℝ} (hX : 128 ≤ X₀) :
    ¬ X₀ ≤ delta269 2 * ((3 : ℕ) : ℝ) := by
  intro h
  have h2 : delta269 2 * ((3 : ℕ) : ℝ) < 128 := by norm_num [delta269]
  linarith

/-- Concrete small configuration: all sides `3` (odd primes, as in a
nice successor box), yet below every normalised threshold `X₀ ≥ 128`. -/
theorem small_successor_example {X₀ : ℝ} (hX : 128 ≤ X₀) :
    ∃ Ns : Fin 2 → ℕ, (∀ i, Ns i = 3) ∧ (∀ i, 0 < Ns i) ∧
      ¬ ∀ i, X₀ ≤ delta269 2 * (Ns i : ℝ) := by
  refine ⟨fun _ => 3, fun _ => rfl, fun _ => by norm_num, fun hall => ?_⟩
  exact delta269_two_mul_three_lt hX (hall ⟨0, by norm_num⟩)

end Erdos787Analytic.Sub324PrimeSmall

-- Inventory checks (exact Mathlib/Sub names used above).
#check @Erdos787Analytic.Sub307Prop810.PrimeSupply810
#check @Erdos787Analytic.Sub307Prop810.exists_slice_ge810
#check @Erdos787Analytic.Sub307Prop810.exists_prime810
#check @Erdos787Analytic.Sub307Prop810.exists_nat_length810
#check @Erdos787Analytic.Sub309PrimeSupply.exists_primeSupply810_threshold
#check @Erdos787Analytic.Sub309PrimeSupply.primeSupply810_false_small
#check @Erdos787Analytic.Sub324PrimeSmall.not_hPrimeSupply269_shape
#check @Erdos787Analytic.Sub324PrimeSmall.exists_primeSupply810_threshold270
#check @Erdos787Analytic.Sub324PrimeSmall.hPrimeSupply270_of_309
#check @Erdos787Analytic.Sub324PrimeSmall.hPrimeSupply270_at512
#check @Erdos787Analytic.Sub324PrimeSmall.exists_smallFixing270
#check @Erdos787Analytic.Sub324PrimeSmall.small_successor_example

#print axioms Erdos787Analytic.Sub324PrimeSmall.hPrimeSupply270_of_309
#print axioms Erdos787Analytic.Sub324PrimeSmall.exists_smallFixing270
