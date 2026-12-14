import Erdos787Analytic.Sub399Capstone13
import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub281Km6

/-!
# Sub407: standalone small-coordinate slicing package

Scratch only: `C:\Temp\opencode\sub407_slicing.lean`. No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`.

This isolates the slicing segment of `Sub399Capstone13.hProp810_strong276`
(lines 2089-2157 and 2237-2239): fix all small coordinates simultaneously at
a densest slice and drop them. The segment is generalised in one respect:
Sub399 uses the original rank `r` for both `delta269 r` and
`T271Strong273 r`, whereas here a parameter `R` with `r ≤ R` is used for both,
so that `largeSides407` is literally the `hlarge` hypothesis of
`Sub406Step403.reduced_step` at the original `R` (Sub406Step403 line 144).
Taking `R = r` recovers Sub399's segment verbatim; taking `R = max 2 r`
matches `reduced_step`'s usage.

Exact definitions reused (no reproofs):
* small coordinates: `smallCoords271 (delta269 R) (T271Strong273 R) Ns`,
  i.e. `i` is small iff `delta269 R * (Ns i : ℝ) < T271Strong273 R`
  (`Sub331Prop810V3.mem_smallCoords271`); complement gives
  `T271Strong273 R ≤ delta269 R * Ns i` (`not_mem_smallCoords271`).
* densest slice: `Sub324PrimeSmall.exists_simultaneous_sliceFix270`.
* drop map / reduced sides: `dropCoord271` / `Nsred271` / `largeEquiv271`
  (Sub331), with `freiman_drop271`, `injOn_drop271`, `drop_mem_box271`,
  `prod_split271`, `box_card_cast271`, `midCount_image_eq271`.
* small-side bound: `Sub343D12Uncond.ns_le_of_small_gen274`
  (`delta269 R * Ns i < T` implies `Ns i ≤ 1024 * R * T`) and
  `one_le_1024_mul_T271Strong274`.
-/

open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub324PrimeSmall
open Erdos787Analytic.Sub338PrimeStrong
open Erdos787Analytic.Sub331Prop810V3
open Erdos787Analytic.Sub343D12Uncond

namespace Erdos787Analytic.Sub409Slicing

/-- The small-side product, in Sub399's real `if`-product form:
`P = ∏ i, if i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns
then (Ns i : ℝ) else 1`. -/
noncomputable def P407 {r : ℕ} (R : ℕ) (Ns : Fin r → ℕ) : ℝ :=
  ∏ i, if i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns
    then (Ns i : ℝ) else 1

theorem p407_pos407 {r R : ℕ} {Ns : Fin r → ℕ} (hNpos : ∀ i, 0 < Ns i) :
    (0 : ℝ) < P407 R Ns := by
  unfold P407
  refine Finset.prod_pos fun i _ => ?_
  by_cases hi : i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns
  · rw [if_pos hi]; exact_mod_cast hNpos i
  · rw [if_neg hi]; norm_num

/-- Densest simultaneous slice at the small coordinates
`smallCoords271 (delta269 R) (T271Strong273 R) Ns`: some value `v` is attained
by a section `slice ⊆ A` of size at least `|A| / P407 R Ns`.
Direct restatement of `exists_simultaneous_sliceFix270` (Sub324). -/
theorem slice_exists407 {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hAsub : A ⊆ box261 Ns) (hNpos : ∀ i, 0 < Ns i) :
    ∃ (v : Fin r → ℤ) (slice : Finset (Fin r → ℤ)),
      (∀ i, i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns →
        (1 : ℤ) ≤ v i ∧ v i ≤ (Ns i : ℤ)) ∧
      slice ⊆ A ∧
      (∀ a ∈ slice, ∀ i, i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns →
        a i = v i) ∧
      (A.card : ℝ) / P407 R Ns ≤ (slice.card : ℝ) := by
  obtain ⟨v, slice, hv, hslice_sub, hslice_fixed, hcard_slice, -, -, -, -, -⟩ :=
    exists_simultaneous_sliceFix270 hAsub hNpos
      (smallCoords271 (delta269 R) (T271Strong273 R) Ns)
  exact ⟨v, slice, hv, hslice_sub, hslice_fixed, hcard_slice⟩

/-- Density does not decrease under fixing the small coordinates at a densest
slice and dropping them: `μ ≤ μred`. Adapted from Sub399 lines 2140-2150. -/
theorem density407 {r R : ℕ} {Ns : Fin r → ℕ} {A slice : Finset (Fin r → ℤ)}
    {v : Fin r → ℤ} (hNpos : ∀ i, 0 < Ns i)
    (hslice_fixed : ∀ a ∈ slice, ∀ i,
      i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns → a i = v i)
    (hcard_slice : (A.card : ℝ) / P407 R Ns ≤ (slice.card : ℝ)) :
    density261 A (box261 Ns) ≤
      density261 (slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns))
        (box261 (Nsred271 (delta269 R) (T271Strong273 R) Ns)) := by
  have hinjDrop : Set.InjOn (dropCoord271 (delta269 R) (T271Strong273 R) Ns)
      slice := injOn_drop271 hslice_fixed
  have hcardAredR : (((slice.image
      (dropCoord271 (delta269 R) (T271Strong273 R) Ns)).card : ℝ))
      = (slice.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn hinjDrop
  have hlargepos : (0 : ℝ) <
      ∏ j, (Nsred271 (delta269 R) (T271Strong273 R) Ns j : ℝ) := by
    refine Finset.prod_pos fun j _ => ?_
    show (0 : ℝ) <
      ((Ns ((largeEquiv271 (delta269 R) (T271Strong273 R) Ns j).1) : ℕ) : ℝ)
    exact_mod_cast hNpos _
  unfold density261
  rw [hcardAredR, box_card_cast271 Ns,
    box_card_cast271 (Nsred271 (delta269 R) (T271Strong273 R) Ns),
    prod_split271 (delta269 R) (T271Strong273 R) Ns, ← div_div]
  exact (div_le_div_iff_of_pos_right hlargepos).mpr hcard_slice

/-- Size loss is at most the small product: `|A| ≤ P · |Ared|`.
Adapted from Sub399 lines 2151-2156. -/
theorem card407 {r R : ℕ} {Ns : Fin r → ℕ} {A slice : Finset (Fin r → ℤ)}
    {v : Fin r → ℤ} (hNpos : ∀ i, 0 < Ns i)
    (hslice_fixed : ∀ a ∈ slice, ∀ i,
      i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns → a i = v i)
    (hcard_slice : (A.card : ℝ) / P407 R Ns ≤ (slice.card : ℝ)) :
    (A.card : ℝ) ≤ P407 R Ns *
      ((slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns)).card : ℝ) := by
  have hinjDrop : Set.InjOn (dropCoord271 (delta269 R) (T271Strong273 R) Ns)
      slice := injOn_drop271 hslice_fixed
  have hcardAredR : (((slice.image
      (dropCoord271 (delta269 R) (T271Strong273 R) Ns)).card : ℝ))
      = (slice.card : ℝ) := by
    exact_mod_cast Finset.card_image_of_injOn hinjDrop
  have hPpos : (0 : ℝ) < P407 R Ns := p407_pos407 hNpos
  rw [hcardAredR]
  have h := (div_le_iff₀ hPpos).mp hcard_slice
  calc (A.card : ℝ) ≤ (slice.card : ℝ) * P407 R Ns := h
    _ = P407 R Ns * (slice.card : ℝ) := mul_comm _ _

/-- Midpoint count does not increase: `m(Ared) ≤ m(A)`.
The drop restricted to one section (fixed small coordinates `v`) is additive
(`dropCoord_add271`), Freiman-2 and injective (`freiman_drop271`,
`injOn_drop271`), so `midCount_image_eq271` gives
`m(Ared) = m(slice)` exactly; then monotonicity `midCount261_mono` with
`slice ⊆ A`. This is Sub399 lines 2269-2271 and 2317-2319. -/
theorem midCount407 {r R : ℕ} {Ns : Fin r → ℕ} {A slice : Finset (Fin r → ℤ)}
    {v : Fin r → ℤ}
    (hslice_sub : slice ⊆ A)
    (hslice_fixed : ∀ a ∈ slice, ∀ i,
      i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns → a i = v i) :
    midCount261 (slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns))
      ≤ midCount261 A := by
  have hfreeDrop : Freiman2Hom261 slice
      (dropCoord271 (delta269 R) (T271Strong273 R) Ns) :=
    freiman_drop271 hslice_fixed
  have hinjDrop : Set.InjOn (dropCoord271 (delta269 R) (T271Strong273 R) Ns)
      slice := injOn_drop271 hslice_fixed
  have hmidEq : midCount261 (slice.image
        (dropCoord271 (delta269 R) (T271Strong273 R) Ns))
      = midCount261 slice :=
    midCount_image_eq271 hfreeDrop
      (fun x y => dropCoord_add271 _ _ _ x y) hinjDrop
  rw [hmidEq]
  exact midCount261_mono hslice_sub

/-- Generic small-side bound with the `delta269` rank `R` decoupled from the
index rank `r`. This is `Sub343D12Uncond.ns_le_of_small_gen274` with the proof
unchanged, reproved because that lemma's `{r}` is simultaneously the
`delta269` rank and the domain length `Fin r` (in Sub399 both are the original
rank); here `Ns : Fin r` but `delta269 R`. -/
theorem ns_le_of_small407 {r R : ℕ} {T : ℝ} {Ns : Fin r → ℕ} {i : Fin r}
    (hR : 0 < R) (h : delta269 R * (Ns i : ℝ) < T) :
    (Ns i : ℝ) ≤ 1024 * (R : ℝ) * T := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  unfold delta269 at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (R : ℝ))]
    at h
  nlinarith [h]

/-- Log bound for the small product:
`log₂ P ≤ R · log₂ (1024 * R * T271Strong273 R)`, assuming `r ≤ R`.
Each small factor satisfies `Ns i ≤ 1024 * R * T271Strong273 R` by
`ns_le_of_small407` at rank `R`; factors `1` contribute `0`.
Adapted from Sub399 lines 2112-2139 (there with `R = r`). -/
theorem logP407 {r R : ℕ} {Ns : Fin r → ℕ}
    (hRpos : 0 < R) (hrR : r ≤ R) (hNpos : ∀ i, 0 < Ns i) :
    Real.logb 2 (P407 R Ns) ≤
      (R : ℝ) * Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) := by
  have hT1 : (1 : ℝ) ≤ 1024 * (R : ℝ) * T271Strong273 R :=
    one_le_1024_mul_T271Strong274 hRpos
  have ha0 : 0 ≤ Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) :=
    Real.logb_nonneg (by norm_num) hT1
  have hfacpos : ∀ i, (0 : ℝ) < if i ∈
        smallCoords271 (delta269 R) (T271Strong273 R) Ns
      then (Ns i : ℝ) else 1 := by
    intro i
    by_cases hi : i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns
    · rw [if_pos hi]; exact_mod_cast hNpos i
    · rw [if_neg hi]; norm_num
  have hlogr : Real.logb 2 (P407 R Ns) ≤
      (r : ℝ) * Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) := by
    unfold P407
    rw [logb2_prod_eq271 (fun i _ => (hfacpos i).ne')]
    calc (∑ i, Real.logb 2 (if i ∈
              smallCoords271 (delta269 R) (T271Strong273 R) Ns
            then (Ns i : ℝ) else 1))
        ≤ ∑ _i : Fin r, Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns
          · rw [if_pos hi]
            exact logb2_mono271 (by exact_mod_cast hNpos i)
              (ns_le_of_small407 hRpos (mem_smallCoords271.mp hi))
          · rw [if_neg hi, Real.logb_one]; exact ha0
      _ = (r : ℝ) * Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrR' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
  exact le_trans hlogr (mul_le_mul_of_nonneg_right hrR' ha0)

/-- Surviving sides are large, exactly the `hlarge` hypothesis of
`Sub406Step403.reduced_step` for `Ared` in `box261 (Nsred271 ...)`,
`implicit R` unchanged: `T271Strong273 R ≤ delta269 R * Nsred j` for every
reduced index `j`. Directly `not_mem_smallCoords271` at the large-equivalent
coordinate; cf. Sub399 lines 2237-2239. -/
theorem largeSides407 {r R : ℕ} {Ns : Fin r → ℕ} :
    ∀ j : Fin (Fintype.card
        {i // i ∉ smallCoords271 (delta269 R) (T271Strong273 R) Ns}),
      T271Strong273 R ≤
        delta269 R * (Nsred271 (delta269 R) (T271Strong273 R) Ns j : ℝ) := by
  intro j
  have hiS := (largeEquiv271 (delta269 R) (T271Strong273 R) Ns j).2
  show T271Strong273 R ≤ delta269 R *
    ((Ns ((largeEquiv271 (delta269 R) (T271Strong273 R) Ns j).1) : ℕ) : ℝ)
  exact not_mem_smallCoords271 hiS

/-- Packaged slicing statement: for `A ⊆ box261 Ns` with all sides positive
and `r ≤ R`, `0 < R`, there is a densest small-coordinate section whose drop
`Ared` lies in the reduced box, has density `≥ μ`, satisfies
`|A| ≤ P · |Ared|`, `m(Ared) ≤ m(A)`, `log₂ P ≤ R log₂ (1024 R T271Strong273 R)`,
and whose sides are all `R`-large (ready for `reduced_step` when the reduced
rank is `≥ 2`). -/
theorem slicing407 {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    (hRpos : 0 < R) (hrR : r ≤ R) (hNpos : ∀ i, 0 < Ns i)
    (hAsub : A ⊆ box261 Ns) :
    ∃ (v : Fin r → ℤ) (slice : Finset (Fin r → ℤ)),
      (∀ i, i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns →
        (1 : ℤ) ≤ v i ∧ v i ≤ (Ns i : ℤ)) ∧
      slice ⊆ A ∧
      (∀ a ∈ slice, ∀ i, i ∈ smallCoords271 (delta269 R) (T271Strong273 R) Ns →
        a i = v i) ∧
      (A.card : ℝ) / P407 R Ns ≤ (slice.card : ℝ) ∧
      slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns) ⊆
        box261 (Nsred271 (delta269 R) (T271Strong273 R) Ns) ∧
      density261 A (box261 Ns) ≤
        density261 (slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns))
          (box261 (Nsred271 (delta269 R) (T271Strong273 R) Ns)) ∧
      (A.card : ℝ) ≤ P407 R Ns *
        ((slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns)).card : ℝ) ∧
      midCount261 (slice.image (dropCoord271 (delta269 R) (T271Strong273 R) Ns))
        ≤ midCount261 A ∧
      Real.logb 2 (P407 R Ns) ≤
        (R : ℝ) * Real.logb 2 (1024 * (R : ℝ) * T271Strong273 R) ∧
      (∀ j : Fin (Fintype.card
          {i // i ∉ smallCoords271 (delta269 R) (T271Strong273 R) Ns}),
        T271Strong273 R ≤
          delta269 R * (Nsred271 (delta269 R) (T271Strong273 R) Ns j : ℝ)) := by
  obtain ⟨v, slice, hv, hslice_sub, hslice_fixed, hcard_slice⟩ :=
    slice_exists407 hAsub hNpos
  refine ⟨v, slice, hv, hslice_sub, hslice_fixed, hcard_slice, ?_,
    density407 hNpos hslice_fixed hcard_slice,
    card407 hNpos hslice_fixed hcard_slice,
    midCount407 hslice_sub hslice_fixed,
    logP407 hRpos hrR hNpos, largeSides407⟩
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  exact drop_mem_box271 hAsub (hslice_sub ha)

#print axioms slice_exists407
#print axioms density407
#print axioms card407
#print axioms midCount407
#print axioms logP407
#print axioms largeSides407
#print axioms slicing407

end Erdos787Analytic.Sub409Slicing
