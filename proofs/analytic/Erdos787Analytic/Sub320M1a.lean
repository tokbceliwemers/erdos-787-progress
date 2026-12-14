import Erdos787Analytic.Sub316B3
import Erdos787Analytic.Sub292Km85Dyadic

/-!
# Sub269: M1a bridge -- h85 triple invariance implies the Sub316 pairing hypothesis

Scratch only: `C:\Temp\opencode\sub269_m1a.lean` (+ report
`C:\Temp\opencode\sub269_m1a.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub269_m1a.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Namespace `Erdos787Analytic.Sub320M1a`.

## What is proved

The Sub316 (`Sub316B3`) M1a package `stage3_translate_package268` is
conditional on *pointwise* invariance of `f = subInd262 A2 (1/16)`:
`∀ t ∈ B', ∀ x, |f (x+t) - f x| ≤ e` with `e ≤ 1/128`.  Section 4 below
proves this pointwise form (for `e < 1`) is *equivalent* to exact
invariance of `f` (`subInd_shift_eq_of_abs_le269`), and gives an abstract
counterexample showing approximate invariance of a pair function does
not imply it.  So the pointwise hypothesis cannot be discharged from
h85.  However `Sub316B3.triple_le_of_pairing_inv268` needs only the
*pairing* weakening
`∀ t ∈ B', ⟨densX*densY, f(·+t)⟩ ≤ ⟨densX*densY, f⟩ + e`, and that is
exactly what paper Lemma 8.5 (applied to arbitrary indicator `f`, here
`f = subInd262 A2 εs`) provides.  The bridge proved here:

* (normalisation, §3) `densR259 A = (|G|/|A|) • ind` and
  `densityOfSubset A = (|G|/|A|) • indFun263 A`; hence the density
  triple is `(|G|³/(|A||M||L|)) • F₀^{ind}`.  Also
  `starDens259 A2 = (|G|³/|A2|²) • F₀_{-A2,A2,{0}}`, whose transported
  h85 error is `4ε85·|G|` -- useless at absolute scale (the
  `stage3_core268` triple `(A2,Mm,Ll)` is the wrong triple for `f`).
* (core identity, §2) for *any* `f : G → ℝ` and trigger pair `X Y`,
  `⟨densX*densY, f(·+b)⟩ = ((|G|/|X|)(|G|/|Y|)) • (1_X * 1_Y * (f∘neg))(-b)`
  (`inner_dens_conv_eq_smul_triple269`).  With `f = subInd262 A2 εs`,
  `f ∘ neg` is the indicator of `-F`, `F = {starDens259 A2 ≤ 1+εs}` the
  sublevel finset.  The h85 invariance clause of
  `Sub292Km85Dyadic.exists_km85_budget_fixed263` /
  `Sub298CrootSisask.exists_km85_of_ss51_output264` at the triple
  `(X, Y, -F)` (applied at `x = -b`, `t = b`) therefore transports to
  pairing invariance of `subInd` with error `4ε85`: the scalar
  `(|G|²/(|X||Y|))` cancels `(|X|/|G|)(|Y|/|G|)` exactly
  (`abs_inner_subInd_shift_sub_le269`).
* (package discharge, §2) feeding this into
  `Sub316B3.triple_le_of_pairing_inv268` +
  `Sub316B3.exists_translate_inner_le268` gives
  `stage3_translate_of_h85`: trigger `≤ δ0` + h85 clause for
  `(X,Y,-F)` + `P ⊆ B'` ⟹ a translate `P'` of `P` with
  `⟨densP', subInd A2 εs⟩ ≤ δ0 + 4ε85`.  At the B3 values
  (`εs = (1/4)/4 = 1/16`, `δ0 = 1/128`, `ε85 ≤ 1/512`) the target
  `1/64` follows (`stage3_translate_of_h85_16`).

## Corrections to the assignment premise (proved in §4)

* In-tree `subInd262 A ε = 𝟙{starDens259 A ≤ 1+ε}` is a *sublevel*
  indicator (Sub288Km8:89), not a superlevel indicator
  `𝟙{F₀ ≥ τ}` with `τ = 1/16`.  The suggested Markov bound
  `subInd ≤ F₀/τ` is false for it: concrete counterexample on
  `ZMod 2`, `A = {0}` (`subInd_not_le_star_div_counterexample269`).
  The correct Markov inequality is for the complement:
  `(1+ε)(1 - subInd) ≤ starDens` (Sub288's own extraction step).
* Route via invariance of the pair function `Φ = starDens A2` plus a
  threshold sandwich works only modulo the boundary-strip pairing
  `⟨W, 𝟙{τ < Φ ≤ τ+δ}⟩` (`inner_sublevel_shift_le269`); no in-tree
  anti-concentration bounds this strip, and the transported `δ` from
  the `(-A2,A2,{0})` triple is `4ε85|G|` anyway (§3).

## Remaining upstream input (not part of the bridge)

Obtaining the h85 clause at `(X,Y,-F)` with `ε85 ≤ 1/512`, `B' ⊆ B`
containing the Prop. 7.7 progression `P`, with B3-uniform
`rbound/sbound`, is the `Ss51Output264`/`hB1ss51` input (Sub298) at
that triple -- see report.  `#check` evidence for the exact upstream
statement shapes is at the end of this file.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub298CrootSisask

namespace Erdos787Analytic.Sub320M1a

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Real indicator, sublevel finset, basic normalisations -/

/-- Real 0/1 indicator of a finset (real companion of `indFun263`). -/
noncomputable def indR269 (A : Finset G) : G → ℝ :=
  fun x => if x ∈ A then (1 : ℝ) else 0

theorem indR269_apply_mem {A : Finset G} {x : G} (hx : x ∈ A) : indR269 A x = 1 := by
  simp [indR269, hx]

theorem indR269_apply_not_mem {A : Finset G} {x : G} (hx : x ∉ A) : indR269 A x = 0 := by
  simp [indR269, hx]

/-- The sublevel finset `F = {x | starDens259 A x ≤ 1 + ε}` whose
indicator is `subInd262 A ε`. -/
noncomputable def sublevelFinset269 (A : Finset G) (ε : ℝ) : Finset G :=
  Finset.univ.filter (fun x => starDens259 A x ≤ 1 + ε)

/-- `-F`, the negated sublevel finset: the third set of the h85 triple
`(X, Y, -F)` in the bridge. -/
noncomputable def negSublevel269 (A : Finset G) (ε : ℝ) : Finset G :=
  (sublevelFinset269 A ε).image (fun x => -x)

theorem mem_sublevelFinset269 {A : Finset G} {ε : ℝ} {x : G} :
    x ∈ sublevelFinset269 A ε ↔ starDens259 A x ≤ 1 + ε := by
  simp [sublevelFinset269]

theorem mem_negSublevel269 {A : Finset G} {ε : ℝ} {y : G} :
    y ∈ negSublevel269 A ε ↔ starDens259 A (-y) ≤ 1 + ε := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hy
    rw [mem_sublevelFinset269] at hx
    have hxy : x = -y := by
      have h := congrArg Neg.neg hxeq
      simpa using h
    rwa [hxy] at hx
  · intro hy
    refine Finset.mem_image.mpr ⟨-y, ?_, by simp⟩
    rw [mem_sublevelFinset269]
    simpa using hy

theorem card_negSublevel269 (A : Finset G) (ε : ℝ) :
    (negSublevel269 A ε).card = (sublevelFinset269 A ε).card := by
  unfold negSublevel269
  apply Finset.card_image_of_injective
  intro a b hab
  have h := congrArg Neg.neg hab
  simpa using h

/-- `castFun260 (indR269 A) = indFun263 A`: `indFun263` is the 0/1
indicator, with no `|G|⁻¹` factor. -/
theorem indR269_cast (A : Finset G) : castFun260 (indR269 A) = indFun263 A := by
  funext x
  unfold castFun260 indR269 indFun263
  split_ifs <;> simp

/-- Density normalisation: `densR259 A = (|G|/|A|) • indR269 A`
pointwise (KM density `1_A/δ`, `δ = |A|/|G|`, `𝔼 densR = 1`). -/
theorem densR259_eq_smul_indR269 (A : Finset G) (x : G) :
    densR259 A x = ((Fintype.card G : ℝ) / (A.card : ℝ)) * indR269 A x := by
  unfold densR259 indR269
  split_ifs <;> simp

theorem densR259_eq_smul_indR269_fun (A : Finset G) :
    densR259 A = fun x => ((Fintype.card G : ℝ) / (A.card : ℝ)) * indR269 A x :=
  funext (densR259_eq_smul_indR269 A)

/-- Complex density normalisation: `densityOfSubset A =
(|G|/|A|) • indFun263 A` (same scalar, complex cast). -/
theorem densityOfSubset_eq_smul_indFun269 (A : Finset G) (x : G) :
    densityOfSubset A x
      = ((Fintype.card G : ℂ) / (A.card : ℂ)) * indFun263 A x := by
  unfold densityOfSubset indFun263
  split_ifs <;> simp

/-- `subInd262 A ε` is the indicator of the sublevel finset. -/
theorem subInd262_eq_indR269_sublevel (A : Finset G) (ε : ℝ) (x : G) :
    subInd262 A ε x = indR269 (sublevelFinset269 A ε) x := by
  unfold subInd262 indR269
  by_cases hx : starDens259 A x ≤ 1 + ε
  · rw [if_pos hx, if_pos (by rw [mem_sublevelFinset269]; exact hx)]
  · rw [if_neg hx, if_neg (by rw [mem_sublevelFinset269]; exact hx)]

/-- `indR269 (-F) = subInd262 A ε ∘ neg`: the third indicator function
of the bridge triple, as a real function. -/
theorem indR269_negSublevel_eq (A : Finset G) (ε : ℝ) :
    indR269 (negSublevel269 A ε) = fun z => subInd262 A ε (-z) := by
  funext z
  unfold subInd262
  by_cases hz : starDens259 A (-z) ≤ 1 + ε
  · rw [indR269_apply_mem (by rw [mem_negSublevel269]; exact hz), if_pos hz]
  · rw [indR269_apply_not_mem (by rw [mem_negSublevel269]; exact hz), if_neg hz]

theorem subInd262_zero_or_one269 (A : Finset G) (ε : ℝ) (x : G) :
    subInd262 A ε x = 0 ∨ subInd262 A ε x = 1 := by
  unfold subInd262
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## §1. Convolution scaling and the core pairing identity -/

/-- `convR260` is bilinear for pointwise scalars. -/
theorem convR260_smul269 {c d : ℝ} {f g : G → ℝ} (x : G) :
    convR260 (fun y => c * f y) (fun y => d * g y) x
      = (c * d) * convR260 f g x := by
  classical
  have hsum : (∑ y, (c * f y) * (d * g (x - y)))
      = (c * d) * (∑ y, f y * g (x - y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  unfold convR260 expectReal259
  rw [hsum]
  ring

/-- Function form of `convR260_smul269`. -/
theorem convR260_smul269_fun {c d : ℝ} {f g : G → ℝ} :
    convR260 (fun y => c * f y) (fun y => d * g y)
      = fun x => (c * d) * convR260 f g x :=
  funext fun x => convR260_smul269 x

/-- Density pair normalisation: `densX * densY = (|G|/|X|)(|G|/|Y|) •
(indX * indY)` in expectation convolution. -/
theorem convR260_dens_pair_eq269 (X Y : Finset G) (x : G) :
    convR260 (densR259 X) (densR259 Y) x
      = (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * convR260 (indR269 X) (indR269 Y) x := by
  rw [densR259_eq_smul_indR269_fun, densR259_eq_smul_indR269_fun]
  exact convR260_smul269 x

theorem innerExp269_smul_left {W f : G → ℝ} (c : ℝ) :
    innerExp259 (fun x => c * W x) f = c * innerExp259 W f := by
  classical
  have hsum : (∑ x, (c * W x) * f x) = c * (∑ x, W x * f x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  unfold innerExp259 expectReal259
  rw [hsum]
  ring

/-- Triple value at `-b` is the pairing of the indicator pair
convolution against `f(b + ·)` (definition of `convR260` plus
`-((-b) - t) = b + t`). -/
theorem triple_arg_neg_eq_inner269 {X Y : Finset G} (f : G → ℝ) (b : G) :
    convR260 (convR260 (indR269 X) (indR269 Y)) (fun z => f (-z)) (-b)
      = innerExp259 (convR260 (indR269 X) (indR269 Y)) (fun x => f (x + b)) := by
  classical
  unfold convR260 innerExp259 expectReal259
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  dsimp only
  have harg : -((-b) - t) = t + b := by abel
  rw [harg, add_comm t b]

/-- **Core identity** (paper Lem 8.5 normalisation): for any real
`f`, any finsets `X Y`, any shift `b`,
`⟨densX*densY, f(·+b)⟩ = ((|G|/|X|)(|G|/|Y|)) • (1_X * 1_Y * (f∘neg))(-b)`
in expectation convolution.  No nonemptiness is needed for the
identity itself (both sides are `0` if a card is `0` in the
`densR259` convention only after the scaling rewrite; the proof is
pure scaling + definition unfolding). -/
theorem inner_dens_conv_eq_smul_triple269 {X Y : Finset G} (f : G → ℝ) (b : G) :
    innerExp259 (convR260 (densR259 X) (densR259 Y)) (fun x => f (x + b))
      = (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * convR260 (convR260 (indR269 X) (indR269 Y)) (fun z => f (-z)) (-b) := by
  classical
  have hfun : (convR260 (densR259 X) (densR259 Y))
      = fun x => (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * convR260 (indR269 X) (indR269 Y) x :=
    funext (convR260_dens_pair_eq269 X Y)
  rw [hfun, innerExp269_smul_left, triple_arg_neg_eq_inner269]

/-- Specialisation to `f = subInd262 A ε`: the third real indicator
function is `indR269 (negSublevel269 A ε)`. -/
theorem inner_subInd_eq_smul_realTriple269 {X Y A : Finset G} (ε : ℝ) (b : G) :
    innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => subInd262 A ε (x + b))
      = (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * convR260 (convR260 (indR269 X) (indR269 Y))
            (indR269 (negSublevel269 A ε)) (-b) := by
  rw [inner_dens_conv_eq_smul_triple269, indR269_negSublevel_eq]

/-- Complex cast of the indicator triple: `F₀` of Sub292 is the cast
of the real indicator triple (all three factors are casts). -/
theorem triple269_cast {X Y L : Finset G} (z : G) :
    convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 L) z
      = ((convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 L) z : ℝ) : ℂ) := by
  classical
  calc convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 L) z
      = convExp (convExp (castFun260 (indR269 X)) (castFun260 (indR269 Y)))
          (castFun260 (indR269 L)) z := by
        rw [← indR269_cast X, ← indR269_cast Y, ← indR269_cast L]
    _ = convExp (castFun260 (convR260 (indR269 X) (indR269 Y)))
          (castFun260 (indR269 L)) z := by
        rw [← castFun260_convR260]
    _ = ((convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 L) z : ℝ) : ℂ) :=
        (congrFun (castFun260_convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 L)) z).symm

theorem norm_ofReal269 (a : ℝ) : ‖((a : ℝ) : ℂ)‖ = |a| := by
  simp

/-- The normalisation scalar is nonnegative. -/
theorem smul_scalar_nonneg269 (X Y : Finset G) :
    0 ≤ ((Fintype.card G : ℝ) / (X.card : ℝ))
      * ((Fintype.card G : ℝ) / (Y.card : ℝ)) := by positivity

/-- **Scalar cancellation**: the density-pair scalar times the h85
right-hand side `4ε85·(|X|/|G|)(|Y|/|G|)` is exactly `4ε85`. -/
theorem smul_scalar_mul_h85_rhs269 {X Y : Finset G} (hX : X.Nonempty)
    (hY : Y.Nonempty) (ε85 : ℝ) :
    (((Fintype.card G : ℝ) / (X.card : ℝ))
        * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
      * (4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
          * ((Y.card : ℝ) / (Fintype.card G : ℝ))))
      = 4 * ε85 := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259
  have hX0 : (X.card : ℝ) ≠ 0 := cardA_ne259 hX
  have hY0 : (Y.card : ℝ) ≠ 0 := cardA_ne259 hY
  field_simp

/-- **Pairing transport (M1a bridge core)**: if the h85 invariance
clause holds for the triple `(X, Y, -F)`, `F = {starDens A ≤ 1+εs}`,
at scale `ε85`, on a finset `B'`, then for every `b ∈ B'` the
`subInd` pairing against `densX*densY` moves by at most `4ε85`:
`|⟨X*Y, subInd(·+b)⟩ - ⟨X*Y, subInd⟩| ≤ 4ε85`.  The h85 clause is
invoked at `x = -b`, `t = b`, so no symmetry of `B'` is needed.  This
is the exact hypothesis of `Sub316B3.triple_le_of_pairing_inv268`. -/
theorem abs_inner_subInd_shift_sub_le269 {X Y B' A : Finset G} {εs ε85 : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs))
          (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs)) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))))
    {b : G} (hb : b ∈ B') :
    |innerExp259 (convR260 (densR259 X) (densR259 Y)) (fun x => subInd262 A εs (x + b))
      - innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A εs)|
      ≤ 4 * ε85 := by
  classical
  have hidb := inner_subInd_eq_smul_realTriple269 (X := X) (Y := Y) (A := A) εs b
  have hid0 := inner_subInd_eq_smul_realTriple269 (X := X) (Y := Y) (A := A) εs 0
  simp only [neg_zero, add_zero] at hid0
  have hh := hinv b hb (-b)
  simp only [neg_add_cancel] at hh
  rw [norm_sub_rev] at hh
  have hnormeq :
      ‖convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs)) (-b)
        - convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs)) 0‖
      = |convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 (negSublevel269 A εs)) (-b)
        - convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 (negSublevel269 A εs)) 0| := by
    rw [triple269_cast, triple269_cast, ← Complex.ofReal_sub]
    exact norm_ofReal269 _
  rw [hnormeq] at hh
  have hSnn := smul_scalar_nonneg269 X Y
  have hcancel := smul_scalar_mul_h85_rhs269 hX hY ε85
  calc |innerExp259 (convR260 (densR259 X) (densR259 Y)) (fun x => subInd262 A εs (x + b))
        - innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A εs)|
      = (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * |convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 (negSublevel269 A εs)) (-b)
          - convR260 (convR260 (indR269 X) (indR269 Y)) (indR269 (negSublevel269 A εs)) 0| := by
        rw [hidb, hid0, ← mul_sub, abs_mul, abs_of_nonneg hSnn]
    _ ≤ (((Fintype.card G : ℝ) / (X.card : ℝ))
          * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
        * (4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) :=
        mul_le_mul_of_nonneg_left hh hSnn
    _ = 4 * ε85 := hcancel

/-- One-sided pairing form (the `Sub316B3.triple_le_of_pairing_inv268`
hypothesis at `e = 4ε85`). -/
theorem inner_subInd_shift_le_of_h85_269 {X Y B' A : Finset G} {εs ε85 : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs))
          (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs)) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))))
    {b : G} (hb : b ∈ B') :
    innerExp259 (convR260 (densR259 X) (densR259 Y)) (fun x => subInd262 A εs (x + b))
      ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A εs) + 4 * ε85 := by
  have h := abs_inner_subInd_shift_sub_le269 hX hY hinv hb
  have h2 := (abs_le.mp h).2
  linarith

/-- **M1a bridge package**: trigger bound + h85 clause for the triple
`(X, Y, -F)` + `P ⊆ B'` ⟹ a translate `P'` of `P` with
`⟨densP', subInd A εs⟩ ≤ δ0 + 4ε85`.  Same conclusion shape as
`Sub316B3.stage3_translate_package268`, with its pointwise hypothesis
replaced by the (provable, see above) pairing hypothesis via
`Sub316B3.triple_le_of_pairing_inv268`. -/
theorem stage3_translate_of_h85 {P X Y B' A : Finset G} {εs δ0 ε85 : ℝ}
    (hP : P.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hPsub : P ⊆ B')
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A εs) ≤ δ0)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs))
          (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y)) (indFun263 (negSublevel269 A εs)) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) :
    ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') (subInd262 A εs) ≤ δ0 + 4 * ε85 := by
  classical
  have hpair : ∀ t ∈ B',
      innerExp259 (convR260 (densR259 X) (densR259 Y)) (fun x => subInd262 A εs (x + t))
        ≤ innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A εs) + 4 * ε85 :=
    fun t ht => inner_subInd_shift_le_of_h85_269 hX hY hinv ht
  have htriple := Sub316B3.triple_le_of_pairing_inv268 hP hPsub hpair
  have hle : innerExp259 (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y))
        (subInd262 A εs) ≤ δ0 + 4 * ε85 := by linarith [htriple, htrig]
  obtain ⟨t, ht⟩ := Sub316B3.exists_translate_inner_le268 hP hX hY hle
  exact ⟨P.image (fun p => p + t), t, rfl, hP.image _, ht⟩

/-- **B3 constants**: at `εs = 1/16` (i.e. `(1/4)/4` in
`Stage3Input810` at `ε0 = 1/4`), trigger `≤ 1/128` and h85 scale
`ε85 ≤ 1/512` give the Stage3Input810 translate bound `1/64`. -/
theorem stage3_translate_of_h85_16 {P X Y B' A : Finset G} {ε85 : ℝ}
    (hP : P.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hPsub : P ⊆ B')
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y)) (subInd262 A (1 / 16))
      ≤ 1 / 128)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (negSublevel269 A (1 / 16))) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
            (indFun263 (negSublevel269 A (1 / 16))) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))))
    (hε85 : ε85 ≤ 1 / 512) :
    ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') (subInd262 A (1 / 16)) ≤ 1 / 64 := by
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    stage3_translate_of_h85 hP hX hY hPsub htrig hinv
  exact ⟨P', t, hP'eq, hP'ne, le_trans ht (by linarith)⟩

/-! ## §2. Normalisation of the *wrong* triple: star as a scaled singleton triple -/

/-- Density triple vs indicator triple:
`densA*densM*densL = (|G|/|A|)(|G|/|M|)(|G|/|L|) • (1_A*1_M*1_L)`. -/
theorem dens_triple_eq_smul269 {A M L : Finset G} (x : G) :
    convR260 (convR260 (densR259 A) (densR259 M)) (densR259 L) x
      = ((((Fintype.card G : ℝ) / (A.card : ℝ)) * ((Fintype.card G : ℝ) / (M.card : ℝ)))
          * ((Fintype.card G : ℝ) / (L.card : ℝ)))
        * convR260 (convR260 (indR269 A) (indR269 M)) (indR269 L) x := by
  classical
  rw [densR259_eq_smul_indR269_fun, densR259_eq_smul_indR269_fun,
    densR259_eq_smul_indR269_fun, convR260_smul269_fun, convR260_smul269]

/-- Convolution with `1_{ {0} }` is `|G|⁻¹ • id` in expectation
convolution. -/
theorem convR260_indR_singleton_zero269 {h : G → ℝ} (x : G) :
    convR260 h (indR269 {0}) x = ((Fintype.card G : ℝ))⁻¹ * h x := by
  classical
  unfold convR260 expectReal259 indR269
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hnot : x - y ∉ ({0} : Finset G) := by
      simp only [Finset.mem_singleton, sub_eq_zero]
      exact fun hh => hyx hh.symm
    simp [hnot]
  · simp

/-- `indR269 (A.image neg) = indR269 A ∘ neg`. -/
theorem indR269_neg_image (A : Finset G) :
    indR269 (A.image (fun x => -x)) = fun y => indR269 A (-y) := by
  classical
  funext y
  by_cases hy : -y ∈ A
  · rw [indR269_apply_mem hy]
    exact indR269_apply_mem (Finset.mem_image.mpr ⟨-y, hy, by simp⟩)
  · rw [indR269_apply_not_mem hy]
    apply indR269_apply_not_mem
    intro hmem
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
    apply hy
    have hxy : x = -y := by
      have hcc := congrArg Neg.neg hxeq
      simpa using hcc
    rwa [hxy] at hx

/-- Pair function normalisation: `starDens A = (|G|/|A|)² • (1_{-A} * 1_A)`
(expectation convolution). -/
theorem starDens_eq_smul_pair269 (A : Finset G) (x : G) :
    starDens259 A x
      = (((Fintype.card G : ℝ) / (A.card : ℝ)) * ((Fintype.card G : ℝ) / (A.card : ℝ)))
        * convR260 (fun y => indR269 A (-y)) (indR269 A) x := by
  classical
  have hsum : (∑ y, densR259 A (-y) * densR259 A (x - y))
      = (((Fintype.card G : ℝ) / (A.card : ℝ)) * ((Fintype.card G : ℝ) / (A.card : ℝ)))
        * (∑ y, indR269 A (-y) * indR269 A (x - y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [densR259_eq_smul_indR269, densR259_eq_smul_indR269]
    ring
  unfold starDens259 crossCorrR259 convR260 expectReal259
  rw [hsum]
  ring

/-- Hence `starDens A = (|G|³/|A|²) • (1_{-A} * 1_A * 1_{ {0} })`. -/
theorem starDens_eq_smul_triple269 {A : Finset G} (hA : A.Nonempty) (x : G) :
    starDens259 A x
      = (((Fintype.card G : ℝ) ^ 3) / ((A.card : ℝ) ^ 2))
        * convR260 (convR260 (indR269 (A.image (fun x => -x))) (indR269 A))
            (indR269 {0}) x := by
  classical
  rw [starDens_eq_smul_pair269, ← indR269_neg_image, convR260_indR_singleton_zero269]
  have hN : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259
  have hA0 : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  field_simp

/-- Transported h85 error for the pair triple `(-A, A, {0})` is
`4ε85·|G|`: the singleton route to `starDens`-invariance is useless
at the absolute scale `1+ε` (compare the exact cancellation in
`smul_scalar_mul_h85_rhs269` for the correct triple `(X,Y,-F)`). -/
theorem star_triple_bound_scale269 {A : Finset G} (hA : A.Nonempty) (ε85 : ℝ) :
    (((Fintype.card G : ℝ) ^ 3) / ((A.card : ℝ) ^ 2))
      * (4 * ε85 * ((((A.image (fun x => -x)).card : ℝ) / (Fintype.card G : ℝ))
          * ((A.card : ℝ) / (Fintype.card G : ℝ))))
      = 4 * ε85 * (Fintype.card G : ℝ) := by
  classical
  have hcard : (A.image (fun x => -x)).card = A.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    have hcc := congrArg Neg.neg hab
    simpa using hcc
  rw [hcard]
  have hN : (Fintype.card G : ℝ) ≠ 0 := cardG_ne259
  have hA0 : (A.card : ℝ) ≠ 0 := cardA_ne259 hA
  field_simp

/-! ## §3. Markov direction, strip sandwich, pointwise impossibility -/

/-- Abstract superlevel Markov bound (the form suggested in the
assignment): `𝟙{Φ ≥ τ} ≤ Φ/τ` for `Φ ≥ 0`, `τ > 0`.  This is *not*
`subInd262`, which is a sublevel indicator. -/
theorem superlevelInd_le_div269 {Φ : G → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hΦ : ∀ x, 0 ≤ Φ x) (x : G) :
    (if τ ≤ Φ x then (1 : ℝ) else 0) ≤ Φ x / τ := by
  by_cases h : τ ≤ Φ x
  · rw [if_pos h, le_div_iff₀ hτ]
    simpa using h
  · rw [if_neg h]
    exact div_nonneg (hΦ x) hτ.le

/-- Correct Markov inequality for `subInd262` (complement form):
`1 - subInd A ε ≤ starDens A / (1+ε)` for `0 ≤ ε`.  Cf. Sub288's
`(1+ε)(1-subInd) ≤ starDens` inside `inner_star_ge_of_inner_ind_le262`. -/
theorem one_sub_subInd_le_star_div269 {A : Finset G} (hA : A.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (x : G) :
    1 - subInd262 A ε x ≤ starDens259 A x / (1 + ε) := by
  classical
  have hnn := starDens259_nonneg hA x
  have hden : (0 : ℝ) < 1 + ε := by linarith
  unfold subInd262
  by_cases hx : starDens259 A x ≤ 1 + ε
  · rw [if_pos hx]
    simp only [sub_self]
    exact div_nonneg hnn hden.le
  · rw [if_neg hx]
    simp only [sub_zero]
    rw [le_div_iff₀ hden]
    have hgt := lt_of_not_ge hx
    simpa using hgt.le

/-- Concrete counterexample to the superlevel Markov bound for
`subInd262`: on `ZMod 2` with `A = {0}`, at `x = 1`,
`starDens A 1 = 0` but `subInd A (1/16) 1 = 1 > starDens A 1 / (1/16) = 0`. -/
theorem subInd_not_le_star_div_counterexample269 :
    ¬ (subInd262 ({0} : Finset (ZMod 2)) (1 / 16) 1
        ≤ starDens259 ({0} : Finset (ZMod 2)) 1 / (1 / 16)) := by
  classical
  have hstar : starDens259 ({0} : Finset (ZMod 2)) 1 = 0 := by
    have hsum : (∑ y : ZMod 2, densR259 ({0} : Finset (ZMod 2)) (-y)
        * densR259 ({0} : Finset (ZMod 2)) (1 - y)) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y = 0
      · subst hy
        have h1 : (1 : ZMod 2) ∉ ({0} : Finset (ZMod 2)) := by decide
        simp [densR259, h1]
      · have hnot : (-y) ∉ ({0} : Finset (ZMod 2)) := by
          simp only [Finset.mem_singleton]
          intro hh
          exact hy (neg_eq_zero.mp hh)
        have h1 : densR259 ({0} : Finset (ZMod 2)) (-y) = 0 := by
          simp [densR259, hy]
        rw [h1, zero_mul]
    unfold starDens259 crossCorrR259 expectReal259
    rw [hsum]
    simp
  have hsub : subInd262 ({0} : Finset (ZMod 2)) (1 / 16) 1 = 1 := by
    unfold subInd262
    rw [hstar]
    norm_num
  rw [hsub, hstar]
  norm_num

/-- Generic sublevel indicator of a real pair function `Φ`. -/
noncomputable def sublevelInd269 (Φ : G → ℝ) (τ : ℝ) : G → ℝ :=
  fun x => if Φ x ≤ τ then (1 : ℝ) else 0

theorem subInd262_eq_sublevelInd269 (A : Finset G) (ε : ℝ) :
    subInd262 A ε = sublevelInd269 (starDens259 A) (1 + ε) := rfl

/-- Boundary-strip indicator `𝟙{τ < Φ ≤ τ+δ}`. -/
noncomputable def stripInd269 (Φ : G → ℝ) (τ δ : ℝ) : G → ℝ :=
  fun x => if τ < Φ x ∧ Φ x ≤ τ + δ then (1 : ℝ) else 0

/-- Pointwise strip sandwich: approximate invariance of `Φ` moves the
sublevel indicator only inside the strip. -/
theorem sublevelInd_shift_le_strip269 {Φ : G → ℝ} {τ δ : ℝ} {t : G}
    (hδ : ∀ x, |Φ (x + t) - Φ x| ≤ δ) (x : G) :
    sublevelInd269 Φ τ (x + t)
      ≤ sublevelInd269 Φ τ x + stripInd269 Φ τ δ x := by
  classical
  unfold sublevelInd269 stripInd269
  by_cases h1 : Φ (x + t) ≤ τ
  · rw [if_pos h1]
    by_cases h2 : Φ x ≤ τ
    · rw [if_pos h2]
      split_ifs <;> norm_num
    · rw [if_neg h2]
      have hgt : τ < Φ x := lt_of_not_ge h2
      have hle : Φ x ≤ τ + δ := by
        have habs := (abs_le.mp (hδ x)).1
        linarith
      rw [if_pos ⟨hgt, hle⟩]
      norm_num
  · rw [if_neg h1]
    split_ifs <;> norm_num

theorem innerExp269_add {W f g : G → ℝ} :
    innerExp259 W (fun x => f x + g x)
      = innerExp259 W f + innerExp259 W g := by
  classical
  unfold innerExp259 expectReal259
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Pairing strip bound: the exact residual of the pair-function
route.  `⟨W, 𝟙{Φ(·+t) ≤ τ}⟩ ≤ ⟨W, 𝟙{Φ ≤ τ}⟩ + ⟨W, 𝟙{τ < Φ ≤ τ+δ}⟩`. -/
theorem inner_sublevelInd_shift_le_strip269 {W Φ : G → ℝ} {τ δ : ℝ} {t : G}
    (hW : ∀ x, 0 ≤ W x) (hδ : ∀ x, |Φ (x + t) - Φ x| ≤ δ) :
    innerExp259 W (fun x => sublevelInd269 Φ τ (x + t))
      ≤ innerExp259 W (sublevelInd269 Φ τ) + innerExp259 W (stripInd269 Φ τ δ) := by
  rw [← innerExp269_add]
  exact innerExp_mono262 hW (fun x => sublevelInd_shift_le_strip269 hδ x)

/-- Pointwise `subInd` invariance at scale `e < 1` forces *exact*
invariance (values are `0/1`).  Hence the pointwise hypothesis of
`Sub316B3.stage3_translate_package268` at `e = 1/128` cannot be
obtained from approximate invariance of a pair function. -/
theorem subInd_shift_eq_of_abs_le269 {A : Finset G} {ε e : ℝ} (he : e < 1) {t x : G}
    (h : |subInd262 A ε (x + t) - subInd262 A ε x| ≤ e) :
    subInd262 A ε (x + t) = subInd262 A ε x := by
  rcases subInd262_zero_or_one269 A ε (x + t) with h1 | h1 <;>
    rcases subInd262_zero_or_one269 A ε x with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> norm_num at h ⊢ <;> linarith

/-- Abstract counterexample: `δ`-invariance of `Φ` (here `δ = 1/2`)
does not imply exact invariance of its sublevel indicator. -/
theorem approx_sublevel_not_exact269 {t : G} (ht : t ≠ 0) :
    ∃ Φ : G → ℝ, (∀ x, |Φ (x + t) - Φ x| ≤ 1 / 2)
      ∧ sublevelInd269 Φ 0 (0 + t) ≠ sublevelInd269 Φ 0 0 := by
  classical
  refine ⟨fun x => if x = 0 then (0 : ℝ) else 1 / 2, ?_, ?_⟩
  · intro x
    dsimp only
    have hval : ∀ z : G, (if z = 0 then (0 : ℝ) else 1 / 2) = 0
        ∨ (if z = 0 then (0 : ℝ) else 1 / 2) = 1 / 2 := by
      intro z
      by_cases hz : z = 0 <;> simp [hz]
    rcases hval (x + t) with h1 | h1 <;> rcases hval x with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  · unfold sublevelInd269
    simp [ht]

/-- The sublevel finset is nonempty for `0 ≤ ε` (mean of `starDens`
is `1`, threshold `1+ε ≥ 1`): needed to feed `-F` as `L` into h85. -/
theorem sublevelFinset269_nonempty {A : Finset G} (hA : A.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) : (sublevelFinset269 A ε).Nonempty := by
  classical
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hgt : ∀ x : G, 1 + ε < starDens259 A x := by
    intro x
    by_contra hle
    push_neg at hle
    have hx : x ∈ sublevelFinset269 A ε := by
      rw [mem_sublevelFinset269]
      exact hle
    rw [hne] at hx
    simp at hx
  have hsum : (∑ _x : G, (1 + ε)) < ∑ x : G, starDens259 A x :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun x _ => hgt x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hexp := expectReal_starDens259 hA
  unfold expectReal259 at hexp
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h2 := mul_lt_mul_of_pos_left hsum (show (0 : ℝ) < ((Fintype.card G : ℝ))⁻¹ by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] at h2
  linarith [hexp, h2, hε]

theorem negSublevel269_nonempty {A : Finset G} (hA : A.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) : (negSublevel269 A ε).Nonempty := by
  obtain ⟨x, hx⟩ := sublevelFinset269_nonempty hA hε
  exact ⟨-x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-! ## §4. Upstream statement shapes (evidence for the residual input) -/

-- Sub292 `exists_km85_budget_fixed263`: conclusion clause for a triple
-- `(A, M, L)` is exactly the `hinv` hypothesis shape used above with
-- `(A, M, L) := (X, Y, negSublevel269 A εs)` and `B' = bohrSet (Γ₀ ∪ Δ) ρ'`.
#check @Erdos787Analytic.Sub292Km85Dyadic.exists_km85_budget_fixed263
-- Sub298 `exists_km85_of_ss51_output264`: same clause, modulo
-- `Ss51Output264` at that triple (the remaining upstream input).
#check @Erdos787Analytic.Sub298CrootSisask.exists_km85_of_ss51_output264
#check @Erdos787Analytic.Sub298CrootSisask.Ss51Output264
-- The Sub316 conditional discharged above is the pairing form;
-- the pointwise package is `stage3_translate_package268`.
#check @Erdos787Analytic.Sub316B3.triple_le_of_pairing_inv268
#check @Erdos787Analytic.Sub316B3.stage3_translate_package268
#check @Erdos787Analytic.Sub316B3.triple_le_of_pointwise_invariance268

#print axioms Erdos787Analytic.Sub320M1a.inner_dens_conv_eq_smul_triple269
#print axioms Erdos787Analytic.Sub320M1a.abs_inner_subInd_shift_sub_le269
#print axioms Erdos787Analytic.Sub320M1a.stage3_translate_of_h85
#print axioms Erdos787Analytic.Sub320M1a.stage3_translate_of_h85_16
#print axioms Erdos787Analytic.Sub320M1a.starDens_eq_smul_triple269
#print axioms Erdos787Analytic.Sub320M1a.inner_sublevelInd_shift_le_strip269
#print axioms Erdos787Analytic.Sub320M1a.subInd_not_le_star_div_counterexample269

end Erdos787Analytic.Sub320M1a
