import Erdos787Analytic.Sub361Capstone6
import Erdos787Analytic.Sub334IiivFix
import Erdos787Analytic.Sub329Rank1Fix

/-!
# Sub278 — discharge of `hW270Norm277` (normalised iii-W270), with audit

Scratch only: `C:\Temp\opencode\sub278_w270norm.lean` (+ report
`C:\Temp\opencode\sub278_w270norm.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`; no `lake build`;
no `sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub278_w270norm.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verbatim field and verbatim source definition

Sub361 `KmInputs277.hW270Norm277` (Sub361Capstone6.lean:458-459):

```lean
  hW270Norm277 : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
    W270Span271 (G := G)
```

Sub329 `W270Span271` (Sub329Rank1Fix.lean:382-401), in full: for every
setup `(γ : Fin k → AddChar G ℂ)`, `0 < ρ ≤ 2`,
`IsRegularBohr (univ.image γ) ρ`, `0 < |(univ.image γ)|`,
`S X` nonempty, `X ⊆ bohrSet (univ.image γ) ρ`, active `χ`,
`0 < τ₀ ≤ 1/4`, `τ₀ ≤ ‖relCoeff264 X χ‖`, and the link (ii)
`∃ x0, X = (S ∩ (x0 + B)).image (· - x0)`, one has at **every**
`ρ' ∈ [floor265 Γ ρ τ₀ X, 2·floor265 …]` with
`IsRegularBohr (insert χ Γ) ρ'`:

`(|G|/|B|)·(1 + 1/64) ≤ ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relX ψ‖²‖μ̂_{B'}ψ‖²`
(snoc-span form, **no (iii-Q) hypothesis**).

## Audit (three mismatches with a naive Sub334 application)

1. **Constant / missing (iii-Q).** Sub334 `iiiV270_proved_c0` proves the
   full weighted bound at `c₀ = τ₀²/2`. To read off `c₀ = 1/64` one
   needs `τ₀² ≥ 1/32`. The verbatim W270Span271 hypotheses on `τ₀` are
   only `0 < τ₀ ≤ 1/4`, which do **not** imply it
   (`tau_bounds_not_imply_threshold278` below: `τ₀ = 1/8`).
   The missing hypothesis is (iii-Q), present in the actual
   consumption setups — Sub361 `RelPerStep270.hc1le` (line 271) and
   Sub340 `Rank1RealizePack273.hQ` (line 378, discarded as `_hQ` in
   Sub340 `hRank1High273` because the field does not consume it):
   `(1/32) ≤ (|X|/|S|)·τ₀²/2`. With `|X| ≤ |S|` (from link (ii),
   `card_le_of_link278`), `τ₀²/2 ≥ 1/32`, i.e. `τ₀² ≥ 1/16`
   (`tau_sq_ge_of_hc1le278`) — stronger than the `1/32` threshold.
2. **Sum domain.** The field sums over `spanChars268 (Fin.snoc γ χ)`;
   Sub334 concludes for `weightedSum270` (sum over all characters),
   and `span ≤ full` goes the wrong way. But Sub334's proof actually
   bounds the two disjoint pieces `spanΓ` and the coset `χ + spanΓ`,
   both contained in `span(snoc)`. Hence the *span* form at the same
   `c₀ = τ₀²/2` is provable by closing Sub334's proof with
   `span_add_coset_le_span_snoc278` instead of
   `span_add_coset_le_weighted272` (`span_iiiV270_proved_c0278`).
3. **Radius quantifier: no mismatch.** Both Sub334 and the field
   quantify over **all** regular `ρ' ∈ [floor, 2·floor]` (Sub334 does
   not use the regularity of `B'` for the bound; it is carried to
   match the shape). No weakening lemma is needed; in particular the
   Sub340 consumption, which only needs the bound at the single
   realised `ρ'` (with `hQ` in hand), follows from `dens_gain_of_Q278`.

Sub332's `iiiW270_proved` (single-χ term, `c₀ = τ₀²|B|/(4|G|) −
τ₀²/(10000|Γ|)`, full sum) is **not** used for the discharge: it is the
pre-repair normalisation that Sub334 supersedes via the coset mass.

## Deliverable

`W270Span271Q278` = `W270Span271` verbatim **plus** the (iii-Q)
hypothesis `hc1le` after `hlink`; `hW270Norm277_of_334278`
(alias `hW270Norm277_of_334`) proves
`∀ {G : Type} […], W270Span271Q278 (G := G)` from Sub334.
The verbatim field `hW270Norm277` (without (iii-Q)) is **not**
discharged here: as audited above, the Sub334 constant `τ₀²/2` cannot
be promoted to `1/64` from the field's hypotheses alone. Every
in-tree consumption site that has the setup also has (iii-Q)
(Sub340 `_hQ`; Sub361 `RelPerStep270.hc1le`), and for those sites
`dens_gain_of_Q278` / `hVrel_of_Q278` below are the plug-in forms.
`hW270Norm277_field_type278` records the verbatim field type against
the Sub361 structure.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub332Iiiw
open Erdos787Analytic.Sub334IiivFix
open Erdos787Analytic.Sub329Rank1Fix

namespace Erdos787Analytic.Sub362W270Norm

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Span-closing of Sub334's proof: spanΓ + coset ≤ span(snoc) -/

/-- **SpanΓ-weighted + coset-weighted ≤ span(snoc)-weighted** (the
span form of Sub334 `span_add_coset_le_weighted272`, whose target was
the full `weightedSum270`). Both pieces lie in `span(snoc)`:
`spanΓ ⊆ span(snoc)` (`spanγ_subset_span_snoc270`) and
`coset272 γ χ ⊆ span(snoc)` (`coset_subset_span_snoc272`), and they
are disjoint under activity (`disjoint_coset_span272`). -/
theorem span_add_coset_le_span_snoc278 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {X B' : Finset G} {χ : AddChar G ℂ}
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) +
    (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2) ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
  classical
  have hcos_eq : (∑ θ ∈ spanChars268 γ,
        ‖relCoeff264 X (χ + θ)‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2) =
      ∑ ψ ∈ coset272 γ χ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
    unfold coset272
    exact (Finset.sum_image (s := spanChars268 γ)
      (g := fun θ : AddChar G ℂ => χ + θ)
      (f := fun ψ : AddChar G ℂ => ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2)
      (fun (a : AddChar G ℂ) _ (b : AddChar G ℂ) _ hab =>
        add_left_inj272 hab)).symm
  have hdisj : Disjoint (spanChars268 γ) (coset272 γ χ) :=
    (disjoint_coset_span272 hχact).symm
  have hunion : spanChars268 γ ∪ coset272 γ χ ⊆
      spanChars268 (Fin.snoc γ χ) :=
    Finset.union_subset spanγ_subset_span_snoc270
      coset_subset_span_snoc272
  calc (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) +
        (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2)
      = ∑ ψ ∈ (spanChars268 γ ∪ coset272 γ χ),
          ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
        rw [hcos_eq, Finset.sum_union hdisj]
    _ ≤ ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion
          (fun ψ _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) 2)
            (pow_nonneg (norm_nonneg _) 2))

/-! ## §B. Span form of Sub334 `iiiV270_proved_c0` at `c₀ = τ₀²/2` -/

/-- **Span form of (iii-V) at `c₀ = τ₀²/2`** (Sub334
`iiiV270_proved_c0` with sum domain `span(snoc)` instead of all
characters). Hypotheses are exactly Sub334's (no `S`, no link, no
(iii-Q), no (iii-β): the β-conjunct is derived as in Sub334 via the
full bound). Proof: Sub334's proof verbatim, closed by
`span_add_coset_le_span_snoc278` in place of
`span_add_coset_le_weighted272`. At every regular
`ρ' ∈ [floor, 2·floor]`. -/
theorem span_iiiV270_proved_c0278 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      0 < τ0 ^ 2 / 2 ∧
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 + τ0 ^ 2 / 2) ≤
        ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 ∧
      (X.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
        1 / (1 + τ0 ^ 2 / 2) := by
  classical
  intro ρ' hρ'ge hρ'le hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB
    hρ'ge hρ'le
  have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hb.1.le⟩
  have hfloorb := floor_dilate_bounds271 hρ0 hdpos hτ0pos hτ014 hX hXB hρ'le
  have hSreg := span_weighted_ge_of_regular271 hρ0 hb.1 hdpos hregB
    hfloorb.1 hX hB'ne hXB bohr_insert_subset271
  have hfl := floor265_bounds267 hρ0 hdpos hτ0pos hτ014 hX hXB
  have hρ'8 : ρ' ≤ 1 / 8 := by linarith [hfl.2, hρ'le, hρ2]
  have hm78 : (7 / 8 : ℝ) ≤
      ‖fourierCoeff (densityOfSubset
        (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ :=
    le_trans (by linarith [hρ'8] : (7 / 8 : ℝ) ≤ 1 - ρ')
      (one_sub_le_norm_fourierCoeff_bohr_insert272 hb.1.le)
  have hdilR := dilate_ratio_ge272 hρ0 hb.1 hdpos hregB hfloorb.1
  have hcos_dil := coset_weighted_ge_dilate272 hρ0.le hb.1.le hX hB'ne
    hXB bohr_insert_subset271 hτ0pos.le (by norm_num) hτ0coeff hm78
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hRnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  have hΓnat : 0 < (Finset.univ.image γ).card := by exact_mod_cast hdpos
  have hΓ1 : (1 : ℝ) ≤ ((Finset.univ.image γ).card : ℝ) := by
    exact_mod_cast hΓnat
  have hu_nn : (0 : ℝ) ≤
      100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (div_nonneg hb.1.le hρ0.le)
  have hu_le : 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ) ≤
      τ0 ^ 2 / 10000 := by
    refine le_trans hfloorb.2 ?_
    refine div_le_div_of_nonneg_left (pow_nonneg hτ0pos.le 2)
      (by norm_num) ?_
    have h := mul_le_mul_of_nonneg_left hΓ1 (show (0 : ℝ) ≤ 10000 by norm_num)
    linarith [h]
  have hτsq16 : τ0 ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hτ0pos.le hτ014 2
    norm_num at h
    exact h
  have hcos_ge : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
      (1 - 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ)) *
      (τ0 ^ 2 * (7 / 8) ^ 2) ≤
      ∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) (χ + θ)‖ ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hdilR
      (mul_nonneg (pow_nonneg hτ0pos.le 2) (by norm_num))) hcos_dil
  have hcomb := span_add_coset_le_span_snoc278 hχact
    (X := X) (B' := bohrSet (insert χ (Finset.univ.image γ)) ρ')
  have hfactor := factor_ge272 hRnn hu_nn hu_le
    (pow_nonneg hτ0pos.le 2) hτsq16
  have hexpand : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
      ((1 - 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ)) *
        (1 + 49 * τ0 ^ 2 / 64)) =
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 - 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ)) +
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 - 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ)) *
        (τ0 ^ 2 * (7 / 8) ^ 2) := by ring
  have hW : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
      (1 + τ0 ^ 2 / 2) ≤
      ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 :=
    le_trans hfactor (le_trans (by rw [hexpand]; linarith [hSreg, hcos_ge])
      hcomb)
  have hβ : (X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
      1 / (1 + τ0 ^ 2 / 2) :=
    (iiiV270_proved_c0 hρ0 hρ2 hdpos hregB hX hXB hχact hτ0pos hτ014
      hτ0coeff ρ' hρ'ge hρ'le hreg').2.2
  refine ⟨by have h := pow_pos hτ0pos 2; linarith, hW, hβ⟩

/-! ## §C. Constant audit: (iii-Q) + link ⇒ `τ₀² ≥ 1/16` -/

/-- Link (ii) gives `|X| ≤ |S|`: `X` is an image of a subset of `S`. -/
theorem card_le_of_link278 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    {S X : Finset G}
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0)) :
    X.card ≤ S.card := by
  obtain ⟨x0, hx0⟩ := hlink
  rw [hx0]
  exact le_trans Finset.card_image_le
    (Finset.card_le_card Finset.inter_subset_left)

/-- **(iii-Q) threshold (strong form).** From
`(1/32) ≤ (|X|/|S|)·τ₀²/2` and `|X| ≤ |S|` (with `S` nonempty):
`1/32 ≤ τ₀²/2`, i.e. `τ₀² ≥ 1/16` — in particular `τ₀² ≥ 1/32`, the
threshold at which Sub334's `c₀ = τ₀²/2 ≥ 1/64`. (Assignment's
`τ₀² ≥ (1/16)(|S|/|X|)` is the same inequality before dropping the
ratio `≥ 1`.) -/
theorem tau_sq_ge_of_hc1le278 {S X : Finset G} (hS : S.Nonempty)
    (hXle : (X.card : ℝ) ≤ (S.card : ℝ)) {τ0 : ℝ} (hτ0pos : 0 < τ0)
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2) :
    (1 / 32 : ℝ) ≤ τ0 ^ 2 / 2 ∧ (1 / 16 : ℝ) ≤ τ0 ^ 2 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  have hqle1 : (X.card : ℝ) / (S.card : ℝ) ≤ 1 := by
    rw [div_le_one hSpos]
    exact hXle
  have ht : (0 : ℝ) ≤ τ0 ^ 2 / 2 := by positivity
  have hqt : ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 / 2 =
      ((X.card : ℝ) / (S.card : ℝ)) * (τ0 ^ 2 / 2) := by ring
  have hle : ((X.card : ℝ) / (S.card : ℝ)) * (τ0 ^ 2 / 2) ≤ τ0 ^ 2 / 2 := by
    calc ((X.card : ℝ) / (S.card : ℝ)) * (τ0 ^ 2 / 2)
        ≤ 1 * (τ0 ^ 2 / 2) := mul_le_mul_of_nonneg_right hqle1 ht
      _ = τ0 ^ 2 / 2 := one_mul _
  have h1 : (1 / 32 : ℝ) ≤ τ0 ^ 2 / 2 := by
    rw [hqt] at hc1le
    exact le_trans hc1le hle
  exact ⟨h1, by linarith⟩

/-- The field's `τ₀`-bounds alone (`0 < τ₀ ≤ 1/4`) do **not** imply
the `1/32 ≤ τ₀²` threshold needed to promote Sub334's `c₀ = τ₀²/2`
to `1/64` (`τ₀ = 1/8`): this is why the verbatim field, which omits
(iii-Q), is not discharged by Sub334, and the (iii-Q)-augmented
field below is the correct dischargeable form. -/
theorem tau_bounds_not_imply_threshold278 :
    ¬ ∀ τ0 : ℝ, 0 < τ0 → τ0 ≤ 1 / 4 → (1 / 32 : ℝ) ≤ τ0 ^ 2 := by
  intro hh
  have h := hh (1 / 8) (by norm_num) (by norm_num)
  norm_num at h

/-! ## §D. Per-setup discharge at `c₀ = 1/64` (span form) -/

/-- **Per-setup (iii-W270) at `c₀ = 1/64`, span form, under (iii-Q).**
Hypotheses are exactly Sub329 `W270Span271`'s setup (same order)
**plus** `hc1le` (iii-Q) after `hlink`; conclusion is the field's
conclusion verbatim at every regular `ρ' ∈ [floor, 2·floor]`. -/
theorem w270_span_of_hc1le278 {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
  intro ρ' hge hle hreg'
  have hXleR : (X.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast card_le_of_link278 hlink
  have hτ := (tau_sq_ge_of_hc1le278 hS hXleR hτ0pos hc1le).1
  have hmain := (span_iiiV270_proved_c0278 hρ0 hρ2 hdpos hreg hX hXB hχact
    hτ0pos hτ014 hτ0coeff ρ' hge hle hreg').2.1
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hRnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  refine le_trans ?_ hmain
  apply mul_le_mul_of_nonneg_left _ hRnn
  linarith [hτ]

/-- Span form at `c₀ = 1/64` under the bare threshold `1/32 ≤ τ₀²`
(the span analogue of Sub334 `iiiV270_at_one_div_64_of_tau272`;
(iii-Q) gives the stronger `τ₀² ≥ 1/16` via §C). -/
theorem span_iiiV270_at_one_div_64_of_tau278 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖)
    (hτsq : (1 / 32 : ℝ) ≤ τ0 ^ 2) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
  intro ρ' hge hle hreg'
  have hmain := (span_iiiV270_proved_c0278 hρ0 hρ2 hdpos hregB hX hXB hχact
    hτ0pos hτ014 hτ0coeff ρ' hge hle hreg').2.1
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hRnn : (0 : ℝ) ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  refine le_trans ?_ hmain
  apply mul_le_mul_of_nonneg_left _ hRnn
  linarith [hτsq]

/-! ## §E. The (iii-Q)-augmented field and its discharge -/

/-- **Normalised (iii-W270) with (iii-Q): `W270Span271Q278`.**
Sub329 `W270Span271` verbatim (same setup order, same snoc-span
conclusion at `c₀ = 1/64`, same `∀ ρ' ∈ [floor, 2·floor]` regular
quantifier) **plus** the sole extra hypothesis `hc1le` (iii-Q)
after `hlink`, as in Sub361 `RelPerStep270` / Sub340
`Rank1RealizePack273`. This is the dischargeable form of the
`hW270Norm277` field. -/
def W270Span271Q278 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2),
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2

/-- **Discharge of `hW270Norm277` in its (iii-Q)-augmented form**:
`∀ {G} […], W270Span271Q278 (G := G)`, from Sub334
(`span_iiiV270_proved_c0278`, the span closing of
`iiiV270_proved_c0`) + the §C threshold arithmetic. -/
theorem hW270Norm277_of_334278 :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      W270Span271Q278 (G := G) := by
  intro G _ _ _ k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB χ hχact τ₀
    hτ0pos hτ014 hτ0coeff hlink hc1le ρ' hge hle hreg'
  exact w270_span_of_hc1le278 γ hρ0 hρ2 hreg hdpos hS hX hXB χ hχact
    hτ0pos hτ014 hτ0coeff hlink hc1le ρ' hge hle hreg'

/-- Alias under the assignment's name `hW270Norm277_of_334`
(same statement: the (iii-Q)-augmented field form). -/
theorem hW270Norm277_of_334 :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      W270Span271Q278 (G := G) :=
  hW270Norm277_of_334278

/-- The verbatim `hW270Norm277` field type (Sub361 `KmInputs277`,
line 458) is exactly `∀ {G} […], Sub329 W270Span271 (G := G)` —
recorded here against the structure so the augmentation in
`W270Span271Q278` is a one-hypothesis delta (`hc1le`) from the
field as stated. -/
theorem hW270Norm277_field_type278 {K63 : ℕ}
    {Cprog Csize C10 Cd2 Cr Css : ℝ}
    (h : Erdos787Analytic.Sub361Capstone6.KmInputs277 K63 Cprog Csize
      C10 Cd2 Cr Css) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Erdos787Analytic.Sub329Rank1Fix.W270Span271 (G := G) :=
  h.hW270Norm277

/-! ## §F. Plug-in consequences under (iii-Q) -/

/-- **(iii-V) at `c₀ = 1/64` under (iii-Q)** (full-sum form): the
`hVrel` hypothesis of Sub361 `RelPerStep270`, from
`w270_span_of_hc1le278` by Sub314 `weighted_ge_of_subset268`. -/
theorem hVrel_of_Q278 {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + (1 / 64 : ℝ)) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
  intro ρ' hge hle hreg'
  exact weighted_ge_of_subset268
    (w270_span_of_hc1le278 γ hρ0 hρ2 hreg hdpos hS hX hXB χ hχact hτ0pos
      hτ014 hτ0coeff hlink hc1le ρ' hge hle hreg')

/-- **Density gain at `c₀ = 1/64` under (iii-Q), at one regular
radius** (Sub329 `dens_gain_of_W270271` conclusion shape, with
`hc1le` added): `∃ x', β(1+1/64) ≤ dens127 S B' x'`. This is the
form consumed at the single realised `ρ'` in Sub340
`hRank1High273` (where `hQ` is available as `_hQ`). -/
theorem dens_gain_of_Q278 {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : (1 / 32 : ℝ) ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2)
    {ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hge : floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ')
    (hle : ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X)
    (hreg' : IsRegularBohr (insert χ (Finset.univ.image γ)) ρ') :
    ∃ x' : G,
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (1 / 64 : ℝ)) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  have hWspan := w270_span_of_hc1le278 γ hρ0 hρ2 hreg hdpos hS hX hXB χ
    hχact hτ0pos hτ014 hτ0coeff hlink hc1le ρ' hge hle hreg'
  have hWfull := weighted_ge_of_subset268 hWspan
  exact exists_dens_of_weighted_ge268 hX hρ0 hlink hρ'pos hWfull

end Erdos787Analytic.Sub362W270Norm

#print axioms Erdos787Analytic.Sub362W270Norm.span_add_coset_le_span_snoc278
#print axioms Erdos787Analytic.Sub362W270Norm.span_iiiV270_proved_c0278
#print axioms Erdos787Analytic.Sub362W270Norm.tau_sq_ge_of_hc1le278
#print axioms Erdos787Analytic.Sub362W270Norm.w270_span_of_hc1le278
#print axioms Erdos787Analytic.Sub362W270Norm.hW270Norm277_of_334278
#print axioms Erdos787Analytic.Sub362W270Norm.hW270Norm277_of_334
#print axioms Erdos787Analytic.Sub362W270Norm.dens_gain_of_Q278
