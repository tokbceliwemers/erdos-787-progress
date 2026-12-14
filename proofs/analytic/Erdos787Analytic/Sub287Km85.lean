import Erdos787Analytic.FourierConvolution
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BohrRegular
import Erdos787Analytic.SandersAssembly

/-!
# Sub262: KM Lemma 8.5 (Schoen--Sisask almost-periodicity, §8)

Scratch only: `C:\Temp\opencode\sub262_km85.lean` (+ report
`C:\Temp\opencode\sub262_km85.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub262_km85.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper statement (Kelley--Meka, arXiv:2302.05537v6, Lemma 8.5, verbatim in
the report): a *translation-invariance* statement for
`(X * Y) ⋆ f` under Bohr shifts `b ∈ B'`, with rank
`r' ≤ r + O(ds³/ε² + ds log(1/ε)²/ε²)` and radius
`ρ' ≥ ρε2^{-s/2}/(r²r')`, under doubling hypotheses
`|Y + B| ≤ 2^d|Y|`, `|X + Y + B| ≤ 2^s|X|` for a regular Bohr set `B`.

What is proved here (all unconditional, from in-tree Fourier/Bohr/Chang
infrastructure):

* the abstract Croot--Sisask/Schoen--Sisask Fourier core, in both
  translation-L² (`l2sq_translate_sub_le262`) and smoothing-L²
  (`l2sq_conv_sub_le262`) form, and pointwise-L∞ form
  (`norm_translate_sub_le262`), with the spectrum split at an arbitrary
  finset `Γ`, threshold `η`, closeness `ν`, Fourier mass
  `fourierL1_262 f = Σ_ψ ‖f̂ψ‖` and `l2sq262 f = 𝔼‖f‖²`
  (= `Σ_ψ‖f̂ψ‖²` by in-tree Parseval);
* the Bohr-uniform closeness `‖μ̂_{Bohr(Γ,ρ)}(ψ) − 1‖ ≤ ρ` for `ψ ∈ Γ`
  (`norm_muHat_sub_one_le262`, from in-tree `norm_avg_char_sub_one_le`);
* convolution bounds `‖(μ_X * μ_Y)̂‖₁ ≤ √((|G|/|X|)(|G|/|Y|))` and
  `Σ‖(μ_X*μ_Y)̂‖² ≤ |G|/|X|` (`fourierL1_conv_le262`, `l2fourier_conv_le262`);
* the full-spectrum instantiation `exists_spec_bohr262`: `Γ = Spec_η(f)`,
  `B' = Bohr(Γ, ν)`, rank bound `|Γ|η² ≤ 𝔼‖f‖²`
  (in-tree `card_largeSpectrum_le`), size `|B'| ≥ (ν/10)^{|Γ|}|G|`
  (in-tree `pow_card_mul_le_card_bohrSet`), both L² bounds, plus a regular
  dilate (`exists_regular_dilate_spec262`, in-tree
  `exists_isRegularBohr_dilate`);
* the KM-shaped subset corollary `exists_km85_bohr262`: for `X` inside a
  regular ambient Bohr set `B = Bohr(Γ₀, ρ)` and any nonempty `Y`, the
  Bohr set `B' = Bohr(Γ₀ ∪ Δ, ρ')` supplied by the in-tree clean relative
  Chang--Sanders theorem (`exists_dissociated_bohr_closeness_clean`,
  SandersAssembly) — `|Δ|δ² ≤ 2log(2|B|/|X|) + 2log 2`, explicit radius
  floor — is regular, is contained in `B`, gives closeness `ν` on all of
  `Spec_δ(μ_X)` (hence on `Spec_δ(μ_X * μ_Y)`), and the L² (resp.
  pointwise) almost-periodicity bounds above for `μ_X * μ_Y`.

Not proved (and not derivable from the in-tree pieces at these inputs):
KM's pointwise conclusion for `(X*Y) ⋆ f` with polynomial-in-`s`
parameters. The pointwise bound proved here has the off-spectrum term
`2δ|G|`; KM/Schoen--Sisask remove it by a dyadic decomposition over
spectrum levels with relative (Bohr-measure) Parseval bounds. See the
report (§§3–4) for the parameter computation at the KM §8 scale and at
the in-tree `KMInput230` scale.
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub287Km85

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Normalized L² mass `𝔼_x ‖f x‖²` (equals `Σ_ψ ‖f̂ψ‖²` by Parseval). -/
noncomputable def l2sq262 (f : G → ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2

/-- Fourier L¹ mass `Σ_ψ ‖f̂ψ‖`. -/
noncomputable def fourierL1_262 (f : G → ℂ) : ℝ :=
  ∑ ψ, ‖fourierCoeff f ψ‖

/-- Large spectrum `Spec_η(f) = {ψ | η ≤ ‖f̂ψ‖}` as a finset. -/
noncomputable def specOf262 (f : G → ℂ) (η : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff f ψ‖)

theorem mem_specOf262 {f : G → ℂ} {η : ℝ} {ψ : AddChar G ℂ} :
    ψ ∈ specOf262 f η ↔ η ≤ ‖fourierCoeff f ψ‖ := by
  simp [specOf262]

/-- Parseval in `l2sq262` form (in-tree `fourier_parseval`). -/
theorem l2sq262_eq_sum (f : G → ℂ) :
    l2sq262 f = ∑ ψ, ‖fourierCoeff f ψ‖ ^ 2 := by
  rw [l2sq262, fourier_parseval]

theorem l2sq262_nonneg (f : G → ℂ) : 0 ≤ l2sq262 f := by
  rw [l2sq262_eq_sum]
  exact Finset.sum_nonneg fun ψ _ => sq_nonneg _

theorem fourierL1_262_nonneg (f : G → ℂ) : 0 ≤ fourierL1_262 f :=
  Finset.sum_nonneg fun ψ _ => norm_nonneg _

/-- Fourier coefficients of a pointwise difference. -/
theorem fourierCoeff_sub262 (f g : G → ℂ) (ψ : AddChar G ℂ) :
    fourierCoeff (fun x => f x - g x) ψ =
      fourierCoeff f ψ - fourierCoeff g ψ := by
  unfold fourierCoeff
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, mul_sub]

theorem norm_char_sub_one_le_two (ψ : AddChar G ℂ) (t : G) :
    ‖ψ t - 1‖ ≤ 2 := by
  calc ‖ψ t - 1‖ ≤ ‖ψ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [AddChar.norm_apply]; norm_num

/-- Coefficient of the translate `x ↦ f (x + t)`: `ψ(t) · f̂ψ`. -/
theorem fourierCoeff_add_apply262 (f : G → ℂ) (t : G) (ψ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + t)) ψ = ψ t * fourierCoeff f ψ := by
  have h := fourierCoeff_translate f (-t) ψ
  have hfun : (fun x => f (x + t)) = (fun z => f (z - (-t))) := by
    funext x
    rw [sub_neg_eq_add]
  rw [hfun, h]
  congr 1
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  simp

theorem fourierCoeff_translate_sub262 (f : G → ℂ) (t : G) (ψ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + t) - f x) ψ =
      fourierCoeff f ψ * (ψ t - 1) := by
  rw [fourierCoeff_sub262, fourierCoeff_add_apply262]
  ring

/-! ## §1. The spectrum-split bound (real sequences) -/

/-- **Spectrum split**: if `w ψ ≤ ν` on `Γ`, `w ψ ≤ 2` everywhere,
`0 ≤ w`, and `a ψ ≤ η` off `Γ`, then
`Σ_ψ (a ψ)²(w ψ)² ≤ ν²Σ_ψ(a ψ)² + 4ηΣ_ψ a ψ`.
The on-spectrum part uses closeness; the off-spectrum part uses
`(aψ)² = aψ·aψ ≤ η·aψ`. -/
theorem sum_sq_mul_le262 {a w : AddChar G ℂ → ℝ} {Γ : Finset (AddChar G ℂ)}
    {ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η)
    (ha : ∀ ψ, 0 ≤ a ψ) (hw0 : ∀ ψ, 0 ≤ w ψ) (hw2 : ∀ ψ, w ψ ≤ 2)
    (hclose : ∀ ψ ∈ Γ, w ψ ≤ ν) (hoff : ∀ ψ ∉ Γ, a ψ ≤ η) :
    (∑ ψ, (a ψ) ^ 2 * (w ψ) ^ 2) ≤ ν ^ 2 * (∑ ψ, (a ψ) ^ 2) + 4 * η * (∑ ψ, a ψ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ψ : AddChar G ℂ => ψ ∈ Γ) (fun ψ => (a ψ) ^ 2 * (w ψ) ^ 2)
  have hΓeq : Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∈ Γ) = Γ := by
    ext ψ
    simp
  rw [hΓeq] at hsplit
  have hcomp : ∀ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ),
      (a ψ) ^ 2 * (w ψ) ^ 2 ≤ 4 * η * a ψ := by
    intro ψ hψ
    have hψΓ : ψ ∉ Γ := (Finset.mem_filter.mp hψ).2
    have hw4 : (w ψ) ^ 2 ≤ 4 := by
      have h := hw2 ψ
      nlinarith [hw0 ψ, h]
    have h1 : (a ψ) ^ 2 * (w ψ) ^ 2 = a ψ * (a ψ * (w ψ) ^ 2) := by ring
    have h2 : a ψ * (w ψ) ^ 2 ≤ η * 4 :=
      mul_le_mul (hoff ψ hψΓ) hw4 (sq_nonneg (w ψ)) hη
    rw [h1]
    calc a ψ * (a ψ * (w ψ) ^ 2) ≤ a ψ * (η * 4) :=
          mul_le_mul_of_nonneg_left h2 (ha ψ)
      _ = 4 * η * a ψ := by ring
  have hΓpart : (∑ ψ ∈ Γ, (a ψ) ^ 2 * (w ψ) ^ 2) ≤ ν ^ 2 * (∑ ψ, (a ψ) ^ 2) := by
    have hterm : ∀ ψ ∈ Γ, (a ψ) ^ 2 * (w ψ) ^ 2 ≤ ν ^ 2 * (a ψ) ^ 2 := by
      intro ψ hψ
      have hw2' : (w ψ) ^ 2 ≤ ν ^ 2 :=
        pow_le_pow_left₀ (hw0 ψ) (hclose ψ hψ) 2
      calc (a ψ) ^ 2 * (w ψ) ^ 2 ≤ (a ψ) ^ 2 * ν ^ 2 :=
            mul_le_mul_of_nonneg_left hw2' (sq_nonneg _)
        _ = ν ^ 2 * (a ψ) ^ 2 := by ring
    calc (∑ ψ ∈ Γ, (a ψ) ^ 2 * (w ψ) ^ 2) ≤ ∑ ψ ∈ Γ, ν ^ 2 * (a ψ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ν ^ 2 * (∑ ψ ∈ Γ, (a ψ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ν ^ 2 * (∑ ψ, (a ψ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Γ)
              (fun ψ _ _ => sq_nonneg _)) (sq_nonneg ν)
  have hcomppart : (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ),
        (a ψ) ^ 2 * (w ψ) ^ 2) ≤ 4 * η * (∑ ψ, a ψ) := by
    calc (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ),
          (a ψ) ^ 2 * (w ψ) ^ 2)
        ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ), 4 * η * a ψ :=
          Finset.sum_le_sum hcomp
      _ = 4 * η * (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ), a ψ) := by
          rw [Finset.mul_sum]
      _ ≤ 4 * η * (∑ ψ, a ψ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) (fun ψ _ _ => ha ψ))
            (by positivity)
  linarith [hsplit, hΓpart, hcomppart]

/-! ## §2. Translation and smoothing almost-periodicity (L²) -/

/-- **L² almost-periodicity under Bohr shifts (Croot--Sisask core)**:
if `‖ψ(t) − 1‖ ≤ ν` for all `ψ ∈ Γ` and `‖f̂ψ‖ ≤ η` off `Γ`, then
`𝔼_x‖f(x+t) − f(x)‖² ≤ ν²𝔼‖f‖² + 4ηΣ_ψ‖f̂ψ‖`. -/
theorem l2sq_translate_sub_le262 {f : G → ℂ} {Γ : Finset (AddChar G ℂ)}
    {ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η) (t : G)
    (hclose : ∀ ψ ∈ Γ, ‖ψ t - 1‖ ≤ ν)
    (hoff : ∀ ψ ∉ Γ, ‖fourierCoeff f ψ‖ ≤ η) :
    l2sq262 (fun x => f (x + t) - f x) ≤
      ν ^ 2 * l2sq262 f + 4 * η * fourierL1_262 f := by
  rw [l2sq262_eq_sum, l2sq262_eq_sum]
  have hcoeff : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (fun x => f (x + t) - f x) ψ‖ ^ 2 =
        ‖fourierCoeff f ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 := by
    intro ψ
    rw [fourierCoeff_translate_sub262, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl (fun ψ _ => hcoeff ψ)]
  exact sum_sq_mul_le262 hν hη (fun ψ => norm_nonneg _)
    (fun ψ => norm_nonneg _) (fun ψ => norm_char_sub_one_le_two ψ t)
    hclose hoff

/-- **L² smoothing invariance**: if `μ` is a probability density on `G`
(all Fourier coefficients `≤ 1` in norm, e.g. `densityOfSubset` of a
nonempty set), `‖μ̂ψ − 1‖ ≤ ν` for `ψ ∈ Γ`, and `‖f̂ψ‖ ≤ η` off `Γ`, then
`𝔼_x‖(f * μ)(x) − f(x)‖² ≤ ν²𝔼‖f‖² + 4ηΣ_ψ‖f̂ψ‖` (`*` is the in-tree
expectation convolution `convExp`). -/
theorem l2sq_conv_sub_le262 {f g : G → ℂ} {Γ : Finset (AddChar G ℂ)}
    {ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η)
    (hg1 : ∀ ψ, ‖fourierCoeff g ψ‖ ≤ 1)
    (hclose : ∀ ψ ∈ Γ, ‖fourierCoeff g ψ - 1‖ ≤ ν)
    (hoff : ∀ ψ ∉ Γ, ‖fourierCoeff f ψ‖ ≤ η) :
    l2sq262 (fun x => convExp f g x - f x) ≤
      ν ^ 2 * l2sq262 f + 4 * η * fourierL1_262 f := by
  rw [l2sq262_eq_sum, l2sq262_eq_sum]
  have hcoeff : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (fun x => convExp f g x - f x) ψ‖ ^ 2 =
        ‖fourierCoeff f ψ‖ ^ 2 * ‖fourierCoeff g ψ - 1‖ ^ 2 := by
    intro ψ
    have heq : fourierCoeff (fun x => convExp f g x - f x) ψ =
        fourierCoeff f ψ * (fourierCoeff g ψ - 1) := by
      rw [fourierCoeff_sub262, fourierCoeff_convExp]
      ring
    rw [heq, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl (fun ψ _ => hcoeff ψ)]
  refine sum_sq_mul_le262 hν hη (fun ψ => norm_nonneg _)
    (fun ψ => norm_nonneg _) (fun ψ => ?_) hclose hoff
  calc ‖fourierCoeff g ψ - 1‖ ≤ ‖fourierCoeff g ψ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
        have h := hg1 ψ
        norm_num at h ⊢
        linarith

/-- **Pointwise (L∞) shift bound**: under the same closeness/off-spectrum
hypotheses, `‖f(x+t) − f(x)‖ ≤ νΣ_ψ‖f̂ψ‖ + 2η|G|` for every `x`.
(The `2η|G|` term is the naive off-spectrum contribution; KM Lemma 8.5
removes it by dyadic decomposition — see the report.) -/
theorem norm_translate_sub_le262 {f : G → ℂ} {Γ : Finset (AddChar G ℂ)}
    {ν η : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η) (t x : G)
    (hclose : ∀ ψ ∈ Γ, ‖ψ t - 1‖ ≤ ν)
    (hoff : ∀ ψ ∉ Γ, ‖fourierCoeff f ψ‖ ≤ η) :
    ‖f (x + t) - f x‖ ≤ ν * fourierL1_262 f + 2 * η * (Fintype.card G : ℝ) := by
  classical
  have hexp : f (x + t) - f x =
      ∑ ψ, fourierCoeff f ψ * (ψ t - 1) * ψ x := by
    rw [fourier_inversion f (x + t), fourier_inversion f x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [AddChar.map_add_eq_mul]
    ring
  have hnorm1 : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff f ψ * (ψ t - 1) * ψ x‖ =
        ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖ := by
    intro ψ
    rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ψ : AddChar G ℂ => ψ ∈ Γ) (fun ψ => ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖)
  have hΓeq : Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∈ Γ) = Γ := by
    ext ψ
    simp
  rw [hΓeq] at hsplit
  have hΓpart : (∑ ψ ∈ Γ, ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖) ≤
      ν * fourierL1_262 f := by
    calc (∑ ψ ∈ Γ, ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖)
        ≤ ∑ ψ ∈ Γ, ‖fourierCoeff f ψ‖ * ν :=
          Finset.sum_le_sum fun ψ hψ =>
            mul_le_mul_of_nonneg_left (hclose ψ hψ) (norm_nonneg _)
      _ = (∑ ψ ∈ Γ, ‖fourierCoeff f ψ‖) * ν := by rw [Finset.sum_mul]
      _ ≤ (∑ ψ, ‖fourierCoeff f ψ‖) * ν :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Γ)
              (fun ψ _ _ => norm_nonneg _)) hν
      _ = ν * fourierL1_262 f := by
          rw [fourierL1_262]
          ring
  have hcomppart : (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ),
        ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖) ≤ 2 * η * (Fintype.card G : ℝ) := by
    have hterm : ∀ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ),
        ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖ ≤ 2 * η := by
      intro ψ hψ
      have hψΓ : ψ ∉ Γ := (Finset.mem_filter.mp hψ).2
      calc ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖
          ≤ η * 2 := mul_le_mul (hoff ψ hψΓ) (norm_char_sub_one_le_two ψ t)
              (norm_nonneg _) hη
        _ = 2 * η := by ring
    calc (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ),
          ‖fourierCoeff f ψ‖ * ‖ψ t - 1‖)
        ≤ ∑ _ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ), 2 * η :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ)).card : ℝ) * (2 * η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ) * (2 * η) := by
          have hcard : (Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ)).card ≤
              Fintype.card G := by
            calc (Finset.univ.filter (fun ψ : AddChar G ℂ => ψ ∉ Γ)).card
                ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = Fintype.card (AddChar G ℂ) := Finset.card_univ
              _ = Fintype.card G := AddChar.card_eq
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * η * (Fintype.card G : ℝ) := by ring
  calc ‖f (x + t) - f x‖ = ‖∑ ψ, fourierCoeff f ψ * (ψ t - 1) * ψ x‖ := by rw [hexp]
    _ ≤ ∑ ψ, ‖fourierCoeff f ψ * (ψ t - 1) * ψ x‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun ψ _ => hnorm1 ψ
    _ ≤ ν * fourierL1_262 f + 2 * η * (Fintype.card G : ℝ) := by
        linarith [hsplit, hΓpart, hcomppart]

/-! ## §3. Bohr-uniform closeness and convolution mass bounds -/

/-- **Bohr-uniform closeness on its own frequencies**: for
`ψ ∈ Γ`, `‖μ̂_{Bohr(Γ,ρ)}(ψ) − 1‖ ≤ ρ` (in-tree
`norm_avg_char_sub_one_le applied` to the Bohr set itself). -/
theorem norm_muHat_sub_one_le262 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ψ : AddChar G ℂ} (hψ : ψ ∈ Γ) :
    ‖fourierCoeff (densityOfSubset (bohrSet Γ ρ)) ψ - 1‖ ≤ ρ := by
  have hBne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  rw [fourierCoeff_densityOfSubset_apply hBne]
  exact norm_avg_char_sub_one_le hBne (Finset.Subset.refl _) hψ

/-- Parseval mass of a subset density: `Σ_ψ‖μ̂_A ψ‖² = |G|/|A|`. -/
theorem sum_norm_sq_mu262 {A : Finset G} (hA : A.Nonempty) :
    (∑ ψ, ‖fourierCoeff (densityOfSubset A) ψ‖ ^ 2) =
      (Fintype.card G : ℝ) / (A.card : ℝ) := by
  rw [← l2sq262_eq_sum]
  exact parsevalRHS_densityOfSubset hA

/-- **Fourier L¹ bound for a convolution of subset densities**
(Cauchy--Schwarz + Parseval):
`Σ_ψ‖μ̂_X ψ‖‖μ̂_Y ψ‖ ≤ √((|G|/|X|)(|G|/|Y|))`. -/
theorem fourierL1_conv_le262 {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    fourierL1_262 (convExp (densityOfSubset X) (densityOfSubset Y)) ≤
      Real.sqrt (((Fintype.card G : ℝ) / (X.card : ℝ)) *
        ((Fintype.card G : ℝ) / (Y.card : ℝ))) := by
  have hterm : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (convExp (densityOfSubset X) (densityOfSubset Y)) ψ‖ =
        ‖fourierCoeff (densityOfSubset X) ψ‖ * ‖fourierCoeff (densityOfSubset Y) ψ‖ := by
    intro ψ
    rw [fourierCoeff_convExp, norm_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ψ => ‖fourierCoeff (densityOfSubset X) ψ‖)
    (fun ψ => ‖fourierCoeff (densityOfSubset Y) ψ‖)
  rw [sum_norm_sq_mu262 hX, sum_norm_sq_mu262 hY] at hCS
  have hnn : 0 ≤ fourierL1_262 (convExp (densityOfSubset X) (densityOfSubset Y)) :=
    fourierL1_262_nonneg _
  have hL1eq : fourierL1_262 (convExp (densityOfSubset X) (densityOfSubset Y)) =
      ∑ ψ, ‖fourierCoeff (densityOfSubset X) ψ‖ *
        ‖fourierCoeff (densityOfSubset Y) ψ‖ :=
    Finset.sum_congr rfl fun ψ _ => hterm ψ
  rw [hL1eq] at hnn ⊢
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hCS

/-- **Parseval mass of a convolution of subset densities**:
`Σ_ψ‖(μ_X * μ_Y)̂ψ‖² ≤ |G|/|X|` (using `‖μ̂_Y‖ ≤ 1`). -/
theorem l2fourier_conv_le262 {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    (∑ ψ, ‖fourierCoeff (convExp (densityOfSubset X) (densityOfSubset Y)) ψ‖ ^ 2) ≤
      (Fintype.card G : ℝ) / (X.card : ℝ) := by
  have hterm : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (convExp (densityOfSubset X) (densityOfSubset Y)) ψ‖ ^ 2 =
        ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset Y) ψ‖ ^ 2 := by
    intro ψ
    rw [fourierCoeff_convExp, norm_mul, mul_pow]
  rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ), ← sum_norm_sq_mu262 hX]
  refine Finset.sum_le_sum fun ψ _ => ?_
  have h1 : ‖fourierCoeff (densityOfSubset Y) ψ‖ ^ 2 ≤ 1 := by
    have h := norm_fourierCoeff_densityOfSubset_le_one hY ψ
    nlinarith [norm_nonneg (fourierCoeff (densityOfSubset Y) ψ), h]
  calc ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset Y) ψ‖ ^ 2
      ≤ ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 := mul_one _

/-- `Spec_δ(μ_X * μ_Y) ⊆ Spec_δ(μ_X)` (since `‖μ̂_Y‖ ≤ 1`), and the
off-spectrum bound `‖(μ_X*μ_Y)̂ψ‖ ≤ δ` off `Spec_δ(μ_X)`. -/
theorem norm_conv_le_of_not_mem_spec262 {X Y : Finset G} (hY : Y.Nonempty)
    {δ : ℝ} {ψ : AddChar G ℂ} (hψ : ψ ∉ specOf262 (densityOfSubset X) δ) :
    ‖fourierCoeff (convExp (densityOfSubset X) (densityOfSubset Y)) ψ‖ ≤ δ := by
  have hlt : ‖fourierCoeff (densityOfSubset X) ψ‖ < δ := by
    by_contra hc
    exact hψ (mem_specOf262.mpr (le_of_not_gt hc))
  have hY1 := norm_fourierCoeff_densityOfSubset_le_one hY ψ
  rw [fourierCoeff_convExp, norm_mul]
  calc ‖fourierCoeff (densityOfSubset X) ψ‖ *
        ‖fourierCoeff (densityOfSubset Y) ψ‖
      ≤ ‖fourierCoeff (densityOfSubset X) ψ‖ * 1 :=
        mul_le_mul_of_nonneg_left hY1 (norm_nonneg _)
    _ ≤ δ := by rw [mul_one]; exact hlt.le

/-! ## §4. Full-spectrum instantiation -/

/-- **Schoen--Sisask form at the full spectrum (unconditional)**:
for any `f : G → ℂ`, thresholds `η > 0`, `ν ∈ [0,2]`, the Bohr set
`B' = Bohr(Spec_η(f), ν)` satisfies: closeness `ν` on `Spec_η(f)`,
rank bound `|Spec_η(f)|·η² ≤ 𝔼‖f‖²` (Parseval, in-tree
`card_largeSpectrum_le`), size `|B'| ≥ (ν/10)^{|Spec|}·|G|`
(in-tree `pow_card_mul_le_card_bohrSet`), the translation-L² bound for
all `t ∈ B'`, and the smoothing-L² bound for `μ_{B'}`. -/
theorem exists_spec_bohr262 {f : G → ℂ} {η ν : ℝ}
    (hη : 0 < η) (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2) :
    let Γ := specOf262 f η
    (Γ.card : ℝ) * η ^ 2 ≤ l2sq262 f ∧
    ((ν / 10) ^ Γ.card) * (Fintype.card G : ℝ) ≤
      ((bohrSet Γ ν).card : ℝ) ∧
    (∀ t ∈ bohrSet Γ ν,
      l2sq262 (fun x => f (x + t) - f x) ≤
        ν ^ 2 * l2sq262 f + 4 * η * fourierL1_262 f) ∧
    l2sq262 (fun x => convExp f (densityOfSubset (bohrSet Γ ν)) x - f x) ≤
      ν ^ 2 * l2sq262 f + 4 * η * fourierL1_262 f := by
  classical
  intro Γ
  have hoff : ∀ ψ ∉ Γ, ‖fourierCoeff f ψ‖ ≤ η := by
    intro ψ hψ
    have hlt : ‖fourierCoeff f ψ‖ < η := by
      by_contra hc
      exact hψ (mem_specOf262.mpr (le_of_not_gt hc))
    exact hlt.le
  have hΓmem : ∀ ψ ∈ Γ, η ≤ ‖fourierCoeff f ψ‖ := fun ψ hψ => mem_specOf262.mp hψ
  have hBne : (bohrSet Γ ν).Nonempty := ⟨0, zero_mem_bohrSet hν0⟩
  have hrank : (Γ.card : ℝ) * η ^ 2 ≤ l2sq262 f := by
    have h := card_largeSpectrum_le f hη
    rw [l2sq262]
    exact h
  have hsize := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := ν) hν0 hν2
  refine ⟨hrank, hsize, ?_, ?_⟩
  · intro t ht
    refine l2sq_translate_sub_le262 hν0 hη.le t (fun ψ hψ => ?_) hoff
    exact mem_bohrSet.mp ht ψ hψ
  · refine l2sq_conv_sub_le262 hν0 hη.le
      (fun ψ => norm_fourierCoeff_densityOfSubset_le_one hBne ψ)
      (fun ψ hψ => norm_muHat_sub_one_le262 hν0 hψ) hoff

/-- **Regular dilate of the full-spectrum Bohr set** (in-tree
`exists_isRegularBohr_dilate`): some `ν' ∈ [ν/2, ν]` with
`Bohr(Spec_η(f), ν')` regular; closeness `ν` on `Spec_η(f)` is preserved
(radius only shrinks). -/
theorem exists_regular_dilate_spec262 {f : G → ℂ} {η ν : ℝ}
    (hν : 0 < ν) (hν2 : ν ≤ 2) :
    ∃ ν' : ℝ, ν / 2 ≤ ν' ∧ ν' ≤ ν ∧ IsRegularBohr (specOf262 f η) ν' ∧
      (∀ ψ ∈ specOf262 f η, ∀ t ∈ bohrSet (specOf262 f η) ν', ‖ψ t - 1‖ ≤ ν) := by
  obtain ⟨ν', hν'lo, hν'hi, hreg⟩ :=
    exists_isRegularBohr_dilate (Γ := specOf262 f η) (ρ := ν) hν hν2
  refine ⟨ν', hν'lo, hν'hi, hreg, fun ψ hψ t ht => ?_⟩
  have ht' : t ∈ bohrSet (specOf262 f η) ν := bohrSet_mono hν'hi ht
  exact mem_bohrSet.mp ht' ψ hψ

/-! ## §5. KM-shaped subset corollary via in-tree relative Chang--Sanders -/

/-- **KM Lemma 8.5, L²/pointwise form derivable in-tree**:
let `B = Bohr(Γ₀, ρ)` be a regular Bohr set (`0 < ρ ≤ 2`, `Γ₀`
nonempty), `X ⊆ B` nonempty, `Y` nonempty, `0 < δ ≤ 1`, `0 < ν ≤ 1`.
Then there are a finset `Δ` of characters and a radius `ρ' > 0` such that
`B' = Bohr(Γ₀ ∪ Δ, ρ')` is regular, `B' ⊆ B`, `ρ'` satisfies the
in-tree radius floor (half of `exists_dissociated_bohr_closeness_clean`'s),
`|Δ|δ² ≤ 2log(2|B|/|X|) + 2log 2`, `|B'| ≥ (ρ'/10)^{|Γ₀∪Δ|}|G|`, every
`t ∈ B'` is `ν`-close on `Spec_δ(μ_X)` (hence on `Spec_δ(μ_X*μ_Y)`),
and for all `t ∈ B'`:
`𝔼_x‖(μ_X*μ_Y)(x+t) − (μ_X*μ_Y)(x)‖² ≤ ν²(|G|/|X|) + 4δ√((|G|/|X|)(|G|/|Y|))`,
pointwise
`‖(μ_X*μ_Y)(x+t) − (μ_X*μ_Y)(x)‖ ≤ ν√((|G|/|X|)(|G|/|Y|)) + 2δ|G|`.
Here `μ_X * μ_Y` is `convExp (densityOfSubset X) (densityOfSubset Y)`.) -/
theorem exists_km85_bohr262 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    {X Y : Finset G} (hXsub : X ⊆ bohrSet Γ₀ ρ)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      (Δ.card : ℝ) * δ ^ 2 ≤
        2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (Δ.card : ℝ) ∧
      (((ρ * ν * δ ^ 2) /
          (1000000 * (Γ₀.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2)))) ≤ 2 * ρ') ∧
      (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
      (∀ γ ∈ specOf262 (densityOfSubset X) δ,
        ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ',
        l2sq262 (fun x => convExp (densityOfSubset X) (densityOfSubset Y) (x + t) -
            convExp (densityOfSubset X) (densityOfSubset Y) x) ≤
          ν ^ 2 * ((Fintype.card G : ℝ) / (X.card : ℝ)) +
            4 * δ * Real.sqrt (((Fintype.card G : ℝ) / (X.card : ℝ)) *
              ((Fintype.card G : ℝ) / (Y.card : ℝ)))) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (densityOfSubset X) (densityOfSubset Y) (x + t) -
            convExp (densityOfSubset X) (densityOfSubset Y) x‖ ≤
          ν * Real.sqrt (((Fintype.card G : ℝ) / (X.card : ℝ)) *
              ((Fintype.card G : ℝ) / (Y.card : ℝ))) +
            2 * δ * (Fintype.card G : ℝ)) := by
  classical
  obtain ⟨Δ, _hΔsub, hΔcard, ρ'', hρ''pos, hρ''le, _hρ''ν, hρ''lb, hclose⟩ :=
    exists_dissociated_bohr_closeness_clean (Γ := Γ₀) (ρ := ρ)
      hρ0 hρ2 hreg hdpos hXsub hX hδ0 hδ1 hν0 hν1
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg'⟩ :=
    exists_isRegularBohr_dilate (Γ := Γ₀ ∪ Δ) (ρ := ρ'') hρ''pos
      (le_trans hρ''le hρ2)
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by linarith [hρ''pos] : (0:ℝ) < ρ'' / 2) hρ'lo
  have hρ'leρ : ρ' ≤ ρ := le_trans hρ'hi hρ''le
  have hclose' : ∀ γ ∈ specOf262 (densityOfSubset X) δ,
      ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν := by
    intro γ hγ t ht
    have ht'' : t ∈ bohrSet (Γ₀ ∪ Δ) ρ'' := bohrSet_mono hρ'hi ht
    have hγ' : γ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) := hγ
    exact hclose γ hγ' t ht''
  set conv : G → ℂ := convExp (densityOfSubset X) (densityOfSubset Y) with hconvdef
  have hoff : ∀ ψ ∉ specOf262 (densityOfSubset X) δ, ‖fourierCoeff conv ψ‖ ≤ δ :=
    fun ψ hψ => norm_conv_le_of_not_mem_spec262 hY hψ
  have hL1 : fourierL1_262 conv ≤
      Real.sqrt (((Fintype.card G : ℝ) / (X.card : ℝ)) *
        ((Fintype.card G : ℝ) / (Y.card : ℝ))) := fourierL1_conv_le262 hX hY
  have hE2 : l2sq262 conv ≤ (Fintype.card G : ℝ) / (X.card : ℝ) := by
    rw [l2sq262_eq_sum]
    exact l2fourier_conv_le262 hX hY
  have hcard : ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (Δ.card : ℝ) := by
    have h := Finset.card_union_le Γ₀ Δ
    exact_mod_cast h
  have hsize : (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) :=
    pow_card_mul_le_card_bohrSet hρ'pos.le (le_trans hρ'leρ hρ2)
  refine ⟨Δ, ρ', hρ'pos, hρ'leρ, hreg', hΔcard, hcard, ?_, hsize, hclose', ?_, ?_⟩
  · -- radius floor: `ρ'' ≤ 2ρ'` (since `ρ' ≥ ρ''/2`) and the in-tree floor for `ρ''`
    have h2ρ' : ρ'' ≤ 2 * ρ' := by linarith [hρ'lo]
    exact le_trans hρ''lb h2ρ'
  · intro t ht
    have hbound := l2sq_translate_sub_le262 (f := conv)
      (Γ := specOf262 (densityOfSubset X) δ) (ν := ν) (η := δ)
      hν0.le hδ0.le t (fun γ hγ => hclose' γ hγ t ht) hoff
    refine le_trans hbound (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hE2 (sq_nonneg ν)
    · exact mul_le_mul_of_nonneg_left hL1 (by positivity)
  · intro t ht x
    have hbound := norm_translate_sub_le262 (f := conv)
      (Γ := specOf262 (densityOfSubset X) δ) (ν := ν) (η := δ)
      hν0.le hδ0.le t x (fun γ hγ => hclose' γ hγ t ht) hoff
    refine le_trans hbound (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left hL1 hν0.le

end Erdos787Analytic.Sub287Km85

#print axioms Erdos787Analytic.Sub287Km85.sum_sq_mul_le262
#print axioms Erdos787Analytic.Sub287Km85.l2sq_translate_sub_le262
#print axioms Erdos787Analytic.Sub287Km85.l2sq_conv_sub_le262
#print axioms Erdos787Analytic.Sub287Km85.norm_translate_sub_le262
#print axioms Erdos787Analytic.Sub287Km85.norm_muHat_sub_one_le262
#print axioms Erdos787Analytic.Sub287Km85.fourierL1_conv_le262
#print axioms Erdos787Analytic.Sub287Km85.l2fourier_conv_le262
#print axioms Erdos787Analytic.Sub287Km85.exists_spec_bohr262
#print axioms Erdos787Analytic.Sub287Km85.exists_regular_dilate_spec262
#print axioms Erdos787Analytic.Sub287Km85.exists_km85_bohr262
