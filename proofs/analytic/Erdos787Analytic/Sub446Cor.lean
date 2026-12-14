import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.Sub334IiivFix
import Erdos787Analytic.Sub310FibreLemma2
import Erdos787Analytic.BohrSets
import Erdos787Analytic.BernsteinChang

/-!
# Sub442 — Cor438 audit: verbatim statement is false; corrected extraction

Scratch only: `C:\Temp\opencode\sub442_cor438.lean`.
Namespace `Erdos787Analytic.Sub446Cor`.
Verify: `lake env lean C:\Temp\opencode\sub442_cor438.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Normalisations (read verbatim in tree)

* `fourierCoeff f ψ = (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * conj (ψ x)`
  (`FiniteFourier.lean:24`).
* `densityOfSubset A x = if x ∈ A then (card G : ℂ)/(card A : ℂ) else 0`
  (`ChangDissociated.lean:243`), hence for nonempty `A`,
  `fourierCoeff (densityOfSubset A) χ = (card A)⁻¹ * ∑ x ∈ A, conj (χ x)`
  (`fourierCoeff_densityOfSubset_apply`), `‖·‖ ≤ 1`
  (`norm_fourierCoeff_densityOfSubset_le_one`), value `1` at `0`, and
  Parseval `∑χ ‖fourierCoeff (densityOfSubset A) χ‖² = card G / card A`
  (`sum_norm_fourierCoeff_density_sq127`).
* `relCoeff264 X ψ := fourierCoeff (densityOfSubset X) ψ`
  (`Sub296SandersRel.lean:83`) — **no** division by a relative density:
  it is the probability-normalised coefficient above, `≤ 1` in modulus,
  and `∑ψ ‖relCoeff264 X ψ‖² = card G / card X`
  (`Sub296SandersRel.sum_relCoeff_sq_eq264`).
* `Sub334IiivFix.iiiV270_proved_c0`: given active `χ`,
  `0 < τ0 ≤ 1/4`, `τ0 ≤ ‖relCoeff264 X χ‖`, the weighted bound at
  `c₀ = τ0²/2`.  So Cor438's `τE` must be a lower bound for a
  `relCoeff264` modulus, capped by `1/4`.
* `BernsteinChang.card_mul_sq_le_two_mul_log_of_dissociated`:
  `(card σ) * η² ≤ 2 log (card G / card A)` for a **dissociated** `σ`
  inside the `η`-large spectrum.  This bounds dissociated subsets of a
  large spectrum; it does not bound the whole spectrum's cardinality by
  `log (2/α)`, and no such bound is used below.
* `BohrSets.sum_norm_mul_norm_fourier_le` (Beker A.5 eq. (19)):
  `∑χ ‖μ̂_{A₁}χ‖ ‖μ̂_{A₂}χ‖ ≤ card G / √(card A₁ * card A₂)`.  This
  spectral-mass bound **is** used below; it is what makes the corrected
  extraction work without any spectrum-cardinality input.

## Findings

1. **Verbatim `Cor438` (Sub438Trim.lean:533) is false as quantified.**
   `not_cor438442` below: in `G = ZMod 2`, `γ ≡ 0`, `ρ = 1`
   (`Bohr({0},1) = G`, regular), `W = {1}`, `X' = T = C = {0}`,
   `α = 1/2`, `ε = 1/2`, `δc = 1`, every hypothesis of `Cor438`
   holds (discrepancy `0 ≤ 1 - ε`), but the conclusion demands
   `1/2 = εδc ≤ τE²` with `τE ≤ 1/4`, i.e. `1/2 ≤ 1/16`.  The verbatim
   statement has **no cap** `εδc ≤ 1/16` (nor `ε, δc ≤ 1`).  This
   counterexample is outside the intended parameter regime
   (`ε = 1/d`, `δc` polynomially small); it kills the statement as
   written, and `gain438` modulo verbatim `Cor438` is vacuous.

2. **The trivial character already breaks the intended-regime reading.**
   `discNorm442_eq442` below computes the Cor438 discrepancy exactly in
   these normalisations:
   `D = (|B|/card G) * ∑χ rel_W(χ) conj(rel_T(χ)) conj(rel_{X'}(χ))`.
   The `χ = 0` term contributes `|B|/card G`, **not** `1`, unless
   `B = G`.  Hence `D ≤ 1 - ε` alone does not lower-bound any
   non-trivial Fourier sum: the correct hypothesis is a lower bound on
   the deviation `|D - |B|/card G|` (used in
   `exists_large_relCoeff_of_deviation442`), and for Sub334 an
   **out-of-span** lower bound (used in `cor442_proved`), since
   `χ ≠ 0` does not imply active (`χ` may lie in `spanChars268 γ`).
   As stated, `Cor438` also only assumes `T ⊆ C` for an arbitrary
   nonempty `C` unrelated to `B = Bohr(Γ,ρ)`; `cor442_proved` therefore
   takes the carrier density relative to `B` itself (`T ⊆ B`,
   `δB ≤ |T|/|B|`).

3. **Sharp scalar extraction (no log factor needed, and none available).**
   `scalar_exists_of_mass442`: from `L ≤ ‖∑χ∈s conj(b₁χ b₂χ) aχ‖` and
   spectral mass `∑χ∈s ‖b₁χ‖‖b₂χ‖ ≤ M` one gets some `χ ∈ s` with
   `L² ≤ M²‖aχ‖²`.  `scalar_obstruction442` (the constant family on
   `Fin 2`, `a ≡ 1/32`, `b ≡ 1`, saturating it) shows the square and the
   mass factor cannot be removed from these hypotheses alone:
   discrepancy `1/16`, energies `∑‖b‖² = 2`, `∑‖a‖² = 1/512`,
   `‖a‖,‖b‖ ≤ 1`, yet every `‖aχ‖² = 1/1024 < 1/16`.  In particular the
   hoped-for `τE² ≥ εδc/(C·log(2/α))` does **not** follow from
   Parseval energy + Chang spectrum size in these normalisations:
   a linear discrepancy `L = εδc` yields `‖a‖² ≥ L²/(mass²)`-type
   bounds (here `ε²·α·δB` after the density substitution), weaker by a
   factor `εδB·α·(log term)` than `εδc/log`.  Any `εδc/log` bound needs
   extra relative/smoothing structure (Beker's actual Prop. 3.4
   hypotheses on the measures), not present in `Cor438`.

## Corrected statement proved (`cor442_proved`)

Under `T ⊆ B`, endpoint densities `α ≤ |X'|/|B|` (and `|W|/|B|`),
carrier density `δB ≤ |T|/|B|`, and the out-of-span Fourier
discrepancy hypothesis
`ε·(card G/|B|) ≤ ‖∑_{χ∉spanΓ} conj(rel_T χ · rel_{X'} χ)·rel_W χ‖`,
there is an **active** `χ` and `τE = min ‖relCoeff264 W χ‖ (1/4)` with
`0 < τE ≤ 1/4`, `τE ≤ ‖relCoeff264 W χ‖` and
`min (ε²·α·δB) (1/16) ≤ τE²`.
Via `iiiV270_proved_c0` at `c₀ = τE²/2` this feeds the same Sub334
finish as `gain438`, with quantitative gain factor
`1 + min(ε²αδB, 1/16)/2` in place of `1 + εδc/2`.
`exists_large_relCoeff_of_deviation442` is the same extraction for the
full deviation `|D - |B|/card G|` (some `χ ≠ 0`, endpoint `W`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim

namespace Erdos787Analytic.Sub446Cor

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The verbatim `Cor438` is false: the `ZMod 2` counterexample -/

/-- `Bohr({0}, ρ) = univ` for `ρ ≥ 0` (the zero character is `1` everywhere). -/
theorem bohrSet_singleton_zero442 {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    bohrSet ({0} : Finset (AddChar H ℂ)) ρ = Finset.univ := by
  ext x
  rw [mem_bohrSet]
  simp only [Finset.mem_univ, iff_true]
  intro ψ hψ
  rw [Finset.mem_singleton] at hψ
  subst hψ
  simp [hρ]

/-- `Bohr({0}, ρ)` is regular for `ρ ≥ 0` (all dilates are `univ`). -/
theorem isRegular_singleton_zero442 {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsRegularBohr ({0} : Finset (AddChar H ℂ)) ρ := by
  intro δ hδ0 hδle
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hδle
  have hδ1 : δ ≤ 1 := by linarith
  rw [bohrSet_singleton_zero442 (mul_nonneg (by linarith) hρ),
    bohrSet_singleton_zero442 hρ,
    bohrSet_singleton_zero442 (mul_nonneg (by linarith) hρ)]
  simp only [Finset.card_singleton, Nat.cast_one, Finset.card_univ, mul_one]
  have hδC : (0 : ℝ) ≤ δ * (Fintype.card H : ℝ) :=
    mul_nonneg hδ0.le (Nat.cast_nonneg _)
  constructor <;> linarith

/-- The image of the constant zero family on `Fin 1` is `{0}`. -/
theorem image_const_zero442 {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] :
    Finset.univ.image (fun _ : Fin 1 => (0 : AddChar H ℂ)) = {0} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro hψ
    exact ⟨0, hψ.symm⟩

/-- **Verbatim `Cor438` is false.**  `G = ZMod 2`, `γ ≡ 0`, `ρ = 1`,
`W = {1}`, `X' = T = C = {0}`, `α = 1/2`, `ε = 1/2`, `δc = 1`: all
hypotheses hold (discrepancy `0`), but `εδc = 1/2 > 1/16 ≥ τE²`.
No cap on `εδc` is assumed in `Cor438`. -/
theorem not_cor438442 : ¬ Cor438 (G := ZMod 2) (1 / 2) 1 := by
  intro h
  have hbohr : bohrSet (Finset.univ.image
      (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ))) 1 = Finset.univ := by
    rw [image_const_zero442]
    exact bohrSet_singleton_zero442 (by norm_num)
  have hreg : IsRegularBohr (Finset.univ.image
      (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ))) 1 := by
    rw [image_const_zero442]
    exact isRegular_singleton_zero442 (by norm_num)
  have hdpos : (0 : ℝ) < ((Finset.univ.image
      (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ))).card : ℝ) := by
    rw [image_const_zero442]
    simp
  have h01 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  have hDisc : (∑ x ∈ ({0} : Finset (ZMod 2)), ∑ y ∈ ({0} : Finset (ZMod 2)),
        if x + y ∈ ({1} : Finset (ZMod 2)) then
          (((( {1} : Finset (ZMod 2)).card : ℝ) /
            ((bohrSet (Finset.univ.image
              (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ))) 1).card : ℝ)))⁻¹
        else 0) /
        (((( {0} : Finset (ZMod 2)).card : ℝ)) *
          ((( {0} : Finset (ZMod 2)).card : ℝ))) ≤ 1 - 1 / 2 := by
    simp [hbohr, h01]
    norm_num
  obtain ⟨E, _hEcases, χ, τE, _hχact, hτEpos, hτE14, _hτEcoeff,
      hτEbound, _hEne, _hEsub⟩ :=
    h (W := {1}) (X' := {0}) (T := {0}) (C := {0}) (α := 1 / 2)
      (fun _ => 0) (ρ := 1) (by norm_num) (by norm_num) hreg hdpos
      ⟨1, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩
      (by rw [hbohr]; exact Finset.subset_univ _)
      (by rw [hbohr]; exact Finset.subset_univ _)
      (Finset.Subset.refl _)
      (by norm_num)
      (by rw [hbohr]; simp)
      (by rw [hbohr]; simp)
      (by norm_num) (by norm_num)
      (by simp)
      hDisc
  have hsq : τE ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hτEpos.le hτE14 2
  norm_num at hsq
  linarith

/-! ## §2. Sharp scalar extraction from a linear discrepancy -/

/-- **Scalar extraction:** if `L` is at most the norm of a correlation
sum `∑χ∈s conj(b₁χ·b₂χ)·aχ` and the spectral mass
`∑χ∈s ‖b₁χ‖·‖b₂χ‖ ≤ M`, then some `χ ∈ s` has `L² ≤ M²·‖aχ‖²`.
Proof: maximise `‖a‖` over `s`, triangle inequality, then square. -/
theorem scalar_exists_of_mass442 {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a b1 b2 : ι → ℂ} {L M : ℝ} (hL : 0 ≤ L)
    (hDisc : L ≤ ‖∑ χ ∈ s, (starRingEnd ℂ) (b1 χ * b2 χ) * a χ‖)
    (hMass : ∑ χ ∈ s, ‖b1 χ‖ * ‖b2 χ‖ ≤ M) :
    ∃ χ ∈ s, L ^ 2 ≤ M ^ 2 * ‖a χ‖ ^ 2 := by
  obtain ⟨χ0, hχ0, hmax⟩ := Finset.exists_max_image s (fun χ => ‖a χ‖) hs
  refine ⟨χ0, hχ0, ?_⟩
  have hMnn : 0 ≤ M :=
    le_trans (Finset.sum_nonneg fun χ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) hMass
  have hterm : ∀ χ ∈ s,
      ‖(starRingEnd ℂ) (b1 χ * b2 χ) * a χ‖ ≤ ‖a χ0‖ * (‖b1 χ‖ * ‖b2 χ‖) := by
    intro χ hχ
    have hle : ‖a χ‖ ≤ ‖a χ0‖ := hmax χ hχ
    calc ‖(starRingEnd ℂ) (b1 χ * b2 χ) * a χ‖
        = ‖a χ‖ * (‖b1 χ‖ * ‖b2 χ‖) := by
          rw [norm_mul, Complex.norm_conj, norm_mul]; ring
      _ ≤ ‖a χ0‖ * (‖b1 χ‖ * ‖b2 χ‖) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsumle : ‖∑ χ ∈ s, (starRingEnd ℂ) (b1 χ * b2 χ) * a χ‖ ≤ ‖a χ0‖ * M := by
    calc ‖∑ χ ∈ s, (starRingEnd ℂ) (b1 χ * b2 χ) * a χ‖
        ≤ ∑ χ ∈ s, ‖(starRingEnd ℂ) (b1 χ * b2 χ) * a χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ s, ‖a χ0‖ * (‖b1 χ‖ * ‖b2 χ‖) := Finset.sum_le_sum hterm
      _ = ‖a χ0‖ * (∑ χ ∈ s, ‖b1 χ‖ * ‖b2 χ‖) := by rw [Finset.mul_sum]
      _ ≤ ‖a χ0‖ * M := mul_le_mul_of_nonneg_left hMass (norm_nonneg _)
  have hLM : L ≤ ‖a χ0‖ * M := le_trans hDisc hsumle
  calc L ^ 2 ≤ (‖a χ0‖ * M) ^ 2 := pow_le_pow_left₀ hL hLM 2
    _ = M ^ 2 * ‖a χ0‖ ^ 2 := by ring

/-- **Scalar obstruction (sharpness):** constant data on `Fin 2`,
`a ≡ 1/32`, `b ≡ 1`: correlation `1/16`, spectral mass `2`,
`∑‖b‖² = 2`, `∑‖a‖² = 1/512`, all moduli `≤ 1`, yet every
`‖aχ‖² = 1/1024 < 1/16`.  So from a linear discrepancy plus
Parseval/mass bounds alone one cannot extract `‖aχ‖² ≥ εδc`-type
conclusions; the bound of `scalar_exists_of_mass442` is an equality
here (`(1/16)² = 2²·(1/1024)`). -/
theorem scalar_obstruction442 :
    ∃ a b : Fin 2 → ℂ,
      (∑ χ, (starRingEnd ℂ) (b χ) * a χ) = 1 / 16 ∧
      (∑ χ, ‖b χ‖ * ‖b χ‖) = 2 ∧
      (∑ χ, ‖a χ‖ ^ 2) = 1 / 512 ∧
      (∀ χ, ‖a χ‖ ≤ 1 ∧ ‖b χ‖ ≤ 1 ∧ ‖a χ‖ ^ 2 < 1 / 16) := by
  refine ⟨fun _ => ((1 / 32 : ℝ) : ℂ), fun _ => 1, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · intro χ
    simp only [Complex.norm_real, Real.norm_eq_abs]
    constructor
    · norm_num
    constructor
    · simp
    · norm_num

/-- No `τ ≤ 1/4` can satisfy `εδc ≤ τ²` when `1/16 < εδc`
(the mechanism of `not_cor438442`, in isolation). -/
theorem no_tau_of_gt442 {ε δc τ : ℝ} (hτ : τ ≤ 1 / 4) (hτnn : 0 ≤ τ)
    (hgt : 1 / 16 < ε * δc) : ¬ ε * δc ≤ τ ^ 2 := by
  intro hle
  have hsq : τ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hτnn hτ 2
  norm_num at hsq
  linarith

/-! ## §3. Normalisation wrappers for `relCoeff264` -/

/-- `relCoeff264 A χ` unfolded: `(card A)⁻¹ * ∑ x∈A, conj (χ x)`. -/
theorem relCoeff264_apply442 {A : Finset G} (hA : A.Nonempty)
    (χ : AddChar G ℂ) :
    relCoeff264 A χ =
      ((A.card : ℂ))⁻¹ * ∑ x ∈ A, (starRingEnd ℂ) (χ x) :=
  fourierCoeff_densityOfSubset_apply hA χ

/-- Parseval for `relCoeff264`: `∑χ ‖relCoeff264 A χ‖² = card G / card A`. -/
theorem sum_relCoeff_sq442 {A : Finset G} (hA : A.Nonempty) :
    (∑ χ : AddChar G ℂ, ‖relCoeff264 A χ‖ ^ 2) =
      (Fintype.card G : ℝ) / (A.card : ℝ) :=
  sum_norm_fourierCoeff_density_sq127 hA

/-- `‖relCoeff264 A χ‖ ≤ 1` for nonempty `A`. -/
theorem norm_relCoeff_le442 {A : Finset G} (hA : A.Nonempty)
    (χ : AddChar G ℂ) : ‖relCoeff264 A χ‖ ≤ 1 :=
  norm_fourierCoeff_densityOfSubset_le_one hA χ

/-- Chang's bound in `relCoeff264` form (constant `2`, argument
`card G / card A`): a dissociated subset of the `η`-large spectrum. -/
theorem chang_card_bound442 {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ)
    {η : ℝ} (hη : 0 ≤ η) (hspec : ∀ γ ∈ σ, η ≤ ‖relCoeff264 A γ‖) :
    (σ.card : ℝ) * η ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) :=
  card_mul_sq_le_two_mul_log_of_dissociated hA hdis hη hspec

/-- Conjugate of a relative coefficient is the character average:
`conj (relCoeff264 A χ) = (card A)⁻¹ * ∑ x∈A, χ x`. -/
theorem conj_relCoeff442 {A : Finset G} (hA : A.Nonempty)
    (χ : AddChar G ℂ) :
    (starRingEnd ℂ) (relCoeff264 A χ) =
      ((A.card : ℂ))⁻¹ * ∑ x ∈ A, χ x := by
  rw [relCoeff264_apply442 hA]
  simp [map_sum]

/-- `∑ x∈A, χ x = (card A) * conj (relCoeff264 A χ)`. -/
theorem sum_char_eq442 {A : Finset G} (hA : A.Nonempty)
    (χ : AddChar G ℂ) :
    (∑ x ∈ A, χ x) = (A.card : ℂ) * (starRingEnd ℂ) (relCoeff264 A χ) := by
  have hAc : ((A.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  rw [conj_relCoeff442 hA]
  field_simp [hAc]

/-! ## §4. The Cor438 discrepancy in Fourier form (exact identity) -/

/-- Indicator function of a finset, complex-valued. -/
noncomputable def ind442 (W : Finset G) : G → ℂ :=
  fun z => if z ∈ W then 1 else 0

/-- The Cor438 normalised discrepancy, with `B` the Bohr finset
(`γ_W = |W|/|B|`), verbatim the LHS of `hDisc` in `Cor438`. -/
noncomputable def discNorm442 (B W X' T : Finset G) : ℝ :=
  (∑ x ∈ T, ∑ y ∈ X',
      if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
    (((T.card : ℝ)) * ((X'.card : ℝ)))

/-- `fourierCoeff (1_W) χ = (|W|/card G) * relCoeff264 W χ`. -/
theorem fourierCoeff_ind442 {W : Finset G} (hW : W.Nonempty)
    (χ : AddChar G ℂ) :
    fourierCoeff (ind442 W) χ =
      ((W.card : ℂ) / (Fintype.card G : ℂ)) * relCoeff264 W χ := by
  have hWc : ((W.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hW).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ z, ind442 W z * (starRingEnd ℂ) (χ z)) =
      ∑ z ∈ W, (starRingEnd ℂ) (χ z) := by
    calc (∑ z, ind442 W z * (starRingEnd ℂ) (χ z))
        = ∑ z, (if z ∈ W then (starRingEnd ℂ) (χ z) else 0) :=
          Finset.sum_congr rfl fun z _ => by
            by_cases hz : z ∈ W <;> simp [ind442, hz]
      _ = ∑ z ∈ W, (starRingEnd ℂ) (χ z) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [relCoeff264_apply442 hW]
  unfold fourierCoeff
  rw [hsum]
  field_simp [hWc, hNc]

/-- Unnormalised convolution count in Fourier form. -/
theorem sum_ind442_eq442 {W X' T : Finset G} :
    (∑ x ∈ T, ∑ y ∈ X', ind442 W (x + y)) =
      ∑ χ, fourierCoeff (ind442 W) χ *
        (∑ x ∈ T, χ x) * (∑ y ∈ X', χ y) := by
  calc (∑ x ∈ T, ∑ y ∈ X', ind442 W (x + y))
      = ∑ x ∈ T, ∑ y ∈ X', ∑ χ,
          fourierCoeff (ind442 W) χ * (χ x * χ y) := by
        refine Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => ?_
        rw [fourier_inversion (ind442 W) (x + y)]
        exact Finset.sum_congr rfl fun χ _ => by
          rw [AddChar.map_add_eq_mul]
    _ = ∑ x ∈ T, ∑ χ, ∑ y ∈ X',
          fourierCoeff (ind442 W) χ * (χ x * χ y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ χ, ∑ x ∈ T, ∑ y ∈ X',
          fourierCoeff (ind442 W) χ * (χ x * χ y) := Finset.sum_comm
    _ = ∑ χ, fourierCoeff (ind442 W) χ *
          (∑ x ∈ T, χ x) * (∑ y ∈ X', χ y) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        calc (∑ x ∈ T, ∑ y ∈ X',
              fourierCoeff (ind442 W) χ * (χ x * χ y))
            = ∑ x ∈ T, ∑ y ∈ X',
                (fourierCoeff (ind442 W) χ * χ x) * χ y :=
              Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun y _ => by ring
          _ = (∑ x ∈ T, fourierCoeff (ind442 W) χ * χ x) *
                (∑ y ∈ X', χ y) := by rw [Finset.sum_mul_sum]
          _ = fourierCoeff (ind442 W) χ *
                (∑ x ∈ T, χ x) * (∑ y ∈ X', χ y) := by
              rw [← Finset.mul_sum]

/-- **Exact Fourier identity for the Cor438 discrepancy:**
`D = (|B|/card G) · ∑χ rel_W(χ)·conj(rel_T(χ))·conj(rel_{X'}(χ))`.
The `χ = 0` term is `|B|/card G`, not `1`. -/
theorem discNorm442_eq442 {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) :
    ((discNorm442 B W X' T : ℝ) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        ∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) := by
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hWc : ((W.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hW).ne'
  have hXc : ((X'.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hX').ne'
  have hTc : ((T.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have hsumcast : (∑ x ∈ T, ∑ y ∈ X',
        ((if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0 : ℝ) : ℂ)) =
      (((W.card : ℂ) / (B.card : ℂ)))⁻¹ *
        (∑ x ∈ T, ∑ y ∈ X', ind442 W (x + y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : x + y ∈ W <;> simp [h, ind442]
  have hcast : ((discNorm442 B W X' T : ℝ) : ℂ) =
      ((((W.card : ℂ) / (B.card : ℂ)))⁻¹ *
        (∑ x ∈ T, ∑ y ∈ X', ind442 W (x + y))) /
        (((T.card : ℂ)) * ((X'.card : ℂ))) := by
    unfold discNorm442
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [hsumcast]
  rw [hcast, sum_ind442_eq442]
  have hfactor : (∑ χ, fourierCoeff (ind442 W) χ *
        (∑ x ∈ T, χ x) * (∑ y ∈ X', χ y)) =
      (((W.card : ℂ)) * ((T.card : ℂ)) * ((X'.card : ℂ)) /
        (Fintype.card G : ℂ)) *
        ∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [fourierCoeff_ind442 hW, sum_char_eq442 hT, sum_char_eq442 hX']
    ring
  rw [hfactor]
  push_cast
  field_simp [hBc, hWc, hTc, hXc, hNc]

/-! ## §5. From a mass bound to a multiplied density bound (real algebra) -/

/-- If `((N/B)·Δ)² ≤ (N/√(T·X))²·A` then `Δ²·(T·X) ≤ B²·A`. -/
theorem mul_bound_of_mass442 {N B T X Δ A : ℝ}
    (hN : 0 < N) (hB : 0 < B) (hT : 0 < T) (hX : 0 < X)
    (h : ((N / B) * Δ) ^ 2 ≤ (N / Real.sqrt (T * X)) ^ 2 * A) :
    Δ ^ 2 * (T * X) ≤ B ^ 2 * A := by
  have hM : (N / Real.sqrt (T * X)) ^ 2 = N ^ 2 / (T * X) := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hT.le hX.le)]
  rw [hM] at h
  have hmul := mul_le_mul_of_nonneg_left h
    (show (0 : ℝ) ≤ B ^ 2 * (T * X) by positivity)
  have e1 : B ^ 2 * (T * X) * ((N / B) * Δ) ^ 2 = N ^ 2 * (Δ ^ 2 * (T * X)) := by
    field_simp [hB.ne']
  have e2 : B ^ 2 * (T * X) * (N ^ 2 / (T * X) * A) = N ^ 2 * (B ^ 2 * A) := by
    field_simp [hT.ne', hX.ne']
  rw [e1, e2] at hmul
  exact (mul_le_mul_iff_right₀ (pow_pos hN 2)).mp hmul

/-! ## §6. Deviation extraction at the endpoint `W` -/

/-- **Deviation extraction:** if `Δ ≤ |D - |B|/card G|` for the Cor438
discrepancy `D = discNorm442 B W X' T` (`B = Bohr(Γ,ρ)`), then some
`χ ≠ 0` has `Δ²·(|T|·|X'|) ≤ |B|²·‖relCoeff264 W χ‖²`.
Proof: `discNorm442_eq442`, remove the trivial term, apply
`scalar_exists_of_mass442` with `b₁ = rel_T`, `b₂ = rel_{X'}`,
`a = rel_W`, and mass bound `sum_norm_mul_norm_fourier_le`. -/
theorem exists_large_relCoeff_of_deviation442 {Γ : Finset (AddChar G ℂ)}
    {ρ : ℝ} (hρ0 : 0 < ρ) {W X' T : Finset G}
    (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    (hs : (Finset.univ.erase (0 : AddChar G ℂ)).Nonempty)
    {Δ : ℝ} (hΔnn : 0 ≤ Δ)
    (hΔ : Δ ≤ |discNorm442 (bohrSet Γ ρ) W X' T -
      ((bohrSet Γ ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      Δ ^ 2 * (((T.card : ℝ)) * ((X'.card : ℝ))) ≤
        ((bohrSet Γ ρ).card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := by
  classical
  set B := bohrSet Γ ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hBne).ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  -- Remove the trivial character from the Fourier identity.
  have hsplit : (∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ)) =
      1 + ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) := by
    have h := Finset.add_sum_erase Finset.univ
      (fun χ : AddChar G ℂ => relCoeff264 W χ *
        (starRingEnd ℂ) (relCoeff264 T χ) *
        (starRingEnd ℂ) (relCoeff264 X' χ)) (Finset.mem_univ 0)
    rw [← h]
    simp [relCoeff264_zero hW, relCoeff264_zero hT, relCoeff264_zero hX']
  have hsum_s : (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ) =
      (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
        (((discNorm442 B W X' T : ℝ) : ℂ) -
          (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
    have hterm : ∀ χ : AddChar G ℂ,
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            relCoeff264 W χ =
          relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
            (starRingEnd ℂ) (relCoeff264 X' χ) := by
      intro χ
      rw [map_mul]; ring
    calc (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
          (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
            relCoeff264 W χ)
        = ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
            relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
              (starRingEnd ℂ) (relCoeff264 X' χ) :=
          Finset.sum_congr rfl fun χ _ => hterm χ
      _ = (∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
              (starRingEnd ℂ) (relCoeff264 X' χ)) - 1 := by
            rw [hsplit]; simp
      _ = (((Fintype.card G : ℂ)) / ((B.card : ℂ))) *
            (((discNorm442 B W X' T : ℝ) : ℂ) -
              (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) := by
            rw [discNorm442_eq442 hBne hW hX' hT]
            field_simp [hBc, hNc]
  have hnorm : ‖∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        |discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ)| := by
    rw [hsum_s, norm_mul]
    have hpre : ‖((Fintype.card G : ℂ)) / ((B.card : ℂ))‖ =
        (Fintype.card G : ℝ) / (B.card : ℝ) := by simp
    have hsub : (((discNorm442 B W X' T : ℝ) : ℂ) -
        (((B.card : ℂ)) / ((Fintype.card G : ℂ)))) =
        (((discNorm442 B W X' T - (B.card : ℝ) / (Fintype.card G : ℝ) : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hpre, hsub, Complex.norm_real, Real.norm_eq_abs]
  have hLe : ((Fintype.card G : ℝ) / (B.card : ℝ)) * Δ ≤
      ‖∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hΔ
      (div_nonneg hNpos.le hBpos.le)
  have hMass : (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) ?_) ?_
    · intro χ _ _
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact sum_norm_mul_norm_fourier_le hT hX'
  obtain ⟨χ, hχs, hχbound⟩ := scalar_exists_of_mass442 hs
    (mul_nonneg (div_nonneg hNpos.le hBpos.le) hΔnn) hLe hMass
  have hχne : χ ≠ 0 := (Finset.mem_erase.mp hχs).1
  refine ⟨χ, hχne, ?_⟩
  have hfinal := mul_bound_of_mass442 hNpos hBpos hTpos hX'pos hχbound
  exact hfinal

/-! ## §7. Corrected Cor442: active character at endpoint `W` -/

/-- **Corrected Cor442 (`cor442_proved`).**  With `B = Bohr(Γ,ρ)`
(regularity and `Γ` nonempty are carried for compatibility with
`Cor438`/`gain438`; the extraction needs only `0 < ρ`), carrier
`T ⊆ B` of density `δB ≤ |T|/|B|`, endpoint densities `α` for `W`
and `X'`, and the **out-of-span** Fourier discrepancy bound
`ε·(card G/|B|) ≤ ‖∑_{χ∉spanΓ} conj(rel_Tχ·rel_{X'}χ)·rel_Wχ‖`,
there is an active `χ` (`∃ y ∈ coordKer γ, χ y ≠ 1`) and
`τE = min ‖relCoeff264 W χ‖ (1/4)` with `0 < τE ≤ 1/4`,
`τE ≤ ‖relCoeff264 W χ‖`, and
`min (ε²·α·δB) (1/16) ≤ τE²`.
This is the sharp form available from triangle inequality + spectral
mass (Beker A.5 (19)) in the in-tree normalisations; the verbatim
`εδc ≤ τE²` of `Cor438` does not follow (see
`scalar_obstruction442`) and is false as quantified
(`not_cor438442`). -/
theorem cor442_proved {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hX'sub : X' ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hTsub : T ⊆ bohrSet (Finset.univ.image γ) ρ)
    {α δB ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hδB : 0 < δB)
    (hWdens : α ≤ (W.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hX'dens : α ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hOut : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * ε ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (ε ^ 2 * α * δB) (1 / 16) ≤ τE ^ 2 ∧
      W.Nonempty ∧ W ⊆ bohrSet (Finset.univ.image γ) ρ := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hMass : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) ?_) ?_
    · intro χ _ _
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact sum_norm_mul_norm_fourier_le hT hX'
  have hLnn : (0 : ℝ) ≤ ((Fintype.card G : ℝ) / (B.card : ℝ)) * ε :=
    mul_nonneg (div_nonneg hNpos.le hBpos.le) hε.le
  obtain ⟨χ, hχs, hχbound⟩ := scalar_exists_of_mass442 hsout hLnn hOut hMass
  have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχs).2
  have hact : ∃ y ∈ coordKer γ, χ y ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    exact hχout (mem_spanChars268.mpr hcon)
  have hmul := mul_bound_of_mass442 hNpos hBpos hTpos hX'pos hχbound
  -- Density substitution: `ε²αδB ≤ ‖rel_W χ‖²`.
  have hαB : α * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hX'dens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hprod : (α * (B.card : ℝ)) * (δB * (B.card : ℝ)) ≤
      (X'.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hαB hδB' (mul_nonneg hδB.le hBpos.le) hX'pos.le
  have hprodε : (ε ^ 2 * α * δB) * (B.card : ℝ) ^ 2 ≤
      ε ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by
    calc (ε ^ 2 * α * δB) * (B.card : ℝ) ^ 2
        = ε ^ 2 * ((α * (B.card : ℝ)) * (δB * (B.card : ℝ))) := by ring
      _ ≤ ε ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg ε)
      _ = ε ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by ring
  have hrelbound : ε ^ 2 * α * δB ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have hle : (ε ^ 2 * α * δB) * (B.card : ℝ) ^ 2 ≤
        ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by
      refine le_trans hprodε ?_
      calc ε ^ 2 * ((T.card : ℝ) * (X'.card : ℝ))
          ≤ (B.card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hmul
        _ = ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by ring
    exact (mul_le_mul_iff_left₀ (pow_pos hBpos 2)).mp hle
  have hpos2 : (0 : ℝ) < ε ^ 2 * α * δB :=
    mul_pos (mul_pos (pow_pos hε 2) hα) hδB
  have hrelpos : 0 < ‖relCoeff264 W χ‖ := by
    by_contra hc
    push_neg at hc
    have hz : ‖relCoeff264 W χ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [hz] at hrelbound
    simp at hrelbound
    linarith
  refine ⟨χ, min ‖relCoeff264 W χ‖ (1 / 4), hact,
    lt_min hrelpos (by norm_num), min_le_right _ _, min_le_left _ _, ?_,
    hW, hWsub⟩
  rcases le_total ‖relCoeff264 W χ‖ (1 / 4 : ℝ) with hle | hle
  · rw [min_eq_left hle]
    exact le_trans (min_le_left _ _) hrelbound
  · rw [min_eq_right hle]
    calc min (ε ^ 2 * α * δB) (1 / 16 : ℝ) ≤ 1 / 16 := min_le_right _ _
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num

end Erdos787Analytic.Sub446Cor

#print axioms Erdos787Analytic.Sub446Cor.not_cor438442
#print axioms Erdos787Analytic.Sub446Cor.scalar_obstruction442
#print axioms Erdos787Analytic.Sub446Cor.discNorm442_eq442
#print axioms Erdos787Analytic.Sub446Cor.exists_large_relCoeff_of_deviation442
#print axioms Erdos787Analytic.Sub446Cor.cor442_proved
