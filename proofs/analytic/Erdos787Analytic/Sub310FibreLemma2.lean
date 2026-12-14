import Erdos787Analytic.Sub300RelTransfer
import Erdos787Analytic.Sub306FibreLemma

/-!
# Sub267 — corrected fibre-conditional-mean lemma (267)

Repair of `FibreConditionalMeanLemma265` (Sub300 §E), which is false
as stated (Sub306: at `G = Fin 18 → ZMod 4`, `γ = coordChar`,
`ρ = 3/2`, `S = X = {0,1}¹⁸`, all hypotheses hold but
`coordKer γ = {0}`, so no active `χ` exists).

This scratch defines `FibreConditionalMeanLemma267 c₀ c₁`, which adds
to the 265 setup, for a **given** character `χ`:

* (i) activity as a hypothesis: `χ` is active
  (`∃ y ∈ coordKer γ, χ y ≠ 1`) and `0 < τ₀ ≤ 1/4` with
  `τ₀ ≤ ‖relCoeff264 X χ‖`;
* (ii) the fibre link: `∃ x₀, X = (S ∩ (x₀ + B)) − x₀` where
  `B = Bohr(Γ, ρ)`, `Γ = univ.image γ`;
* (iii-Q) `c₁ ≤ (|X|/|S|) · τ₀² / 2` (the exact quantity the
  `Q`-transfer below produces; at `c₁ = 1/32` this is
  `(|X|/|S|) · τ₀² ≥ 1/16`);
* (iii-V) the relative second-moment lower bound `hVrel`:
  for every regular `ρ' ∈ [floor265, 2·floor265]`,
  `(|G|/|B|)(1+c₀) ≤ ∑_ψ ‖relCoeff264 X ψ‖² ‖μ̂_{B'}ψ‖²`,
  `B' = Bohr(insert χ Γ, ρ')`.

Under these, the lemma is proved: `τ := τ₀`; the `Q` clause by
Jensen for the piece `A = S ∩ (x₀+B)` plus the fibre-saturation
transfer `Q_γ(μ_A,χ) ≤ (|S|/|X|) Q_γ(μ_S,χ)` (§D below, using (ii));
the density clause by the diagonal Parseval second moment
`exists_dens_ge_alpha_mul_sum127` applied to `X` (not `S`) plus the
translate transfer `dens127 X B' x' ≤ dens127 S B' (x₀+x')` (§F,
using (ii) directly).

What is NOT proved: that (i), (iii-Q), (iii-V) follow from
`¬dom^B(X)`.  The `ψ = 0, χ` diagonal terms only give
`∑ ≥ 1 + τ₀²/4` (`one_add_le_sum_mu_sq127` + closeness
`‖μ̂_{B'}χ‖ ≥ 1/2`), far below `(|G|/|B|)(1+c₀)`; the missing mass
is the span-Γ part of relative Parseval — the triple-sum/modelling
input flagged in Sub300 §E.  So 267 is the corrected *interface*:
265's conclusions are proved from the intended-configuration
hypotheses, and §H verifies the Sub306 counterexample violates (i)
(while, notably, it *satisfies* (ii) with `x₀ = 0`).

Namespace `Erdos787Analytic.Sub310FibreLemma2`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma

namespace Erdos787Analytic.Sub310FibreLemma2

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. The clean floor: positivity and `≤ ρ/32` -/

/-- Bounds for `floor265`: `0 < floor ≤ ρ/32`, under `0 < ρ`,
`0 < |Γ|`, `0 < τ ≤ 1/4`, nonempty `X ⊆ Bohr(Γ,ρ)`.  Same estimates
as Sub300 §B (`exists_regular_ge_floor265`), extracted. -/
theorem floor265_bounds267 {Γ : Finset (AddChar G ℂ)} {ρ τ : ℝ} {X : Finset G}
    (hρ0 : 0 < ρ) (hdpos : 0 < (Γ.card : ℝ))
    (hτ0 : 0 < τ) (hτ14 : τ ≤ 1 / 4) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet Γ ρ) :
    0 < floor265 Γ ρ τ X ∧ floor265 Γ ρ τ X ≤ ρ / 32 := by
  classical
  set B := bohrSet Γ ρ with hBdef
  set T : ℝ := 2 * Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) +
    2 * Real.log 2 with hTdef
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hXleB : (X.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hXB
  have hratio : (1 : ℝ) ≤ (2 * (B.card : ℝ)) / (X.card : ℝ) := by
    rw [one_le_div hXpos]
    linarith [hXleB]
  have hTnn : 0 ≤ T := by
    have h1 : 0 ≤ Real.log ((2 * (B.card : ℝ)) / (X.card : ℝ)) :=
      Real.log_nonneg hratio
    have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    rw [hTdef]
    linarith [h1, h2]
  have hd1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : 0 < Γ.card := by exact_mod_cast hdpos
    exact_mod_cast h1
  have hΓsq : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 := by nlinarith [hd1, hdpos]
  have hprod : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 * (1 + T) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Γ.card : ℝ) ^ 2 * (1 + T) :=
          mul_le_mul hΓsq (by linarith [hTnn] : (1 : ℝ) ≤ 1 + T)
            zero_le_one (by linarith [hΓsq] : (0 : ℝ) ≤ (Γ.card : ℝ) ^ 2)
  have hden_ge : (1 : ℝ) ≤ 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
    calc (1 : ℝ) ≤ 1000000 * (1 : ℝ) := by norm_num
      _ ≤ 1000000 * ((Γ.card : ℝ) ^ 2 * (1 + T)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by ring
  have hden_pos : 0 < 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) :=
    lt_of_lt_of_le zero_lt_one hden_ge
  have hFdef : floor265 Γ ρ τ X =
      (ρ * (1 / 2) * τ ^ 2) / (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T)) := rfl
  have hnum_pos : 0 < ρ * (1 / 2) * τ ^ 2 :=
    mul_pos (mul_pos hρ0 (by norm_num)) (pow_pos hτ0 2)
  have hFpos : 0 < floor265 Γ ρ τ X := by
    rw [hFdef]
    exact div_pos hnum_pos hden_pos
  have hτsq : τ ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ hτ0.le hτ14 2
    have e : ((1 / 4 : ℝ)) ^ 2 = 1 / 16 := by norm_num
    rwa [e] at h
  have hnumle : ρ * (1 / 2) * τ ^ 2 ≤ ρ / 32 := by
    calc ρ * (1 / 2) * τ ^ 2 ≤ ρ * (1 / 2) * (1 / 16) :=
          mul_le_mul_of_nonneg_left hτsq
            (mul_nonneg hρ0.le (by norm_num))
      _ = ρ / 32 := by ring
  have hFle : floor265 Γ ρ τ X ≤ ρ / 32 := by
    rw [hFdef]
    calc (ρ * (1 / 2) * τ ^ 2) / (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T))
        ≤ ρ * (1 / 2) * τ ^ 2 :=
          div_le_self hnum_pos.le hden_ge
      _ ≤ ρ / 32 := hnumle
  exact ⟨hFpos, hFle⟩

/-! ## §B. Fourier coefficients under translation -/

/-- Translation invariance of `‖μ̂_· χ‖`: for `A = X.image (· + x₀)`
in the form `fun t => x₀ + t`, `‖μ̂_A χ‖ = ‖μ̂_X χ‖` (phase `χ x₀`). -/
theorem norm_fourierCoeff_translate267 {X : Finset G} (hX : X.Nonempty)
    {x0 : G} (χ : AddChar G ℂ) :
    ‖fourierCoeff (densityOfSubset (X.image (fun t => x0 + t))) χ‖ =
      ‖fourierCoeff (densityOfSubset X) χ‖ := by
  classical
  have hne : (X.image (fun t => x0 + t)).Nonempty := hX.image _
  have hinj : ∀ a ∈ X, ∀ b ∈ X, (fun t => x0 + t) a = (fun t => x0 + t) b →
      a = b := fun a _ b _ h => add_left_cancel h
  have hcard : (X.image (fun t => x0 + t)).card = X.card :=
    Finset.card_image_of_injOn hinj
  have hsum : (∑ a ∈ X.image (fun t => x0 + t), (starRingEnd ℂ) (χ a)) =
      (starRingEnd ℂ) (χ x0) * ∑ t ∈ X, (starRingEnd ℂ) (χ t) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    show (starRingEnd ℂ) (χ (x0 + t)) =
      (starRingEnd ℂ) (χ x0) * (starRingEnd ℂ) (χ t)
    rw [AddChar.map_add_eq_mul, map_mul]
  rw [fourierCoeff_densityOfSubset_apply hne,
    fourierCoeff_densityOfSubset_apply hX, hcard, hsum]
  simp [norm_mul, Complex.norm_conj, AddChar.norm_apply]

/-! ## §C. Fibre saturation of Bohr translates -/

/-- `x₀ + B` is a union of `Φ_γ`-fibres: if `a₀ ∈ x₀ + B` and
`Φ_γ i = Φ_γ a₀`, then `i ∈ x₀ + B`.  (Condition `i − x₀ ∈ B`
depends only on `Φ_γ i`, since `γⱼ(i − x₀) = γⱼ(a₀ − x₀)`.) -/
theorem mem_translate_bohr_of_coordMapImage_eq267 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {ρ : ℝ} {x0 i a0 : G}
    (ha0 : a0 ∈ (bohrSet (Finset.univ.image γ) ρ).image (fun b => x0 + b))
    (hΦ : coordMapImage γ i = coordMapImage γ a0) :
    i ∈ (bohrSet (Finset.univ.image γ) ρ).image (fun b => x0 + b) := by
  classical
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha0
  have hb' : a0 - x0 ∈ bohrSet (Finset.univ.image γ) ρ := by
    rw [← hba]
    have heq : x0 + b - x0 = b := by abel
    rw [heq]
    exact hb
  refine Finset.mem_image.mpr ⟨i - x0, ?_, by abel⟩
  rw [mem_bohrSet] at hb' ⊢
  intro ψ hψ
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hψ
  have hγ : γ j i = γ j a0 := by
    have h := congrFun (congrArg Subtype.val hΦ) j
    simpa [coordMapImage_apply, coordMap] using h
  have heq : γ j (i - x0) = γ j (a0 - x0) := by
    rw [AddChar.map_sub_eq_div, AddChar.map_sub_eq_div, hγ]
  rw [heq]
  exact hb' (γ j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

/-! ## §D. `Q`-transfer from the piece `A = S ∩ (x₀+B)` to `S` -/

/-- Fibre sums of the uniform-on-`A` distribution over one fibre
`Fv`: total mass. -/
theorem sum_uniform_filter_eq267 {A : Finset G} (hA : A.Nonempty)
    (Fv : Finset G) :
    (∑ i ∈ Fv, (if i ∈ A then ((A.card : ℝ))⁻¹ else 0)) =
      ((Fv ∩ A).card : ℝ) * ((A.card : ℝ))⁻¹ := by
  classical
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]

/-- Fibre sums of the uniform-on-`A` distribution: complex numerator. -/
theorem sum_uniform_filter_conj_eq267 {A : Finset G} (hA : A.Nonempty)
    (Fv : Finset G) (χ : AddChar G ℂ) :
    (∑ i ∈ Fv, (((if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) : ℂ) *
        (starRingEnd ℂ) (χ i)) =
      (((A.card : ℝ)) : ℂ)⁻¹ * ∑ i ∈ Fv ∩ A, (starRingEnd ℂ) (χ i) := by
  classical
  have hterm : ∀ i : G,
      (((if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) : ℂ) *
          (starRingEnd ℂ) (χ i) =
        if i ∈ A then (((A.card : ℝ)) : ℂ)⁻¹ * (starRingEnd ℂ) (χ i)
        else 0 := by
    intro i
    by_cases hi : i ∈ A <;> simp [hi]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_mem,
    Finset.mul_sum]

/-- Conditional-mean ratio over a nonempty fibre piece. -/
theorem condRatio_eq267 {A : Finset G} (hA : A.Nonempty)
    (Fv : Finset G) (hFv : (Fv ∩ A).Nonempty) (χ : AddChar G ℂ) :
    (∑ i ∈ Fv, (((if i ∈ A then ((A.card : ℝ))⁻¹ else 0 : ℝ)) : ℂ) *
        (starRingEnd ℂ) (χ i)) /
      (((∑ i ∈ Fv, (if i ∈ A then ((A.card : ℝ))⁻¹ else 0)) : ℝ) : ℂ) =
      (∑ i ∈ Fv ∩ A, (starRingEnd ℂ) (χ i)) /
        (((Fv ∩ A).card : ℝ) : ℂ) := by
  classical
  have hA0 : ((A.card : ℝ) : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hA
    exact_mod_cast h.ne'
  have hc0 : (((Fv ∩ A).card : ℝ) : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < ((Fv ∩ A).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hFv
    exact_mod_cast h.ne'
  rw [sum_uniform_filter_conj_eq267 hA Fv χ, sum_uniform_filter_eq267 hA Fv]
  push_cast
  field_simp [hA0, hc0]
  exact mul_div_mul_left _ _
    (by exact_mod_cast (Finset.card_pos.mpr hA).ne')

/-- **Piece `Q`-transfer.**  With `A = S ∩ (x₀ + B)` (a union of
`Φ_γ`-fibres intersected with `S`, by §C),
`Q_γ(μ_A,χ) ≤ (|S|/|A|) · Q_γ(μ_S,χ)`: termwise over fibres, the
`A`-term equals `(|S|/|A|)` times the `S`-term when the fibre meets
`A` (same conditional mean, masses scaled by `|S|/|A|`), and is `0`
otherwise. -/
theorem condMeanSq_piece_le267 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    {S A : Finset G} {x0 : G}
    (hS : S.Nonempty) (hAne : A.Nonempty)
    (hAdef : A = S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b))
    (χ : AddChar G ℂ) :
    condMeanSq264 γ (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0) χ ≤
      ((S.card : ℝ) / (A.card : ℝ)) *
        condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ := by
  classical
  have hfactor : (0 : ℝ) ≤ (S.card : ℝ) / (A.card : ℝ) := by positivity
  have hQ : ∀ (T : Finset G) (p : G → ℝ),
      condMeanSq264 γ p χ =
        ∑ v, (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
          ‖(∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v),
              (p i : ℂ) * (starRingEnd ℂ) (χ i)) /
            (((∑ i ∈ Finset.univ.filter
                (fun i => coordMapImage γ i = v), p i : ℝ)) : ℂ)‖ ^ 2 :=
    fun T p => rfl
  rw [hQ A _, hQ S _, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  set Fv : Finset G := Finset.univ.filter
    (fun i => coordMapImage γ i = v) with hFvdef
  by_cases hne : (Fv ∩ A).Nonempty
  · -- Fibre meets A: saturation gives Fv ∩ A = Fv ∩ S.
    obtain ⟨a0, ha0⟩ := hne
    have ha0A : a0 ∈ A := Finset.mem_inter.mp ha0 |>.2
    have ha0Fv : a0 ∈ Fv := Finset.mem_inter.mp ha0 |>.1
    have ha0Im : a0 ∈ (bohrSet (Finset.univ.image γ) ρ).image
        (fun b => x0 + b) := by
      rw [hAdef] at ha0A
      exact Finset.mem_inter.mp ha0A |>.2
    have hFvsub : Fv ⊆ (bohrSet (Finset.univ.image γ) ρ).image
        (fun b => x0 + b) := by
      intro i hi
      have hΦi : coordMapImage γ i = v := (Finset.mem_filter.mp hi).2
      have hΦa0 : coordMapImage γ a0 = v := (Finset.mem_filter.mp ha0Fv).2
      exact mem_translate_bohr_of_coordMapImage_eq267 ha0Im (by rw [hΦi, hΦa0])
    have hFAeq : Fv ∩ A = Fv ∩ S := by
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hiF, hiA⟩
        refine ⟨hiF, ?_⟩
        rw [hAdef] at hiA
        exact Finset.mem_inter.mp hiA |>.1
      · rintro ⟨hiF, hiS⟩
        refine ⟨hiF, ?_⟩
        rw [hAdef]
        exact Finset.mem_inter.mpr ⟨hiS, hFvsub hiF⟩
    have hneS : (Fv ∩ S).Nonempty := by
      rw [← hFAeq]
      exact ⟨a0, ha0⟩
    have hratioA := condRatio_eq267 hAne Fv ⟨a0, ha0⟩ χ
    have hratioS := condRatio_eq267 hS Fv hneS χ
    rw [hratioA, hratioS,
      sum_uniform_filter_eq267 hAne Fv, sum_uniform_filter_eq267 hS Fv,
      ← hFAeq]
    apply le_of_eq
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hS
    have hApos : (0 : ℝ) < (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hAne
    field_simp [hSpos.ne', hApos.ne']
  · -- Fibre misses A: LHS term is 0.
    have hempty : Fv ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsumA0 : (∑ i ∈ Fv, (if i ∈ A then ((A.card : ℝ))⁻¹ else 0)) = 0 := by
      rw [sum_uniform_filter_eq267 hAne Fv, hempty]
      simp
    rw [hsumA0]
    simp only [zero_mul, zero_le]
    exact mul_nonneg hfactor
      (mul_nonneg (Finset.sum_nonneg fun i _ => uniformSubset_nonneg i)
        (pow_nonneg (norm_nonneg _) 2))

/-! ## §E. `Q_γ(μ_S,χ) ≥ (|X|/|S|) τ₀²` from the link -/

/-- **Q lower bound from the fibre link.**  Given
`X = (S ∩ (x₀+B)) − x₀`, active data is not even needed here:
`‖μ̂_Xχ‖ = ‖μ̂_Aχ‖` (translation, §B), Jensen
`‖μ̂_Aχ‖² ≤ Q_γ(μ_A,χ)` (Sub296), and the piece transfer (§D) give
`(|X|/|S|)·‖relCoeff264 X χ‖² ≤ Q_γ(μ_S,χ)`, hence the same with
`τ₀²` in place of `‖relCoeff‖²`. -/
theorem condMeanSq_ge_of_link267 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (χ : AddChar G ℂ) {τ0 : ℝ} (hτ0nn : 0 ≤ τ0)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 ≤
      condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ := by
  classical
  obtain ⟨x0, hx0eq⟩ := hlink
  set A : Finset G := S ∩ (bohrSet (Finset.univ.image γ) ρ).image
    (fun b => x0 + b) with hAdef
  have hAne : A.Nonempty := by
    obtain ⟨t, ht⟩ := hX
    rw [hx0eq] at ht
    obtain ⟨a, ha, -⟩ := Finset.mem_image.mp ht
    exact ⟨a, ha⟩
  have hAcard : A.card = X.card := by
    rw [hx0eq]
    exact (Finset.card_image_of_injOn fun a _ b _ h => by
      have h2 := congrArg (fun z : G => z + x0) h
      simpa using h2).symm
  have hAX : A = X.image (fun t => x0 + t) := by
    ext a
    simp only [Finset.mem_image]
    constructor
    · intro ha
      refine ⟨a - x0, ?_, by abel⟩
      rw [hx0eq]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hx0eq] at ht
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp ht
      have heq : x0 + (s - x0) = s := by abel
      rw [← hst, heq]
      exact hs
  have hnormeq : ‖fourierCoeff (densityOfSubset A) χ‖ =
      ‖relCoeff264 X χ‖ := by
    rw [hAX]
    exact norm_fourierCoeff_translate267 hX χ
  have hJensen := norm_fourierCoeff_sq_le_condMeanSq264 (γ := γ) hAne χ
  have hpiece := condMeanSq_piece_le267 hS hAne hAdef χ
  have hratio_nn : (0 : ℝ) ≤ (X.card : ℝ) / (S.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hτsq : τ0 ^ 2 ≤ ‖fourierCoeff (densityOfSubset A) χ‖ ^ 2 := by
    rw [hnormeq]
    exact pow_le_pow_left₀ hτ0nn hτ0coeff 2
  have hstep1 : ((X.card : ℝ) / (S.card : ℝ)) * τ0 ^ 2 ≤
      ((X.card : ℝ) / (S.card : ℝ)) *
        condMeanSq264 γ (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0) χ :=
    le_trans (mul_le_mul_of_nonneg_left hτsq hratio_nn)
      (mul_le_mul_of_nonneg_left hJensen hratio_nn)
  have hstep2 : ((X.card : ℝ) / (S.card : ℝ)) *
        condMeanSq264 γ (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0) χ ≤
      condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ := by
    have hscaled := mul_le_mul_of_nonneg_left hpiece hratio_nn
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hS
    have hAcast : ((A.card : ℝ)) = (X.card : ℝ) := by exact_mod_cast hAcard
    have heq : ((X.card : ℝ) / (S.card : ℝ)) *
          (((S.card : ℝ) / (A.card : ℝ)) *
            condMeanSq264 γ
              (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ) =
        condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ := by
      rw [hAcast]
      have h1 : ((X.card : ℝ) / (S.card : ℝ)) *
          ((S.card : ℝ) / (X.card : ℝ)) = 1 := by
        rw [div_mul_div_comm, mul_comm ((X.card : ℝ)) ((S.card : ℝ))]
        exact div_self (mul_ne_zero hSpos.ne' hXpos.ne')
      rw [← mul_assoc, h1, one_mul]
    rw [heq] at hscaled
    exact hscaled
  exact le_trans hstep1 hstep2

/-! ## §F. Density transfer along the link -/

/-- `∀ t ∈ X, x₀ + t ∈ S` from the link form — the only consequence
of (ii) the density argument needs. -/
theorem mem_S_of_link267 {S X B : Finset G} {x0 : G}
    (hlink : X = (S ∩ B.image (fun b => x0 + b)).image (fun s => s - x0)) :
    ∀ t ∈ X, x0 + t ∈ S := by
  intro t ht
  rw [hlink] at ht
  obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
  have haS : a ∈ S := Finset.mem_inter.mp ha |>.1
  have heq : x0 + t = a := by
    rw [← hat]
    abel
  rw [heq]
  exact haS

/-- Translate comparison of `dens127`: `dens127 X B' x' ≤
dens127 S B' (x₀+x')`, via the injection `t ↦ x₀+t` from
`X ∩ (x'+B')` into `S ∩ ((x₀+x')+B')`. -/
theorem dens127_translate_le267 {S X B' : Finset G} {x0 : G}
    (hmem : ∀ t ∈ X, x0 + t ∈ S) (hB' : B'.Nonempty) (x' : G) :
    dens127 X B' x' ≤ dens127 S B' (x0 + x') := by
  classical
  have hcardpos : (0 : ℝ) < (B'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB'
  unfold dens127 d127
  rw [div_le_div_iff_of_pos_right hcardpos]
  have hle : (X ∩ B'.image (fun b => x' + b)).card ≤
      (S ∩ B'.image (fun b => (x0 + x') + b)).card := by
    refine Finset.card_le_card_of_injOn (f := fun t => x0 + t) ?_ ?_
    · intro t ht
      have htX : t ∈ X := Finset.mem_inter.mp ht |>.1
      have htIm : t ∈ B'.image (fun b => x' + b) :=
        Finset.mem_inter.mp ht |>.2
      obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp htIm
      refine Finset.mem_inter.mpr ⟨hmem t htX, ?_⟩
      refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
      show (x0 + x') + b = x0 + t
      rw [← hbt]
      abel
    · intro a _ b _ h
      exact add_left_cancel h
  exact_mod_cast hle

/-! ## §G. Closeness shadow: the diagonal `χ`-term alone is tiny -/

/-- `χ ≠ 0` from activity. -/
theorem ne_zero_of_active267 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : ∃ y ∈ coordKer γ, χ y ≠ 1) : χ ≠ 0 := by
  rintro rfl
  obtain ⟨y, -, hyχ⟩ := hχ
  exact hyχ (by simp)

/-- Diagonal lower bound for the relative second-moment sum:
`1 + τ₀²/4 ≤ ∑_ψ ‖relCoeff264 X ψ‖² ‖μ̂_{B'}ψ‖²` when
`ρ' ≤ 1/2` (so `‖μ̂_{B'}χ‖ ≥ 1/2` by Sub300 §A
`half_le_norm_fourierCoeff_bohr_insert265`) and `τ₀ ≤ ‖relCoeff X χ‖`.
This is unconditional — and it is *far* below the
`(|G|/|B|)(1+c₀)` that `hVrel` assumes: the gap is exactly the
span-Γ mass.  (Wrapper of in-tree `one_add_le_sum_mu_sq127`.) -/
theorem one_add_quarter_le_relSum267 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {X : Finset G} (hX : X.Nonempty) {χ : AddChar G ℂ}
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) {τ0 : ℝ} (hτ0nn : 0 ≤ τ0)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) {ρ' : ℝ}
    (hρ'nn : 0 ≤ ρ') (hρ'le : ρ' ≤ 1 / 2) :
    1 + τ0 ^ 2 / 4 ≤ ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset
        (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 := by
  classical
  have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hρ'nn⟩
  have hhalf := half_le_norm_fourierCoeff_bohr_insert265
    (Γ := Finset.univ.image γ) (χ := χ) (ρ' := ρ') hρ'nn hρ'le
  have hχterm : τ0 ^ 2 / 4 ≤
      ‖fourierCoeff (densityOfSubset X) χ‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ ^ 2 := by
    have h1 : τ0 ^ 2 ≤ ‖fourierCoeff (densityOfSubset X) χ‖ ^ 2 :=
      pow_le_pow_left₀ hτ0nn hτ0coeff 2
    have h2 : (1 / 4 : ℝ) ≤
        ‖fourierCoeff (densityOfSubset
          (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ ^ 2 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hhalf 2
      have e : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
      rwa [e] at h
    calc τ0 ^ 2 / 4 = τ0 ^ 2 * (1 / 4) := by ring
      _ ≤ ‖fourierCoeff (densityOfSubset X) χ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset
              (bohrSet (insert χ (Finset.univ.image γ)) ρ')) χ‖ ^ 2 :=
          mul_le_mul h1 h2 (by norm_num)
            (pow_nonneg (norm_nonneg _) 2)
  have hdiag := one_add_le_sum_mu_sq127 hX hB'ne
    (ne_zero_of_active267 hχact)
  -- `relCoeff264 X ψ` is definitionally `μ̂_X ψ`.
  change 1 + τ0 ^ 2 / 4 ≤ ∑ ψ : AddChar G ℂ,
    ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset
        (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2
  linarith [hdiag, hχterm]

/-- Entropy deficit direction (Sub300 §C verbatim wrapper):
`½Q ≤ log|χ(kerΦ_γ)| − ΔH` for active `χ`. -/
theorem half_condMeanSq_le_log_sub_entropy_diff267 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {χ : AddChar G ℂ}
    (hχ : ∃ y ∈ coordKer γ, χ y ≠ 1) {S : Finset G} (hS : S.Nonempty) :
    (1 / 2) * condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ ≤
      Real.log (((coordKer γ).image χ).card : ℝ) -
        (entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage (Fin.snoc γ χ) i = v),
              (if i ∈ S then ((S.card : ℝ))⁻¹ else 0 : ℝ)) -
          entropy (fun v => ∑ i ∈ Finset.univ.filter
              (fun i => coordMapImage γ i = v),
              (if i ∈ S then ((S.card : ℝ))⁻¹ else 0 : ℝ))) :=
  half_condMeanSq_le_log_sub_entropy_diff265 hχ hS

/-! ## §H. The corrected statements -/

/-- **Corrected fibre-conditional-mean lemma (267).**  The 265 setup
plus, for a given `χ`: (i) activity + `0 < τ₀ ≤ 1/4`,
`τ₀ ≤ ‖relCoeff264 X χ‖`; (ii) the fibre link
`X = (S ∩ (x₀+B)) − x₀`; (iii-Q) `c₁ ≤ (|X|/|S|)τ₀²/2`;
(iii-V) the relative second-moment bound `hVrel`.  Conclusion:
`τ := τ₀` works, with the same `Q` and density clauses as 265.
Note `hreg`/`hnd` are retained for compatibility with 264/265 but
are not used in the proof: they belong to the (unproved) step that
must *produce* (i)/(iii-V) from `¬dom`. -/
def FibreConditionalMeanLemma267 (c₀ c₁ : ℝ) : Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ))
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : c₁ ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2)
    (hVrel : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2),
    ∃ (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧
      c₁ ≤ condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2 ∧
      ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ X ≤ ρ' →
        ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ X →
        IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
        ∃ x' : G,
          ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
            dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x'

/-- **Proof of the corrected lemma.**  `τ := τ₀`.  `Q`-clause: §E
(`condMeanSq_ge_of_link267`) + (iii-Q).  Density clause: for each
regular `ρ'` in the interval, (iii-V) feeds the diagonal Parseval
second moment for `X`
(`exists_dens_ge_alpha_mul_sum127`, Sub127) giving a centre `x'`
with `dens127 X B' x' ≥ β(1+c₀)`, transported to `S` at `x₀+x'` by
§F (`dens127_translate_le267`). -/
theorem fibreConditionalMeanLemma267_proved (c₀ c₁ : ℝ) :
    FibreConditionalMeanLemma267 (G := G) c₀ c₁ := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB hnd χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink hc1le hVrel
  classical
  refine ⟨τ0, hχact, hτ0pos, hτ014, hτ0coeff, ?_, ?_⟩
  · -- Q clause: c₁ ≤ (|X|/|S|)τ₀²/2 ≤ Q/2.
    have hQlb := condMeanSq_ge_of_link267 hS hX hlink χ hτ0pos.le hτ0coeff
    linarith [hc1le, hQlb]
  · -- Density clause.
    intro ρ' hρ'ge hρ'le2F hreg'
    obtain ⟨x0, hx0eq⟩ := hlink
    have hmemS : ∀ t ∈ X, x0 + t ∈ S :=
      mem_S_of_link267 hx0eq
    have hfloorpos : 0 < floor265 (Finset.univ.image γ) ρ τ0 X :=
      (floor265_bounds267 hρ0 hdpos hτ0pos hτ014 hX hXB).1
    have hρ'pos : 0 < ρ' := lt_of_lt_of_le hfloorpos hρ'ge
    have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
      ⟨0, zero_mem_bohrSet hρ'pos.le⟩
    have hBpos : (0 : ℝ) <
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨0, zero_mem_bohrSet hρ0.le⟩
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX
    obtain ⟨x', hx'⟩ := exists_dens_ge_alpha_mul_sum127 X
      (bohrSet (insert χ (Finset.univ.image γ)) ρ') hX hB'ne
    have hV := hVrel ρ' hρ'ge hρ'le2F hreg'
    have hαnn : (0 : ℝ) ≤ (X.card : ℝ) / (Fintype.card G : ℝ) := by
      positivity
    have hαV : ((X.card : ℝ) / (Fintype.card G : ℝ)) *
          (((Fintype.card G : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀)) ≤
        ((X.card : ℝ) / (Fintype.card G : ℝ)) *
          ∑ ψ : AddChar G ℂ, ‖fourierCoeff (densityOfSubset X) ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset
              (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hV hαnn
    have heqα : ((X.card : ℝ) / (Fintype.card G : ℝ)) *
          (((Fintype.card G : ℝ) /
            ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀)) =
        ((X.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) := by
      field_simp [hGpos.ne', hBpos.ne', hXpos.ne']
    have htrans : dens127 X
          (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ≤
        dens127 S
          (bohrSet (insert χ (Finset.univ.image γ)) ρ') (x0 + x') :=
      dens127_translate_le267 hmemS hB'ne x'
    refine ⟨x0 + x', ?_⟩
    linarith [heqα.le, hαV, hx', htrans]

/-- **Corrected RelTransfer (267):** `RelTransfer264` with the
added per-step hypotheses (i)/(ii)/(iii-Q)/(iii-V) of
`FibreConditionalMeanLemma267` moved into the `∀`.  The conclusion
is verbatim 264's (`Sub296SandersRel:389-406`). -/
def RelTransfer267 (c₀ c₁ : ℝ) : Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ))
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : c₁ ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2)
    (hVrel : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2),
    ∃ (χ : AddChar G ℂ) (ρ' : ℝ) (x' : G) (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      ((ρ * (1 / 2) * τ ^ 2) /
        (1000000 * ((Finset.univ.image γ).card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ' ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ∧
      c₁ ≤ condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2

/-- **RelTransfer267 modulo the corrected lemma** — the analogue of
Sub300's `relTransfer264_of_fibre265`: `χ,τ` from the lemma, a
regular `ρ' ∈ [floor,2·floor]` from Sub300 §B
(`exists_regular_ge_floor265`, unconditional), `x'` from the
lemma's density clause. -/
theorem relTransfer267_of_fibre267 {c₀ c₁ : ℝ}
    (hF : FibreConditionalMeanLemma267 (G := G) c₀ c₁) :
    RelTransfer267 (G := G) c₀ c₁ := by
  intro k γ ρ hρ0 hρ2 hreg hdpos S X hS hX hXB hnd χ hχact τ0
    hτ0pos hτ014 hτ0coeff hlink hc1le hVrel
  obtain ⟨τ, hact, hτpos, hτ14, hτcoeff, hQ, hdens⟩ :=
    hF γ hρ0 hρ2 hreg hdpos hS hX hXB hnd χ hχact hτ0pos hτ014
      hτ0coeff hlink hc1le hVrel
  obtain ⟨ρ', hFle, hρ'le2F, hρ'le, hρ'pos, hreg'⟩ :=
    exists_regular_ge_floor265 (Γ := Finset.univ.image γ) (χ := χ)
      hρ0 hρ2 hdpos hτpos hτ14 hX hXB
  obtain ⟨x', hx'dens⟩ := hdens ρ' hFle hρ'le2F hreg'
  exact ⟨χ, ρ', x', τ, hact, hτpos, hτ14, hτcoeff, hρ'pos, hρ'le, hFle,
    hreg', hx'dens, hQ⟩

/-- **RelTransfer267, unconditional** (given the per-step added
hypotheses in its statement): instantiate the previous theorem at
the proved corrected lemma. -/
theorem relTransfer267_proved (c₀ c₁ : ℝ) :
    RelTransfer267 (G := G) c₀ c₁ :=
  relTransfer267_of_fibre267 (fibreConditionalMeanLemma267_proved c₀ c₁)

/-- Constants form: at `c₀ = 1/64`, `c₁ = 1/32` the added
hypotheses read `(iii-Q): (|X|/|S|)τ₀² ≥ 1/16` and
`(iii-V)` with factor `1 + 1/64`.  No unconditional numeric
constants are claimed: `hc1le`/`hVrel` are hypotheses. -/
theorem relTransfer267_one_div_64 :
    RelTransfer267 (G := G) (1 / 64 : ℝ) (1 / 32 : ℝ) :=
  relTransfer267_proved _ _

/-- Relative dichotomy, corrected form: either domination, or the
rank-`+1` transfer step — **provided** the per-step data
`(χ, τ₀, link, hc1le, hVrel)` are supplied.  This is the exact
form a Sanders iteration using 267 must carry step by step
(cf. report §6 on Sub296 §H / Sub302 consumers). -/
theorem rel_dichotomy267_of_transfer267 {c₀ c₁ : ℝ}
    (hT : RelTransfer267 (G := G) c₀ c₁)
    {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (χ : AddChar G ℂ) (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ₀ : ℝ} (hτ0pos : 0 < τ₀) (hτ014 : τ₀ ≤ 1 / 4)
    (hτ0coeff : τ₀ ≤ ‖relCoeff264 X χ‖)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    (hc1le : c₁ ≤ ((X.card : ℝ) / (S.card : ℝ)) * τ₀ ^ 2 / 2)
    (hVrel : ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ₀ X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ₀ X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset
            (bohrSet (insert χ (Finset.univ.image γ)) ρ')) ψ‖ ^ 2) :
    compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ) ∨
    ∃ (χ : AddChar G ℂ) (ρ' : ℝ) (x' : G) (τ : ℝ),
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧
      τ ≤ ‖relCoeff264 X χ‖ ∧ 0 < ρ' ∧ ρ' ≤ ρ ∧
      ((ρ * (1 / 2) * τ ^ 2) /
        (1000000 * ((Finset.univ.image γ).card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
              (X.card : ℝ)) + 2 * Real.log 2)))) ≤ ρ' ∧
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' ∧
      ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 + c₀) ≤
        dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' ∧
      c₁ ≤ condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ / 2 := by
  by_cases hdom : compFourth X (1 / 4 : ℝ) <
      (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)
  · exact Or.inl hdom
  · exact Or.inr (hT γ hρ0 hρ2 hreg hdpos hS hX hXB hdom χ hχact
      hτ0pos hτ014 hτ0coeff hlink hc1le hVrel)

/-! ## §I. The Sub306 counterexample against the new hypotheses -/

/-- The Sub306 setup satisfies the *base* 265 hypotheses:
regularity, `X ⊆ B`, `¬dom`, nonemptiness (all in
`Sub306FibreLemma`). -/
theorem counterexample_base_hyps267 :
    IsRegularBohr (Finset.univ.image (coordChar (r := 18))) (3 / 2) ∧
    cube01 18 ⊆ bohrSet (Finset.univ.image (coordChar (r := 18))) (3 / 2) ∧
    ¬ compFourth (cube01 18) (1 / 4 : ℝ) <
      (1 / 2 : ℝ) * specFourth (cube01 18) (1 / 4 : ℝ) ∧
    (cube01 18).Nonempty := by
  have hΓposNat :
      0 < (Finset.univ.image (coordChar (r := 18))).card :=
    Finset.card_pos.mpr ⟨coordChar 0,
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hdpos : (0 : ℝ) <
      ((Finset.univ.image (coordChar (r := 18))).card : ℝ) := by
    exact_mod_cast hΓposNat
  exact ⟨isRegularBohr_coordChar hdpos, cube01_subset_bohr,
    cube01_not_dom, cube01_nonempty⟩

/-- **The counterexample violates (i):** there is no active `χ`
with any `τ₀` at all, since `coordKer coordChar = {0}`
(`Sub306FibreLemma.no_active_coordChar`).  Hence the conjunction
of added hypotheses in 267 is false at the counterexample, for
every `c₀, c₁` — the corrected lemma is not refuted by it. -/
theorem counterexample_no_active_hyp267 :
    ¬ ∃ (χ : AddChar (Fin 18 → ZMod 4) ℂ) (τ₀ : ℝ),
      (∃ y ∈ coordKer (coordChar (r := 18)), χ y ≠ 1) ∧ 0 < τ₀ ∧
      τ₀ ≤ 1 / 4 ∧ τ₀ ≤ ‖relCoeff264 (cube01 18) χ‖ := by
  rintro ⟨χ, τ₀, hact, -, -, -⟩
  exact no_active_coordChar ⟨χ, hact⟩

/-- **But the counterexample satisfies (ii)** with `x₀ = 0`:
`X = (X ∩ B) − 0` since `X ⊆ B`.  So the link alone does not
exclude it; activity (i) is the killer hypothesis. -/
theorem counterexample_link_holds267 :
    ∃ x0 : Fin 18 → ZMod 4, cube01 18 =
      (cube01 18 ∩ (bohrSet (Finset.univ.image (coordChar (r := 18))) (3 / 2)).image
        (fun b => x0 + b)).image (fun s => s - x0) := by
  refine ⟨0, ?_⟩
  have himg : (bohrSet (Finset.univ.image (coordChar (r := 18))) (3 / 2)).image
        (fun b => (0 : Fin 18 → ZMod 4) + b) =
      bohrSet (Finset.univ.image (coordChar (r := 18))) (3 / 2) := by
    simp
  rw [himg, Finset.inter_eq_left.mpr (cube01_subset_bohr (r := 18))]
  ext y
  simp

/-- Candidate (iii) `ρ ≤ 1/2` also fails at the counterexample
(`ρ = 3/2`), but 267 does not need it: radii in
`[floor, 2·floor]` satisfy `ρ' ≤ ρ/16` by §A, hence `ρ' ≤ 1/2`
whenever `ρ ≤ 2`, which is all the closeness input
`‖μ̂_{B'}χ‖ ≥ 1/2` (§G) uses. -/
theorem counterexample_rho_gt_half267 : ¬ ((3 / 2 : ℝ) ≤ 1 / 2) := by norm_num

end Erdos787Analytic.Sub310FibreLemma2
