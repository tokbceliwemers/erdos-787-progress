import Erdos787Analytic.Sub504Equi
import Erdos787Analytic.Sub305L2Sampling

/-!
# Sub487 — DefectAvg486 over a Bohr set: spectral route proved, LpSampling route priced

Scratch only: `C:\Temp\opencode\sub487_defect.lean` (+ `.md` report).
Namespace `Erdos787Analytic.Sub511Defect`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub487_defect.lean` (retry once). No placeholders.

## Verdict (details in `.md`)

* **Existence form proved (spectral route, §2):** for any `Γ₀`, `0 < ρ ≤ 2`,
  `A` nonempty, `0 < epsp ≤ 1`, every `t` in the *whole* Bohr set
  `Bohr(Γ₀ ∪ Spec_{epsp/4}(μ_A), min ρ (epsp/2))` has
  `l2sq262 (τ_t(1_A*1_L) - 1_A*1_L) ≤ epsp²·α_A²·α_L`
  (`pointwise_spectral487`, the Sub305 §2 splitting reproved on the nose with
  `T` identified as that Bohr set — Sub305's existential statement hides `T`).
  Averaging gives `avgDefect486 ≤ epsp²α_A²α_L` there, i.e. `DefectAvg486`
  for an enumeration `γ''` of `Γ₀ ∪ Spec_{epsp/4}(μ_A)` at radius
  `min ρ (epsp/2)` (`defectAvg486_exists_spectral487`), with
  `(r:ℝ) ≤ |Γ₀| + 16/(α_A·epsp²)` and the density lower bound of §2.
* **LpSampling267 route proved but priced (§5):** Sub317's thin `T`
  (density `exp(-Dexp)` in `Bohr(Γ₀,ρ)`) plus the in-tree weak Bogolyubov
  `bohrSet_densitySpectrum_sqrt_subset` (Sub67, general `G`) gives a Bohr set
  `Bohr(Spec_{√δ_T/2}(T), 1/2) ⊆ 2•T-2•T` over which the average bound holds
  (`defectAvg486_of_lpSampling487`), at dimension price
  `|Γ''|·(exp(-Dexp)·α_{Bohr(Γ₀,ρ)})² ≤ 4`, i.e. `|Γ''| ≲ exp(2·Dexp)` —
  doubly exponential in the level `s` at `epsp = 2^{-s}`.  The spectral route
  has `log |Γ''| = O(s + log(1/α_A))`, radius `epsp/2`.
* **Prescribed form not proved (§4):** `DefectAvg486 γ ρ''` for a prescribed
  `(γ, ρ'')` (e.g. `γ` the `Spec_{1/2}` basis of Sub505) does **not** follow
  from either route: both produce a *different* (sub-)Bohr set.  The exact
  missing hypothesis is isolated as the pointwise bound on the prescribed
  Bohr set (`defectAvg486_of_pointwise487`); Sub317 supplies no average of
  `defect_t` over `t ∈ Bohr(Γ₀,ρ)` at all (its averages are over sample
  tuples `c ∈ A^N`, Markov on tuples, then double counting — §0 of `.md`),
  and the trivial bound `defect_t ≤ 4α_Aα_L²` (§3) shows a thin good subset
  of relative density `δ` controls the prescribed average only up to a
  `(1-δ)·4α_Aα_L²` error.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub305L2Sampling
open scoped Pointwise

namespace Erdos787Analytic.Sub511Defect

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Audit checks: exact in-tree statements used below -/

#check @Erdos787Analytic.Sub504Equi.DefectAvg486
#check @Erdos787Analytic.Sub504Equi.avgDefect486
#check @Erdos787Analytic.Sub504Equi.avgDefect_eq486
#check @Erdos787Analytic.Sub311SsP.LpSampling267
#check @Erdos787Analytic.Sub317Sampling.lpSampling267_proved268
#check @Erdos787Analytic.Sub484Mass.exists_weighted_sum_le482
#check @Erdos787Analytic.Sub484Mass.l2sq_conv482
#check @Erdos787Analytic.Sub305L2Sampling.exists_good_corrected_core266
#check @Erdos787Analytic.Sub305L2Sampling.spec_card_mul_sq_le266
#check @Erdos787Analytic.Sub67Bogolyubov.bohrSet_densitySpectrum_sqrt_subset
#check @Erdos787Analytic.Sub67Bogolyubov.card_densitySpectrum_sqrt_mul_sq_le
#check @Erdos787Analytic.Sub67Bogolyubov.exists_dissociated_bohrSet_subset

/-! ## §1. Pointwise defect bound ⇒ averaged defect bound; enumeration -/

/-- **Enumeration:** any finset `Γ''` of characters is `Finset.univ.image γ''`
for some `γ'' : Fin Γ''.card → AddChar G ℂ` (via `Fintype.equivFinOfCardEq`
on the subtype, as in Sub467 `exists_injective_univ464`).  This converts a
Bohr set over a finset into the `DefectAvg486 γ''` shape of Sub504. -/
theorem exists_univ_image_eq487 (Γ'' : Finset (AddChar G ℂ)) :
    ∃ γ'' : Fin Γ''.card → AddChar G ℂ, Finset.univ.image γ'' = Γ'' := by
  classical
  have hcard : Fintype.card Γ'' = Γ''.card := Fintype.card_coe Γ''
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => ((e.symm i : Γ'') : AddChar G ℂ), ?_⟩
  ext χ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · intro hχ
    exact ⟨e ⟨χ, hχ⟩, by simp⟩

/-- **Pointwise ⇒ average:** if every `t ∈ B` (nonempty) has defect
`≤ epsp²α_A²α_L`, then `avgDefect486 A L B ≤ epsp²α_A²α_L`. -/
theorem avgDefect_le_of_pointwise487 {A L B : Finset G} (hB : B.Nonempty)
    {epsp : ℝ}
    (hpoint : ∀ t ∈ B, l2sq262 (fun x =>
      convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) :
    Erdos787Analytic.Sub504Equi.avgDefect486 A L B ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have hcard : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  unfold Erdos787Analytic.Sub504Equi.avgDefect486
  calc ((B.card : ℝ))⁻¹ * ∑ t ∈ B, l2sq262 (fun x =>
          convExp (indFun263 A) (indFun263 L) (x + t) -
            convExp (indFun263 A) (indFun263 L) x)
      ≤ ((B.card : ℝ))⁻¹ * ∑ _t ∈ B,
          (epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
            ((L.card : ℝ) / (Fintype.card G : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (inv_nonneg.mpr hcard.le)
    _ = epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
          ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard.ne', one_mul]

/-- **Conversion:** an averaged bound over `bohrSet Γ'' ρ''` is
`DefectAvg486 γ'' ρ''` for an enumeration `γ''` of `Γ''`. -/
theorem defectAvg486_exists_of_avgDefect487 {A L : Finset G} {Γ'' : Finset (AddChar G ℂ)}
    {ρ'' epsp : ℝ}
    (h : Erdos787Analytic.Sub504Equi.avgDefect486 A L (bohrSet Γ'' ρ'') ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) :
    ∃ γ'' : Fin Γ''.card → AddChar G ℂ, Finset.univ.image γ'' = Γ'' ∧
      Erdos787Analytic.Sub504Equi.DefectAvg486 γ'' ρ'' A L epsp := by
  obtain ⟨γ'', hγ''⟩ := exists_univ_image_eq487 Γ''
  refine ⟨γ'', hγ'', ?_⟩
  unfold Erdos787Analytic.Sub504Equi.DefectAvg486
  rwa [hγ'']

/-! ## §2. The spectral Bohr set: pointwise bound on the whole Bohr set -/

/-- **Pointwise spectral bound (Sub305 §2 splitting, `T` identified).**
For `Γδ = Spec_{epsp/4}(μ_A)`, `ν = epsp/2`, `ρ'' = min ρ ν`, every
`t ∈ Bohr(Γ₀ ∪ Γδ, ρ'')` satisfies
`l2sq262 (τ_t(1_A*1_L) - 1_A*1_L) ≤ (epsp·α_A·√α_L)²`.
This is exactly the `hbound` part of Sub305
`exists_good_corrected_core266` (whose existential statement does not
identify its `T`, so the bound on the nose is reproved here). -/
theorem pointwise_spectral487 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (_hρ2 : ρ ≤ 2)
    {epsp : ℝ} (he0 : 0 < epsp) (he1 : epsp ≤ 1) :
    ∀ t ∈ bohrSet (Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
        (densityOfSubset A) (epsp / 4)) (min ρ (epsp / 2)),
      l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) ≤
        (epsp * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  set l0 : ℝ := (L.card : ℝ) / (Fintype.card G : ℝ) with hl0def
  set δ : ℝ := epsp / 4 with hδdef
  set ν : ℝ := epsp / 2 with hνdef
  set Γδ : Finset (AddChar G ℂ) :=
    Erdos787Analytic.Sub287Km85.specOf262 (densityOfSubset A) δ with hΓδdef
  set Γ' : Finset (AddChar G ℂ) := Γ₀ ∪ Γδ with hΓ'def
  set ρ'' : ℝ := min ρ ν with hρ''def
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have ha0nn : 0 ≤ a0 := by rw [ha0def]; positivity
  have hl0nn : 0 ≤ l0 := by rw [hl0def]; positivity
  have hρ''pos : 0 < ρ'' := lt_min hρ0 (by rw [hνdef]; positivity)
  have hρ''leν : ρ'' ≤ ν := min_le_right _ _
  intro t ht
  have htclose : ∀ ψ ∈ Γδ, ‖ψ t - 1‖ ≤ ν := by
    intro ψ hψ
    have hmem : ‖ψ t - 1‖ ≤ ρ'' := by
      rw [hΓ'def, mem_bohrSet] at ht
      exact ht ψ (Finset.mem_union_right Γ₀ hψ)
    exact le_trans hmem hρ''leν
  have hoffA : ∀ ψ ∉ Γδ, ‖fourierCoeff (indFun263 A) ψ‖ ≤ a0 * δ := by
    intro ψ hψ
    have hμlt : ‖fourierCoeff (densityOfSubset A) ψ‖ < δ := by
      by_contra hc
      exact hψ (hΓδdef ▸ Erdos787Analytic.Sub287Km85.mem_specOf262.mpr (le_of_not_gt hc))
    rw [Erdos787Analytic.Sub305L2Sampling.norm_fourierCoeff_ind_eq266 hA ψ]
    exact mul_le_mul_of_nonneg_left hμlt.le ha0nn
  have hÂle : ∀ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ≤ a0 :=
    fun ψ => Erdos787Analytic.Sub292Km85Dyadic.norm_fourierCoeff_indFun263_le A ψ
  have hPhat : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (convExp (indFun263 A) (indFun263 L)) ψ‖ ^ 2 *
        ‖ψ t - 1‖ ^ 2 =
        ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
          ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 := by
    intro ψ
    rw [fourierCoeff_convExp, norm_mul, mul_pow]
  have hterm : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
          ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
        (a0 ^ 2 * (ν ^ 2 + 4 * δ ^ 2)) * ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 := by
    intro ψ
    have hÂ2 : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 ≤ a0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hÂle ψ) 2
    have hL2nn : (0 : ℝ) ≤ ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 := sq_nonneg _
    by_cases hψ : ψ ∈ Γδ
    · have hψ2 : ‖ψ t - 1‖ ^ 2 ≤ ν ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (htclose ψ hψ) 2
      have hprod : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
          a0 ^ 2 * ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ν ^ 2 := by
        refine mul_le_mul ?_ hψ2 (sq_nonneg _) (by positivity)
        exact mul_le_mul hÂ2 le_rfl hL2nn (sq_nonneg a0)
      refine le_trans hprod ?_
      have hνδ : (0 : ℝ) ≤ 4 * δ ^ 2 := by positivity
      nlinarith [hL2nn, sq_nonneg a0, hνδ,
        mul_nonneg (sq_nonneg a0) hL2nn]
    · have hÂ2δ : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 ≤ (a0 * δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hoffA ψ hψ) 2
      have hψ2 : ‖ψ t - 1‖ ^ 2 ≤ (4 : ℝ) := by
        have h := Erdos787Analytic.Sub287Km85.norm_char_sub_one_le_two ψ t
        nlinarith [norm_nonneg (ψ t - 1), h]
      have hprod : ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
            ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
          (a0 * δ) ^ 2 * ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * 4 := by
        refine mul_le_mul ?_ hψ2 (sq_nonneg _) (by positivity)
        exact mul_le_mul hÂ2δ le_rfl hL2nn (sq_nonneg (a0 * δ))
      refine le_trans hprod ?_
      have hν2 : (0 : ℝ) ≤ ν ^ 2 := sq_nonneg ν
      nlinarith [hL2nn, sq_nonneg a0, hν2, sq_nonneg δ,
        mul_nonneg (sq_nonneg a0) hL2nn]
  have hsumL : (∑ ψ, ‖fourierCoeff (indFun263 L) ψ‖ ^ 2) = l0 := by
    rw [hl0def, Erdos787Analytic.Sub292Km85Dyadic.sum_norm_sq_fourierCoeff_indFun263]
  have hcoeffsum : l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) =
      ∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
        ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 := by
    rw [Erdos787Analytic.Sub287Km85.l2sq262_eq_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [fourierCoeff_translate_sub262, norm_mul, mul_pow, hPhat ψ]
  have htarget : (epsp * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 =
      epsp ^ 2 * a0 ^ 2 * l0 := by
    rw [ha0def, hl0def, mul_pow, mul_pow, Real.sq_sqrt hl0nn]
  rw [hcoeffsum, htarget]
  calc (∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2 *
          ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2)
      ≤ ∑ ψ, (a0 ^ 2 * (ν ^ 2 + 4 * δ ^ 2)) *
          ‖fourierCoeff (indFun263 L) ψ‖ ^ 2 :=
        Finset.sum_le_sum fun ψ _ => hterm ψ
    _ = (a0 ^ 2 * (ν ^ 2 + 4 * δ ^ 2)) * l0 := by
        rw [← Finset.mul_sum, hsumL]
    _ ≤ epsp ^ 2 * a0 ^ 2 * l0 := by
        have hcoef : ν ^ 2 + 4 * δ ^ 2 = epsp ^ 2 / 2 := by
          rw [hνdef, hδdef]; ring
        rw [hcoef]
        have hnn : (0 : ℝ) ≤ a0 ^ 2 * l0 := by positivity
        nlinarith [sq_nonneg epsp, hnn]

/-- Square-root algebra: `(epsp·α_A·√α_L)² = epsp²·α_A²·α_L`. -/
theorem sq_spectral_rhs487 {A L : Finset G} {epsp : ℝ} :
    (epsp * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        Real.sqrt ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2 =
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤
    (L.card : ℝ) / (Fintype.card G : ℝ))]

/-- **Averaged spectral bound:** `avgDefect486` over the whole spectral Bohr
set `Bohr(Γ₀ ∪ Spec_{epsp/4}(μ_A), min ρ (epsp/2))` is
`≤ epsp²α_A²α_L` — the exact `DefectAvg486` right-hand side at `p=2`. -/
theorem avgDefect_spectralBohr487 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {epsp : ℝ} (he0 : 0 < epsp) (he1 : epsp ≤ 1) :
    Erdos787Analytic.Sub504Equi.avgDefect486 A L
        (bohrSet (Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
            (densityOfSubset A) (epsp / 4)) (min ρ (epsp / 2))) ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  set Γ' : Finset (AddChar G ℂ) := Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
    (densityOfSubset A) (epsp / 4) with hΓ'def
  set ρ'' : ℝ := min ρ (epsp / 2) with hρ''def
  have hρ''nn : (0 : ℝ) ≤ ρ'' := le_min hρ0.le (by positivity)
  have hBne : (bohrSet Γ' ρ'').Nonempty := ⟨0, zero_mem_bohrSet hρ''nn⟩
  refine avgDefect_le_of_pointwise487 hBne (epsp := epsp) fun t ht => ?_
  have h := pointwise_spectral487 (L := L) hA hρ0 hρ2 he0 he1 t ht
  rwa [sq_spectral_rhs487] at h

/-- **Dimension price (spectral):** `|Γ₀ ∪ Spec_{epsp/4}(μ_A)|`
`≤ |Γ₀| + 16/(α_A·epsp²)` (Sub305 `spec_card_mul_sq_le266`:
`|Spec_δ(μ_A)|·δ² ≤ 1/α_A` at `δ = epsp/4`).  At `epsp = 2^{-s}`:
`log|Γ''| = O(s + log(1/α_A))` — affordable, unlike §5. -/
theorem card_union_spec_le487 {Γ₀ : Finset (AddChar G ℂ)}
    {A : Finset G} (hA : A.Nonempty) {epsp : ℝ} (he0 : 0 < epsp) :
    (((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
        (densityOfSubset A) (epsp / 4)).card : ℝ)) ≤
      (Γ₀.card : ℝ) + 16 / ((((A.card : ℝ) / (Fintype.card G : ℝ)) * epsp ^ 2)) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA0 : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  set a0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ) with ha0def
  have ha0pos : 0 < a0 := by rw [ha0def]; positivity
  have hδpos : (0 : ℝ) < epsp / 4 := by positivity
  have hspec := Erdos787Analytic.Sub305L2Sampling.spec_card_mul_sq_le266 hA hδpos
  have hspecle : ((Erdos787Analytic.Sub287Km85.specOf262
        (densityOfSubset A) (epsp / 4)).card : ℝ) ≤ 16 / (a0 * epsp ^ 2) := by
    have hle : ((Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)).card : ℝ) ≤
        ((Fintype.card G : ℝ) / (A.card : ℝ)) / (epsp / 4) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (epsp / 4) ^ 2)]
      exact hspec
    refine le_trans hle (le_of_eq ?_)
    rw [ha0def]
    field_simp [hG.ne', hA0.ne', he0.ne']
    ring
  calc (((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)).card : ℝ))
      ≤ ((Γ₀.card + (Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ = (Γ₀.card : ℝ) + ((Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)).card : ℝ) := by push_cast; ring
    _ ≤ (Γ₀.card : ℝ) + 16 / (a0 * epsp ^ 2) :=
        add_le_add le_rfl hspecle
    _ = (Γ₀.card : ℝ) + 16 / ((((A.card : ℝ) / (Fintype.card G : ℝ)) * epsp ^ 2)) := rfl

/-- **Density price (spectral):** `exp(-|Γ'|·log(10/min ρ (epsp/2)))`
`· |Bohr(Γ₀,ρ)| ≤ |Bohr(Γ', min ρ (epsp/2))|`, via
`pow_card_mul_le_card_bohrSet` (the density half of Sub305 §2). -/
theorem spectral_bohr_density487 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A : Finset G} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {epsp : ℝ} (he0 : 0 < epsp) (_he1 : epsp ≤ 1) :
    Real.exp (-(((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
            (densityOfSubset A) (epsp / 4)).card : ℝ) *
          Real.log (10 / min ρ (epsp / 2)))) *
        ((bohrSet Γ₀ ρ).card : ℝ) ≤
      ((bohrSet (Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)) (min ρ (epsp / 2))).card : ℝ) := by
  classical
  set Γ' : Finset (AddChar G ℂ) := Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
    (densityOfSubset A) (epsp / 4) with hΓ'def
  set ρ'' : ℝ := min ρ (epsp / 2) with hρ''def
  have hρ''pos : 0 < ρ'' := lt_min hρ0 (by positivity)
  have hρ''le2 : ρ'' ≤ 2 := le_trans (min_le_left _ _) hρ2
  have hBcardle : ((bohrSet Γ₀ ρ).card : ℝ) ≤ (Fintype.card G : ℝ) := by
    have h := Finset.card_le_card (Finset.subset_univ (bohrSet Γ₀ ρ))
    rw [Finset.card_univ] at h
    exact_mod_cast h
  have hsize := pow_card_mul_le_card_bohrSet (Γ := Γ') (ρ := ρ'')
    hρ''pos.le hρ''le2
  have hexp_eq : Real.exp (-(((Γ'.card : ℝ)) * Real.log (10 / ρ''))) =
      (ρ'' / 10) ^ Γ'.card := by
    have hloginv : Real.log (ρ'' / 10) = -Real.log (10 / ρ'') := by
      rw [← Real.log_inv]
      congr 1
      rw [inv_div]
    have h1 : -(((Γ'.card : ℝ)) * Real.log (10 / ρ'')) =
        (Γ'.card : ℝ) * Real.log (ρ'' / 10) := by
      rw [hloginv]; ring
    rw [h1, Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < ρ'' / 10)]
  calc Real.exp (-(((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
            (densityOfSubset A) (epsp / 4)).card : ℝ) *
          Real.log (10 / min ρ (epsp / 2)))) *
        ((bohrSet Γ₀ ρ).card : ℝ)
      ≤ Real.exp (-(((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
            (densityOfSubset A) (epsp / 4)).card : ℝ) *
          Real.log (10 / min ρ (epsp / 2)))) * (Fintype.card G : ℝ) :=
        mul_le_mul_of_nonneg_left hBcardle (Real.exp_pos _).le
    _ = (ρ'' / 10) ^ Γ'.card * (Fintype.card G : ℝ) := by rw [hexp_eq]
    _ ≤ ((bohrSet Γ' ρ'').card : ℝ) := hsize

/-- **Main existence theorem (spectral route):** there are `r` and
`γ'' : Fin r → AddChar G ℂ` with `univ.image γ'' = Γ₀ ∪ Spec_{epsp/4}(μ_A)`
such that `DefectAvg486 γ'' (min ρ (epsp/2)) A L epsp` holds, with
`(r:ℝ) ≤ |Γ₀| + 16/(α_A·epsp²)`.  Taking `Γ₀ = univ.image γ`, `ρ = ρ''`
gives the sub-Bohr version over the prescribed `γ` (more characters,
radius `min ρ'' (epsp/2)`). -/
theorem defectAvg486_exists_spectral487 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {epsp : ℝ} (he0 : 0 < epsp) (he1 : epsp ≤ 1) :
    ∃ γ'' : Fin ((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)).card) → AddChar G ℂ,
        Finset.univ.image γ'' = Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4) ∧
      Erdos787Analytic.Sub504Equi.DefectAvg486 γ'' (min ρ (epsp / 2)) A L epsp ∧
      (((Γ₀ ∪ Erdos787Analytic.Sub287Km85.specOf262
          (densityOfSubset A) (epsp / 4)).card : ℝ)) ≤
        (Γ₀.card : ℝ) + 16 / ((((A.card : ℝ) / (Fintype.card G : ℝ)) * epsp ^ 2)) := by
  obtain ⟨γ'', hγ'', hdef⟩ :=
    defectAvg486_exists_of_avgDefect487
      (avgDefect_spectralBohr487 hA hρ0 hρ2 he0 he1)
  exact ⟨γ'', hγ'', hdef, card_union_spec_le487 hA he0⟩

/-! ## §3. The trivial bound: why a thin good set does not control the average -/

/-- **Trivial pointwise bound:** for every shift `t`,
`defect_t ≤ 4·α_A·α_L²` (Parseval `l2sq_conv482`, `‖χt-1‖ ≤ 2`,
`‖rel_L χ‖ ≤ 1` (`Sub446Cor.norm_relCoeff_le442`), `Σ‖rel_A‖² = 1/α_A`).
Relative to the target `epsp²α_A²α_L` this is a factor
`4α_L/(epsp²α_A)`: a good subset of relative density `δ` inside a Bohr set
controls the Bohr average only up to `(1-δ)·4α_Aα_L²`. -/
theorem defect_le_trivial487 {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    (t : G) :
    l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
        convExp (indFun263 A) (indFun263 L) x) ≤
      4 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        (((L.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha0 : (0 : ℝ) < (A.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hA) hG
  rw [Erdos787Analytic.Sub484Mass.l2sq_conv482 hA hL t]
  have hterm : ∀ ψ : AddChar G ℂ,
      ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2 ≤
        4 * ‖relCoeff264 A ψ‖ ^ 2 := by
    intro ψ
    have hL1 : ‖relCoeff264 L ψ‖ ^ 2 ≤ 1 := by
      have h := Erdos787Analytic.Sub446Cor.norm_relCoeff_le442 hL ψ
      nlinarith [norm_nonneg (relCoeff264 L ψ)]
    have h2 : ‖ψ t - 1‖ ^ 2 ≤ 4 := by
      have h := Erdos787Analytic.Sub287Km85.norm_char_sub_one_le_two ψ t
      nlinarith [norm_nonneg (ψ t - 1)]
    have hnn : (0 : ℝ) ≤ ‖relCoeff264 A ψ‖ ^ 2 := sq_nonneg _
    calc ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 * ‖ψ t - 1‖ ^ 2
        ≤ ‖relCoeff264 A ψ‖ ^ 2 * 1 * 4 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hL1 hnn) h2 (sq_nonneg _) ?_
          positivity
      _ = 4 * ‖relCoeff264 A ψ‖ ^ 2 := by ring
  have hsum : (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
        ‖ψ t - 1‖ ^ 2) ≤
      4 * ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
    calc (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
          ‖ψ t - 1‖ ^ 2)
        ≤ ∑ ψ : AddChar G ℂ, 4 * ‖relCoeff264 A ψ‖ ^ 2 :=
          Finset.sum_le_sum fun ψ _ => hterm ψ
      _ = 4 * ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
          rw [← Finset.mul_sum, Erdos787Analytic.Sub446Cor.sum_relCoeff_sq442 hA]
  have hPnn : (0 : ℝ) ≤ ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
      ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hsum hPnn) ?_
  have hA0 : ((A.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have heq : ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
      (4 * ((Fintype.card G : ℝ) / (A.card : ℝ))) =
      4 * ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        (((L.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) := by
    field_simp [hA0, hG.ne']
  exact le_of_eq heq

/-! ## §4. The prescribed-Bohr form: exact missing hypothesis isolated -/

/-- **Prescribed form, conditional on the exact missing hypothesis:**
`DefectAvg486 γ ρ'' A L epsp` follows from the pointwise bound on the
*prescribed* Bohr set `bohrSet (univ.image γ) ρ''` (named hypothesis
`hpoint`), by §1 averaging.  Neither Sub317 (thin `T` only) nor §2
(sub-Bohr `Bohr(Γ₀∪Spec, min ρ (epsp/2)) ⊆ Bohr(Γ₀,ρ)`) supplies `hpoint`
for a prescribed `(γ, ρ'')`. -/
theorem defectAvg486_of_pointwise487 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ'' : ℝ}
    {A L : Finset G} (hρ'' : 0 ≤ ρ'') {epsp : ℝ}
    (hpoint : ∀ t ∈ bohrSet (Finset.univ.image γ) ρ'',
      l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) ≤
        epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) :
    Erdos787Analytic.Sub504Equi.DefectAvg486 γ ρ'' A L epsp :=
  avgDefect_le_of_pointwise487 ⟨0, zero_mem_bohrSet hρ''⟩ hpoint

/-! ## §5. The LpSampling267 route: thin `T` + weak Bogolyubov, with its price -/

/-- Per-character triangle step: `‖χ(s₁+s₂)-1‖² ≤ 2‖χs₁-1‖² + 2‖χs₂-1‖²`. -/
theorem norm_char_add_sub_one_sq_le487 (χ : AddChar G ℂ) (s₁ s₂ : G) :
    ‖χ (s₁ + s₂) - 1‖ ^ 2 ≤ 2 * ‖χ s₁ - 1‖ ^ 2 + 2 * ‖χ s₂ - 1‖ ^ 2 := by
  have heq : χ (s₁ + s₂) - 1 = χ s₁ * (χ s₂ - 1) + (χ s₁ - 1) := by
    rw [AddChar.map_add_eq_mul]
    ring
  have hnorm : ‖χ (s₁ + s₂) - 1‖ ≤ ‖χ s₂ - 1‖ + ‖χ s₁ - 1‖ := by
    rw [heq]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, AddChar.norm_apply, one_mul]
  have ha : (0 : ℝ) ≤ ‖χ s₁ - 1‖ := norm_nonneg _
  have hb : (0 : ℝ) ≤ ‖χ s₂ - 1‖ := norm_nonneg _
  nlinarith [hnorm, ha, hb, sq_nonneg (‖χ s₁ - 1‖ - ‖χ s₂ - 1‖),
    norm_nonneg (χ (s₁ + s₂) - 1)]

/-- **Two-difference weighted bound:** the Sub317 sampler at level
`eps_s` (weighted form `Sub484Mass.exists_weighted_sum_le482`) controls
shifts in `T - T`; the triangle step extends it to sums of two such
shifts at cost `4·eps_s²/α_L`. -/
theorem weighted_two_diff_le487 {A L T : Finset G} (_hL : L.Nonempty)
    {eps_s : ℝ}
    (hW : ∀ x ∈ T, ∀ y ∈ T,
      (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
          ‖ψ (y - x) - 1‖ ^ 2) ≤
        eps_s ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)))
    {b₁ a₁ b₂ a₂ : G} (hb₁ : b₁ ∈ T) (ha₁ : a₁ ∈ T) (hb₂ : b₂ ∈ T) (ha₂ : a₂ ∈ T) :
    (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
        ‖ψ ((b₁ - a₁) + (b₂ - a₂)) - 1‖ ^ 2) ≤
      4 * eps_s ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  have h1 := hW a₁ ha₁ b₁ hb₁
  have h2 := hW a₂ ha₂ b₂ hb₂
  have hterm : ∀ ψ : AddChar G ℂ,
      ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
          ‖ψ ((b₁ - a₁) + (b₂ - a₂)) - 1‖ ^ 2 ≤
        2 * (‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (b₁ - a₁) - 1‖ ^ 2) +
          2 * (‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (b₂ - a₂) - 1‖ ^ 2) := by
    intro ψ
    have hnn : (0 : ℝ) ≤ ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 := by
      positivity
    have h := norm_char_add_sub_one_sq_le487 ψ (b₁ - a₁) (b₂ - a₂)
    calc ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
          ‖ψ ((b₁ - a₁) + (b₂ - a₂)) - 1‖ ^ 2
        ≤ ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            (2 * ‖ψ (b₁ - a₁) - 1‖ ^ 2 + 2 * ‖ψ (b₂ - a₂) - 1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h hnn
      _ = 2 * (‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
              ‖ψ (b₁ - a₁) - 1‖ ^ 2) +
            2 * (‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
              ‖ψ (b₂ - a₂) - 1‖ ^ 2) := by ring
  calc (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
        ‖ψ ((b₁ - a₁) + (b₂ - a₂)) - 1‖ ^ 2)
      ≤ ∑ ψ : AddChar G ℂ,
          (2 * (‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
              ‖ψ (b₁ - a₁) - 1‖ ^ 2) +
            2 * (‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
              ‖ψ (b₂ - a₂) - 1‖ ^ 2)) :=
        Finset.sum_le_sum fun ψ _ => hterm ψ
    _ = 2 * (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (b₁ - a₁) - 1‖ ^ 2) +
          2 * (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
            ‖ψ (b₂ - a₂) - 1‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (eps_s ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ))) +
          2 * (eps_s ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = 4 * eps_s ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ)) := by ring

/-- **Pointwise bound on the Bogolyubov Bohr set of the thin `T`:**
every `t ∈ Bohr(Spec_{√δ_T/2}(T), 1/2) ⊆ 2•T-2•T` has
`defect_t ≤ epsp²α_A²α_L`, when the sampler is run at level `epsp/2`
(the factor `4` from §5's two-difference step, `4·(epsp/2)² = epsp²`). -/
theorem pointwise_on_bogolyubov_T487 {A L T : Finset G} (hA : A.Nonempty)
    (hL : L.Nonempty) (hTne : T.Nonempty) {epsp : ℝ} (he0 : 0 < epsp)
    (hW : ∀ x ∈ T, ∀ y ∈ T,
      (∑ ψ : AddChar G ℂ, ‖relCoeff264 A ψ‖ ^ 2 * ‖relCoeff264 L ψ‖ ^ 2 *
          ‖ψ (y - x) - 1‖ ^ 2) ≤
        (epsp / 2) ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ))) :
    ∀ t ∈ bohrSet (Erdos787Analytic.Sub67Bogolyubov.densitySpectrum T
        (Real.sqrt ((T.card : ℝ) / (Fintype.card G : ℝ)) / 2)) (1 / 2),
      l2sq262 (fun x => convExp (indFun263 A) (indFun263 L) (x + t) -
          convExp (indFun263 A) (indFun263 L) x) ≤
        epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
          ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
  classical
  intro t ht
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl0 : (0 : ℝ) < (L.card : ℝ) / (Fintype.card G : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hL) hG
  have ht2 : t ∈ (2 : ℕ) • T - (2 : ℕ) • T :=
    Erdos787Analytic.Sub67Bogolyubov.bohrSet_densitySpectrum_sqrt_subset hTne ht
  simp only [two_nsmul] at ht2
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_sub.mp ht2
  obtain ⟨b₁, hb₁, b₂, hb₂, huEq⟩ := Finset.mem_add.mp hu
  obtain ⟨a₁, ha₁, a₂, ha₂, hvEq⟩ := Finset.mem_add.mp hv
  have htEq : t = (b₁ - a₁) + (b₂ - a₂) := by
    rw [← huv, ← huEq, ← hvEq]
    abel
  rw [htEq]
  have hweighted := weighted_two_diff_le487 hL hW hb₁ ha₁ hb₂ ha₂
  rw [Erdos787Analytic.Sub484Mass.l2sq_conv482 hA hL]
  have hPnn : (0 : ℝ) ≤ ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
      ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hweighted hPnn) ?_
  have heq : ((((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) ^ 2) *
      (4 * (epsp / 2) ^ 2 / ((L.card : ℝ) / (Fintype.card G : ℝ))) =
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) := by
    field_simp [hl0.ne']
    ring
  exact le_of_eq heq

/-- **DefectAvg over a Bohr set from `LpSampling267` (thin route, priced):**
run the proved sampler (`Sub317` at `C0268`, weighted form
`Sub484Mass.exists_weighted_sum_le482`) at level `epsp/2` inside
`Bohr(Γ₀,ρ)`, then apply weak Bogolyubov to the thin set `T`.  There is
`Γ'' = densitySpectrum T (√δ_T/2)` with `avgDefect486` over
`bohrSet Γ'' (1/2)` at most `epsp²α_A²α_L`, and
`|Γ''|·(exp(-Dexp)·α_{Bohr(Γ₀,ρ)})² ≤ 4` (since
`|Γ''|·δ_T² ≤ 4` and `δ_T ≥ exp(-Dexp)·α_{Bohr(Γ₀,ρ)}`): the dimension
price is `|Γ''| ≲ exp(2·Dexp)/α_{Bohr(Γ₀,ρ)}²`. -/
theorem defectAvg486_of_lpSampling487 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp K Dexp : ℝ} (hK : 1 ≤ K) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    (hbud : Erdos787Analytic.Sub317Sampling.C0268 * 2 * (1 : ℝ) ^ 2 *
        Real.log (2 * K) / (epsp / 2) ^ 2 + 1 ≤ Dexp) :
    ∃ Γ'' : Finset (AddChar G ℂ),
        Erdos787Analytic.Sub504Equi.avgDefect486 A L (bohrSet Γ'' (1 / 2)) ≤
          epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)) ∧
        ((Γ''.card : ℝ) *
          (Real.exp (-Dexp) * (((bohrSet Γ₀ ρ).card : ℝ) /
            (Fintype.card G : ℝ))) ^ 2) ≤ 4 := by
  classical
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have he20 : (0 : ℝ) < epsp / 2 := by positivity
  have he21 : epsp / 2 ≤ 1 := by linarith
  obtain ⟨T, _hTsub, hTne, hdens, hW⟩ :=
    Erdos787Analytic.Sub484Mass.exists_weighted_sum_le482 hA hL hK he20 he21
      hBne hdbl hbud
  set δT : ℝ := (T.card : ℝ) / (Fintype.card G : ℝ) with hδTdef
  set Γ'' : Finset (AddChar G ℂ) :=
    Erdos787Analytic.Sub67Bogolyubov.densitySpectrum T (Real.sqrt δT / 2) with hΓ''def
  have hBne'' : (bohrSet Γ'' (1 / 2)).Nonempty :=
    ⟨0, zero_mem_bohrSet (by norm_num)⟩
  have havg : Erdos787Analytic.Sub504Equi.avgDefect486 A L (bohrSet Γ'' (1 / 2)) ≤
      epsp ^ 2 * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) *
        ((L.card : ℝ) / (Fintype.card G : ℝ)) :=
    avgDefect_le_of_pointwise487 hBne''
      (pointwise_on_bogolyubov_T487 hA hL hTne he0 hW)
  have hcardSpec := Erdos787Analytic.Sub67Bogolyubov.card_densitySpectrum_sqrt_mul_sq_le hTne
  have hδTnn : (0 : ℝ) ≤ δT := by rw [hδTdef]; positivity
  have hδTge : Real.exp (-Dexp) * (((bohrSet Γ₀ ρ).card : ℝ) / (Fintype.card G : ℝ)) ≤ δT := by
    rw [hδTdef]
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hG).mpr hdens
  have hprice : ((Γ''.card : ℝ) *
        (Real.exp (-Dexp) * (((bohrSet Γ₀ ρ).card : ℝ) /
          (Fintype.card G : ℝ))) ^ 2) ≤ 4 := by
    refine le_trans ?_ hcardSpec
    have hnn2 : (0 : ℝ) ≤ (Real.exp (-Dexp) * (((bohrSet Γ₀ ρ).card : ℝ) /
        (Fintype.card G : ℝ))) ^ 2 := by positivity
    have hnn3 : (0 : ℝ) ≤ (Γ''.card : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hδTge 2) hnn3
  exact ⟨Γ'', havg, hprice⟩

/-- `DefectAvg486` form of the thin route: an enumeration `γ''` of the
Bogolyubov spectrum of `T` at radius `1/2`.  The spectrum depends on the
sampler's `T`; `γ''` is not the prescribed basis of Sub505. -/
theorem defectAvg486_gamma_of_lpSampling487 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (hA : A.Nonempty) (hL : L.Nonempty)
    {epsp K Dexp : ℝ} (hK : 1 ≤ K) (he0 : 0 < epsp) (he1 : epsp ≤ 1)
    (hBne : (bohrSet Γ₀ ρ).Nonempty)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    (hbud : Erdos787Analytic.Sub317Sampling.C0268 * 2 * (1 : ℝ) ^ 2 *
        Real.log (2 * K) / (epsp / 2) ^ 2 + 1 ≤ Dexp) :
    ∃ (r : ℕ) (γ'' : Fin r → AddChar G ℂ),
        Erdos787Analytic.Sub504Equi.DefectAvg486 γ'' (1 / 2) A L epsp ∧
        ∃ Γ'' : Finset (AddChar G ℂ), Finset.univ.image γ'' = Γ'' ∧
          ((Γ''.card : ℝ) *
            (Real.exp (-Dexp) * (((bohrSet Γ₀ ρ).card : ℝ) /
              (Fintype.card G : ℝ))) ^ 2) ≤ 4 := by
  obtain ⟨Γ'', havg, hprice⟩ :=
    defectAvg486_of_lpSampling487 hA hL hK he0 he1 hBne hdbl hbud
  obtain ⟨γ'', hγ'', hdef⟩ := defectAvg486_exists_of_avgDefect487 havg
  exact ⟨Γ''.card, γ'', hdef, Γ'', hγ'', hprice⟩

#print axioms pointwise_spectral487
#print axioms avgDefect_spectralBohr487
#print axioms card_union_spec_le487
#print axioms spectral_bohr_density487
#print axioms defectAvg486_exists_spectral487
#print axioms defect_le_trivial487
#print axioms defectAvg486_of_pointwise487
#print axioms pointwise_on_bogolyubov_T487
#print axioms defectAvg486_of_lpSampling487
#print axioms defectAvg486_gamma_of_lpSampling487

end Erdos787Analytic.Sub511Defect
