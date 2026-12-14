import Erdos787Analytic.BohrSets
import Erdos787Analytic.BernsteinChang

/-!
# Relative Chang bound for subsets of a Bohr set

For `X ⊆ Bohr(Γ, ρ)` and a dissociated set `σ` in the
`δ`-large spectrum of `X`, this module bounds
`|σ| δ² ≤ 2 (log (|Bohr(Γ,ρ)| / |X|) + d log (10/ρ))` by combining the
ambient Chang bound for `X` (Bernstein's exponential argument) with
the Bohr size lower bound `|Bohr(Γ,ρ)| ≥ (ρ/10)^d |G|`.  The spanning
form takes `σ` maximal dissociated in the spectrum, so the whole
spectrum lies in the span of `σ`.  This is the ambient-strength
relative bound; Schoen–Sisask Proposition 5.3 removes the
`d log (10/ρ)` error term by a relative entropy argument, and is not
proved here.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Relative dissociated bound: for `X ⊆ Bohr(Γ, ρ)` nonempty,
`0 < ρ ≤ 2`, and dissociated `σ` in the `δ`-large spectrum of `X`,
`|σ| δ² ≤ 2 (log (|Bohr(Γ,ρ)| / |X|) + d log (10/ρ))`. -/
theorem card_mul_sq_le_relative {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {σ : Finset (AddChar G ℂ)} (hσdis : DissociatedSet σ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ σ, δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖) :
    (σ.card : ℝ) * δ ^ 2 ≤
      2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
        (Γ.card : ℝ) * Real.log (10 / ρ)) := by
  classical
  have hamb := card_mul_sq_le_two_mul_log_of_dissociated hXne hσdis hδ hspec
  have hBpos : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsize := pow_card_mul_le_card_bohrSet (Γ := Γ) (ρ := ρ) hρ0.le hρ2
  have hlogsplit : Real.log ((Fintype.card G : ℝ) / (X.card : ℝ)) =
      Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
        Real.log ((Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ)) := by
    have heq : (Fintype.card G : ℝ) / (X.card : ℝ) =
        (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) *
          ((Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ)) := by
      field_simp
    rw [heq]
    exact Real.log_mul (by positivity) (by positivity)
  have hlogB : Real.log ((Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ)) ≤
      (Γ.card : ℝ) * Real.log (10 / ρ) := by
    have hratio : (Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ) ≤
        (10 / ρ) ^ Γ.card := by
      rw [div_le_iff₀ hBpos]
      have heq : ((ρ / 10) ^ Γ.card)⁻¹ = (10 / ρ) ^ Γ.card := by
        rw [← inv_pow, inv_div]
      have h1 : (Fintype.card G : ℝ) ≤
          ((ρ / 10) ^ Γ.card)⁻¹ * ((bohrSet Γ ρ).card : ℝ) := by
        rw [le_inv_mul_iff₀ (by positivity : (0 : ℝ) < (ρ / 10) ^ Γ.card)]
        linarith [hsize]
      rw [heq] at h1
      linarith [h1]
    calc Real.log ((Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ))
        ≤ Real.log ((10 / ρ) ^ Γ.card) :=
          Real.log_le_log (by positivity) hratio
      _ = (Γ.card : ℝ) * Real.log (10 / ρ) := by
          rw [Real.log_pow]
  linarith [hamb, hlogsplit, hlogB]

/-- Relative Chang spanning form: the `δ`-large spectrum of
`X ⊆ Bohr(Γ, ρ)` is contained in the span of a dissociated subset
`σ` of itself with `|σ| δ² ≤ 2 (log (|Bohr|/|X|) + d log (10/ρ))`. -/
theorem exists_dissociated_span_relative {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ σ : Finset (AddChar G ℂ),
      σ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      DissociatedSet σ ∧
      (∀ χ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
        χ ∈ AddSubgroup.closure (↑σ : Set (AddChar G ℂ))) ∧
      (σ.card : ℝ) * δ ^ 2 ≤
        2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
          (Γ.card : ℝ) * Real.log (10 / ρ)) := by
  obtain ⟨σ, hσsub, hσdis, _, hspan⟩ :=
    largeSpectrum_subset_span_maximal_dissociated (densityOfSubset X) δ
  refine ⟨σ, hσsub, hσdis, hspan, ?_⟩
  refine card_mul_sq_le_relative hX hXne hρ0 hρ2 hσdis hδ (fun γ hγ => ?_)
  exact (Finset.mem_filter.mp (hσsub hγ)).2

end Erdos787Analytic
