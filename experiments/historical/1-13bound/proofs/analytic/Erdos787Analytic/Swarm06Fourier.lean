import Erdos787Analytic.FiniteFourier

/-!
# Packaged finite Fourier corollaries (swarm 06)

Clean corollary bundle restating, for a finite abelian group `G`, the
finite Fourier inversion formula, Parseval's identity (in real norm-square
and complex forms), and the large-spectrum bound
`|Spec_η(f)| · η² ≤ (1/|G|) ∑_x |f(x)|²`
proved in `FiniteFourier` (the "Finite Fourier inversion/Parseval" row of
§8 of `paper/luna_1_13_proof_2026-12-10.md`).

Every statement below carries the hypotheses used by the corresponding
lemma in `FiniteFourier` explicitly:
`{G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]`,
with `0 < η` for the large-spectrum bound.  No new analytic input is
introduced; each packaged theorem is proved directly from `FiniteFourier`.
-/

namespace Erdos787Analytic

/-- The large spectrum `Spec_η(f) = {ψ | η ≤ ‖f̂ ψ‖}`, as a finset of
characters of the finite abelian group `G`. -/
def largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℂ) (η : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff f ψ‖)

/-- Membership in the large spectrum `Spec_η(f)`. -/
theorem mem_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℂ) (η : ℝ) (ψ : AddChar G ℂ) :
    ψ ∈ largeSpectrum f η ↔ η ≤ ‖fourierCoeff f ψ‖ := by
  simp [largeSpectrum]

/-- Fourier inversion, packaged as a corollary of `fourier_inversion`. -/
theorem swarm06_fourier_inversion {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℂ) (x : G) :
    f x = ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x :=
  fourier_inversion f x

/-- Parseval's identity in real norm-square form, packaged as a corollary
of `fourier_parseval`:
`∑_ψ ‖f̂ ψ‖² = (1/|G|) · ∑_x ‖f x‖²`. -/
theorem swarm06_fourier_parseval {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 :=
  fourier_parseval f

/-- Parseval's identity in complex form, packaged as a corollary of
`fourier_parseval_complex`. -/
theorem swarm06_fourier_parseval_complex {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ,
        fourierCoeff f ψ * (starRingEnd ℂ) (fourierCoeff f ψ) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ x, f x * (starRingEnd ℂ) (f x) :=
  fourier_parseval_complex f

/-- Large-spectrum bound, packaged as a corollary of `card_largeSpectrum_le`:
`|Spec_η(f)| · η² ≤ (1/|G|) · ∑_x ‖f x‖²` for `0 < η`. -/
theorem swarm06_largeSpectrum_card_mul_sq_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℂ) {η : ℝ} (hη : 0 < η) :
    ((largeSpectrum f η).card : ℝ) * η ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 :=
  card_largeSpectrum_le f hη

/-- The packaged corollary bundle: Fourier inversion at every point,
Parseval's identity, and the large-spectrum bound at every threshold
`η > 0`, for a single `f : G → ℂ` on a finite abelian group `G`. -/
theorem swarm06_fourier_bundle {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℂ) :
    (∀ x : G, f x = ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x) ∧
      (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2 =
        (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2) ∧
      (∀ η : ℝ, 0 < η →
        ((largeSpectrum f η).card : ℝ) * η ^ 2 ≤
          (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2) :=
  ⟨fun x => swarm06_fourier_inversion f x,
    swarm06_fourier_parseval f,
    fun η hη => swarm06_largeSpectrum_card_mul_sq_le f hη⟩

end Erdos787Analytic
