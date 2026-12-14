import Erdos787Analytic.Sub332Iiiw
import Erdos787Analytic.Sub325Iiiv2

/-!
# Sub272 — (iii-V) normalisation repair: the χ-coset fibre identity

Scratch only: `C:\Temp\opencode\sub272_iiivfix.lean`.  No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`.  Verify with
`lake env lean C:\Temp\opencode\sub272_iiivfix.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Normalisation audit (what was wrong, what is correct)

Sub332 `iiiW270_proved` gives, at c₀ = τ₀²|B|/(4|G|) − τ₀²/(10000|Γ|), the
bound `(|G|/|B|)(1+c₀) ≤ W`.  The χ-term there is the *single* character χ:
`τ₀²/4` absolute (Sub325 `chi_term_ge270`, using `‖μ̂_{B'}χ‖ ≥ 1/2`).
Relative to `R = |G|/|B|` that is `τ₀²/(4R)`, which is useless (can be
negative after the dilate loss) when `R` is huge at assembly.  That verdict
is correct as far as it goes, but it only uses one term of the coset.

The missing mass is the whole coset `χ + spanΓ` (χ ∉ spanΓ by activity, so
the coset is disjoint from spanΓ).  The correct scale is `R·τ₀²`, not `τ₀²`:

* Unweighted (`coset_unweighted_ge272` below): the coset mass
  `∑_{θ∈spanΓ}‖relCoeff X (χ+θ)‖² ≥ R·τ₀²`.  Proof by the Sub332 fibre
  identity relativised to the χ-twisted fibre average with `B' = {0}`:
  the twisted convolution `h_χ` is supported in `B = Bohr(Γ,ρ)`, and
  `∑_z h_χ(z) = relCoeff X χ` (the `B'={0}` weight is `1`), so Cauchy over
  `B` gives `∑|h_χ|² ≥ τ₀²/|B|`, i.e. coset mass `≥ |G|τ₀²/|B| = Rτ₀²`.
* Weighted (the coset fibre identity `coset_weighted_eq272`): for general
  `B'`, with twisted measures `a = conjχ·p_X`, `b = conjχ·p_{B'}` and
  `h_χ = (a * p_K) * b` (K = ker Φ_γ),
  `∑_{θ∈spanΓ}‖relX(χ+θ)‖²‖μ̂_{B'}(χ+θ)‖² = |G|·∑_z‖h_χ(z)‖²`.
  Here `∑_z h_χ(z) = relX χ · μ̂_{B'}χ`, and `supp h_χ ⊆ Bohr(Γ,ρ+ρ')`.
* The `B'`-weight loss is only the single factor `‖μ̂_{B'}χ‖²`.  At floor
  radii `ρ' ≤ ρ/16 ≤ 1/8` (ρ ≤ 2), and χ is ρ'-close to 1 on
  `B' = Bohr(insert χ Γ,ρ')`, so `‖μ̂_{B'}χ‖ ≥ 1−ρ' ≥ 7/8`
  (`one_sub_le_norm_fourierCoeff_bohr_insert272`, a parametrised form of
  Sub300's 1/2 lemma).  The assignment's suggested cosmetic factor
  `τ₀²(1−u)` without the `‖μ̂_{B'}χ‖²` factor is therefore *not* what the
  identity gives; the honest factor is `τ₀²·(7/8)²·(1−u)`, still enough:

Total, at every regular floor radius:
`W ≥ spanΓ-weighted + coset-weighted ≥ R(1−u) + R(1−u)·τ₀²·(49/64)`
with `u ≤ τ₀²/(10000|Γ|)` (Sub332 `floor_dilate_bounds271`), hence
`W ≥ R(1+τ₀²/2)`: the explicit positive absolute gain

  **c₀ = τ₀²/2**   (`iiiV270_proved_c0` below).

This meets c₀ = 1/64 iff τ₀² ≥ 1/32, and c₀ = 1/1024 iff τ₀² ≥ 1/512
(corollary `iiiV270_at_one_div_64_of_tau272` gives the verbatim 1/64 form
under `1/32 ≤ τ₀²`).

(iii-β) is *not* assumed: at c₀ = τ₀²/2 it is a *consequence* of the
weighted bound (`beta_le_of_weighted_ge270`, Sub325 §B, included as the
third conjunct of `iiiV270_proved_c0`), since `W ≤ |G|/|X| = R/β`.  The
abstract terminal branch (`dom_of_beta_gt272`): if `β > 1/(1+c₀)` for any
`c₀ > −1`, every density-gain clause `β(1+c₀) ≤ dens127` is impossible
(`dens127 ≤ 1`), so any domination-or-transfer dichotomy collapses to
domination; Sub325 `dom_of_beta_gt270` is the c₀ = 1/64 special case.

Quotient Parseval along the way (Sub314 at γ and at `snoc γ χ`):
`∑_{ψ∈span(Γ∪{χ})}‖relX ψ‖² = chiSq(Γ∪{χ})X + 1`, and exactly
`chiSq(Γ∪{χ}) − chiSq(Γ) = ∑_{ψ∈span(snoc)\spanΓ}‖relX ψ‖² ≥` coset mass
`≥ Rτ₀²` (`coset_mass_le_chiSq_gain272`, `coset_unweighted_ge272`).  The
single-χ gain `τ₀²` (Sub325 `chiSq_snoc_ge270`) is just the θ = 0 term of
the coset; the coset identity is what repairs the normalisation.

Namespace `Erdos787Analytic.Sub334IiivFix`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub306FibreLemma
open Erdos787Analytic.Sub310FibreLemma2
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub325Iiiv2
open Erdos787Analytic.Sub332Iiiw

namespace Erdos787Analytic.Sub334IiivFix

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Quotient Parseval for `Γ ∪ {χ}` and the exact chi-square gain -/

/-- **Span-(Γ∪{χ}) Parseval** (Sub314 `spanSum_eq_chiSq_add_one268` at the
`snoc γ χ` family, the operational form of `Γ ∪ {χ}` in this tree):
`∑_{ψ∈span(snoc)}‖relCoeff X ψ‖² = chiSq (snoc γ χ) X + 1`. -/
theorem spanSum_snoc_eq272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X : Finset G} (hX : X.Nonempty) :
    (∑ ψ ∈ spanChars268 (Fin.snoc γ χ), ‖relCoeff264 X ψ‖ ^ 2) =
      chiSq (Fin.snoc γ χ) X + 1 :=
  spanSum_eq_chiSq_add_one268 (γ := Fin.snoc γ χ) hX

/-- **Exact chi-square gain identity:**
`chiSq(snoc)X − chiSq(γ)X = ∑_{ψ∈span(snoc)\spanΓ}‖relX ψ‖²`
(Sub314 Parseval at both families + `Finset.sum_sdiff`). -/
theorem chiSq_gain_eq_sdiff272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X : Finset G} (hX : X.Nonempty) :
    chiSq (Fin.snoc γ χ) X - chiSq γ X =
      ∑ ψ ∈ (spanChars268 (Fin.snoc γ χ) \ spanChars268 γ),
        ‖relCoeff264 X ψ‖ ^ 2 := by
  classical
  have hsub : spanChars268 γ ⊆ spanChars268 (Fin.snoc γ χ) :=
    spanγ_subset_span_snoc270
  have hsum := Finset.sum_sdiff
    (f := fun ψ : AddChar G ℂ => ‖relCoeff264 X ψ‖ ^ 2) hsub
  have hγ := spanSum_eq_chiSq_add_one268 (γ := γ) hX
  have hs := spanSum_eq_chiSq_add_one268 (γ := Fin.snoc γ χ) hX
  rw [hγ, hs] at hsum
  linarith

/-! ## §B. The χ-coset of span Γ: disjointness and containment -/

/-- The coset `χ + spanΓ` as a finset of characters. -/
noncomputable def coset272 {k : ℕ} (γ : Fin k → AddChar G ℂ)
    (χ : AddChar G ℂ) : Finset (AddChar G ℂ) :=
  (spanChars268 γ).image (fun θ => χ + θ)

/-- The coset lies in span(Γ∪{χ}) (operationally `spanChars268 (snoc γ χ)`):
both χ and every θ ∈ spanΓ are trivial on `coordKer (snoc γ χ)`. -/
theorem coset_subset_span_snoc272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} :
    coset272 γ χ ⊆ spanChars268 (Fin.snoc γ χ) := by
  classical
  intro ψ hψ
  obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hψ
  rw [mem_spanChars268]
  intro y hy
  have hχ1 : χ y = 1 :=
    (mem_spanChars268.mp chi_mem_span_snoc270) y hy
  have hθ1 : θ y = 1 :=
    (mem_spanChars268.mp (spanγ_subset_span_snoc270 hθ)) y hy
  show (χ + θ) y = 1
  rw [AddChar.add_apply, hχ1, hθ1, mul_one]

/-- **The coset is disjoint from spanΓ** under activity: `χ + θ ∈ spanΓ`
with `θ ∈ spanΓ` would force `χ ∈ spanΓ`, contradicting activity
(Sub325 `chi_not_mem_spanγ270`).  Pointwise argument, no group algebra
on characters needed. -/
theorem disjoint_coset_span272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    Disjoint (coset272 γ χ) (spanChars268 γ) := by
  classical
  rw [Finset.disjoint_left]
  intro ψ hψcos hψspan
  obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hψcos
  apply chi_not_mem_spanγ270 hχact
  rw [mem_spanChars268]
  intro y hy
  have hθ1 : θ y = 1 := (mem_spanChars268.mp hθ) y hy
  have hψ1 : (χ + θ) y = 1 := (mem_spanChars268.mp hψspan) y hy
  rw [AddChar.add_apply, hθ1, mul_one] at hψ1
  exact hψ1

/-- The coset lies in the difference set `span(snoc) \ spanΓ`. -/
theorem coset_subset_sdiff272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    coset272 γ χ ⊆
      spanChars268 (Fin.snoc γ χ) \ spanChars268 γ := by
  classical
  intro ψ hψ
  exact Finset.mem_sdiff.mpr
    ⟨coset_subset_span_snoc272 hψ,
      Finset.disjoint_left.mp (disjoint_coset_span272 hχact) hψ⟩

/-- Injectivity of `θ ↦ χ + θ` on characters (pointwise cancellation of
the unit-modulus value `χ x`). -/
theorem add_left_inj272 {χ θ₁ θ₂ : AddChar G ℂ} (h : χ + θ₁ = χ + θ₂) :
    θ₁ = θ₂ := by
  ext x
  have h2 : (χ + θ₁) x = (χ + θ₂) x := by rw [h]
  rw [AddChar.add_apply, AddChar.add_apply] at h2
  have hne : χ x ≠ 0 :=
    norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
  exact mul_left_cancel₀ hne h2

/-- **Coset mass ≤ chi-square gain:** the unweighted coset mass is one
summand of the exact gain identity of §A. -/
theorem coset_mass_le_chiSq_gain272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X : Finset G} (hX : X.Nonempty)
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2) ≤
      chiSq (Fin.snoc γ χ) X - chiSq γ X := by
  classical
  rw [chiSq_gain_eq_sdiff272 hX]
  have heq : (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2) =
      ∑ ψ ∈ coset272 γ χ, ‖relCoeff264 X ψ‖ ^ 2 := by
    unfold coset272
    exact (Finset.sum_image (s := spanChars268 γ)
      (g := fun θ : AddChar G ℂ => χ + θ)
      (f := fun ψ : AddChar G ℂ => ‖relCoeff264 X ψ‖ ^ 2)
      (fun (a : AddChar G ℂ) _ (b : AddChar G ℂ) _ hab =>
        add_left_inj272 hab)).symm
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (coset_subset_sdiff272 hχact)
    (fun ψ _ _ => pow_nonneg (norm_nonneg _) 2)

/-! ## §C. χ-twisted probability and density functions -/

/-- Twisted probability function: `probTwist χ A x = p_A(x)·conj(χ x)`. -/
noncomputable def probTwist272 (χ : AddChar G ℂ) (A : Finset G) : G → ℂ :=
  fun x => ((prob271 A x : ℝ) : ℂ) * (starRingEnd ℂ) (χ x)

/-- Twisted density function: `densityTwist χ A = conjχ · densityOfSubset A`
(density normalisation, matching Sub332's `densityOfSubset_eq271`). -/
noncomputable def densityTwist272 (χ : AddChar G ℂ) (A : Finset G) : G → ℂ :=
  fun x => (starRingEnd ℂ) (χ x) * densityOfSubset A x

theorem densityTwist_eq272 (χ : AddChar G ℂ) (A : Finset G) (x : G) :
    densityTwist272 χ A x =
      ((Fintype.card G : ℂ)) * probTwist272 χ A x := by
  unfold densityTwist272 probTwist272
  rw [densityOfSubset_eq271]
  ring

/-- **Twist shifts Fourier:** `fourierCoeff (densityTwist χ A) θ =
fourierCoeff (densityOfSubset A) (χ+θ)` (pointwise: `conj(χ+θ) = conjχ·conjθ`). -/
theorem fourierCoeff_densityTwist272 (χ : AddChar G ℂ) (A : Finset G)
    (θ : AddChar G ℂ) :
    fourierCoeff (densityTwist272 χ A) θ =
      fourierCoeff (densityOfSubset A) (χ + θ) := by
  unfold fourierCoeff densityTwist272
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.add_apply, map_mul]
  ring

/-- χ-twisted fibre average (probability normalisation): the ordinary
convolution of `probTwist χ X` with `p_K`, `K = coordKer γ`. -/
noncomputable def fbarTwistR272 {k : ℕ} (γ : Fin k → AddChar G ℂ)
    (χ : AddChar G ℂ) (X : Finset G) : G → ℂ :=
  fun z => ∑ y, probTwist272 χ X y *
    ((prob271 (coordKer γ) (z - y) : ℝ) : ℂ)

/-- χ-twisted fibre convolution with `B'` (probability normalisation):
`h_χ = (a * p_K) * b` with `a = conjχ·p_X`, `b = conjχ·p_{B'}`. -/
noncomputable def hTwistR272 {k : ℕ} (γ : Fin k → AddChar G ℂ)
    (χ : AddChar G ℂ) (X B' : Finset G) : G → ℂ :=
  fun z => ∑ y, fbarTwistR272 γ χ X y * probTwist272 χ B' (z - y)

/-- Density-normalised χ-twisted fibre average. -/
noncomputable def fbarTwistC272 {k : ℕ} (γ : Fin k → AddChar G ℂ)
    (χ : AddChar G ℂ) (X : Finset G) : G → ℂ :=
  convExp (densityTwist272 χ X) (densityOfSubset (coordKer γ))

/-- Density-normalised χ-twisted fibre convolution with `B'`. -/
noncomputable def hTwistC272 {k : ℕ} (γ : Fin k → AddChar G ℂ)
    (χ : AddChar G ℂ) (X B' : Finset G) : G → ℂ :=
  convExp (fbarTwistC272 γ χ X) (densityTwist272 χ B')

theorem fbarTwistC_eq272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X : Finset G} (z : G) :
    fbarTwistC272 γ χ X z =
      ((Fintype.card G : ℂ)) * fbarTwistR272 γ χ X z := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hterm : ∀ y : G,
      densityTwist272 χ X y * densityOfSubset (coordKer γ) (z - y) =
        ((Fintype.card G : ℂ)) ^ 2 *
          (probTwist272 χ X y *
            ((prob271 (coordKer γ) (z - y) : ℝ) : ℂ)) := by
    intro y
    rw [densityTwist_eq272, densityOfSubset_eq271]
    ring
  calc fbarTwistC272 γ χ X z
      = ((Fintype.card G : ℂ))⁻¹ * ∑ y,
          densityTwist272 χ X y * densityOfSubset (coordKer γ) (z - y) := rfl
    _ = ((Fintype.card G : ℂ))⁻¹ * ∑ y, ((Fintype.card G : ℂ)) ^ 2 *
          (probTwist272 χ X y *
            ((prob271 (coordKer γ) (z - y) : ℝ) : ℂ)) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => hterm y
    _ = (Fintype.card G : ℂ) * ∑ y,
          (probTwist272 χ X y *
            ((prob271 (coordKer γ) (z - y) : ℝ) : ℂ)) := by
        rw [← Finset.mul_sum, inv_mul_sq271 hN]
    _ = ((Fintype.card G : ℂ)) * fbarTwistR272 γ χ X z := rfl

theorem hTwistC_eq272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X B' : Finset G} (z : G) :
    hTwistC272 γ χ X B' z =
      ((Fintype.card G : ℂ)) * hTwistR272 γ χ X B' z := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hterm : ∀ y : G,
      fbarTwistC272 γ χ X y * densityTwist272 χ B' (z - y) =
        ((Fintype.card G : ℂ)) ^ 2 *
          (fbarTwistR272 γ χ X y * probTwist272 χ B' (z - y)) := by
    intro y
    rw [fbarTwistC_eq272, densityTwist_eq272]
    ring
  calc hTwistC272 γ χ X B' z
      = ((Fintype.card G : ℂ))⁻¹ * ∑ y,
          fbarTwistC272 γ χ X y * densityTwist272 χ B' (z - y) := rfl
    _ = ((Fintype.card G : ℂ))⁻¹ * ∑ y, ((Fintype.card G : ℂ)) ^ 2 *
          (fbarTwistR272 γ χ X y * probTwist272 χ B' (z - y)) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => hterm y
    _ = (Fintype.card G : ℂ) * ∑ y,
          (fbarTwistR272 γ χ X y * probTwist272 χ B' (z - y)) := by
        rw [← Finset.mul_sum, inv_mul_sq271 hN]
    _ = ((Fintype.card G : ℂ)) * hTwistR272 γ χ X B' z := rfl

theorem fourierCoeff_fbarTwistC_of_mem272 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {χ : AddChar G ℂ} {X : Finset G}
    {θ : AddChar G ℂ} (hθ : θ ∈ spanChars268 γ) :
    fourierCoeff (fbarTwistC272 γ χ X) θ = relCoeff264 X (χ + θ) := by
  unfold fbarTwistC272 relCoeff264
  rw [fourierCoeff_convExp,
    fourierCoeff_density_coordKer271_of_mem hθ, mul_one,
    fourierCoeff_densityTwist272]

theorem fourierCoeff_fbarTwistC_of_not_mem272 {k : ℕ}
    {γ : Fin k → AddChar G ℂ} {χ : AddChar G ℂ} {X : Finset G}
    {θ : AddChar G ℂ} (hθ : θ ∉ spanChars268 γ) :
    fourierCoeff (fbarTwistC272 γ χ X) θ = 0 := by
  unfold fbarTwistC272
  rw [fourierCoeff_convExp,
    fourierCoeff_density_coordKer271_of_not_mem hθ, mul_zero]

/-! ## §D. The coset fibre identity -/

/-- **Coset fibre identity (exact).** The χ-coset weighted sum over spanΓ
equals `|G|·∑_z‖h_χ(z)‖²` for the χ-twisted fibre convolution `h_χ`:
`∑_{θ∈spanΓ}‖relX(χ+θ)‖²‖μ̂_{B'}(χ+θ)‖² = |G|·∑_z‖h_χ(z)‖²`.
Proof: the Sub332 Parseval argument with the twisted functions of §C;
the Fourier coefficient at θ∈spanΓ is `relX(χ+θ)·μ̂_{B'}(χ+θ)` and `0`
off spanΓ.  (No nonemptiness hypotheses are needed.) -/
theorem coset_weighted_eq272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X B' : Finset G} :
    (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 := by
  classical
  have hNne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcoeff : ∀ θ : AddChar G ℂ,
      ‖fourierCoeff (hTwistC272 γ χ X B') θ‖ ^ 2 =
        if θ ∈ spanChars268 γ then
          ‖relCoeff264 X (χ + θ)‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2
        else 0 := by
    intro θ
    unfold hTwistC272
    rw [fourierCoeff_convExp, norm_mul, mul_pow]
    by_cases hθ : θ ∈ spanChars268 γ
    · rw [if_pos hθ, fourierCoeff_fbarTwistC_of_mem272 hθ,
        fourierCoeff_densityTwist272]
    · rw [if_neg hθ, fourierCoeff_fbarTwistC_of_not_mem272 hθ]
      simp
  have hsumθ : (∑ θ : AddChar G ℂ,
        ‖fourierCoeff (hTwistC272 γ χ X B') θ‖ ^ 2) =
      ∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2 := by
    calc (∑ θ : AddChar G ℂ,
          ‖fourierCoeff (hTwistC272 γ χ X B') θ‖ ^ 2)
        = ∑ θ : AddChar G ℂ, (if θ ∈ spanChars268 γ then
            ‖relCoeff264 X (χ + θ)‖ ^ 2 *
              ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun θ _ => hcoeff θ
      _ = ∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hnormz : ∀ z : G, ‖hTwistC272 γ χ X B' z‖ ^ 2 =
      ((Fintype.card G : ℝ)) ^ 2 * ‖hTwistR272 γ χ X B' z‖ ^ 2 := by
    intro z
    rw [hTwistC_eq272, norm_mul, mul_pow]
    congr 1
    simp
  have hsumz : (∑ z, ‖hTwistC272 γ χ X B' z‖ ^ 2) =
      (Fintype.card G : ℝ) ^ 2 * ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hnormz z]
  calc (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2)
      = ∑ θ : AddChar G ℂ,
          ‖fourierCoeff (hTwistC272 γ χ X B') θ‖ ^ 2 :=
        hsumθ.symm
    _ = (Fintype.card G : ℝ)⁻¹ *
          ∑ z, ‖hTwistC272 γ χ X B' z‖ ^ 2 :=
        fourier_parseval _
    _ = (Fintype.card G : ℝ)⁻¹ *
          ((Fintype.card G : ℝ) ^ 2 *
            ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2) := by
        rw [hsumz]
    _ = (Fintype.card G : ℝ) * ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 :=
        inv_mul_sq271 hNne _

/-! ## §E. Support and total mass of the twisted convolution -/

/-- A nonzero probability cast detects membership, for the twisted support
argument. -/
theorem prob271_ne_zero_of_probTwist_ne272 {χ : AddChar G ℂ}
    {A : Finset G} {x : G} (h : probTwist272 χ A x ≠ 0) :
    prob271 A x ≠ 0 := by
  intro hz
  apply h
  unfold probTwist272
  simp [hz]

/-- `supp h_χ ⊆ Bohr(Γ,ρ+ρ')` for `X ⊆ Bohr(Γ,ρ)`, `B' ⊆ Bohr(Γ,ρ')`:
the twist factors are nonzero exactly where the untwisted probabilities
are, so the Sub332 support argument applies verbatim. -/
theorem hTwistR_eq_zero_of_not_mem272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ ρ' : ℝ} {X B' : Finset G} {χ : AddChar G ℂ}
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hB'sub : B' ⊆ bohrSet (Finset.univ.image γ) ρ')
    {z : G} (hz : z ∉ bohrSet (Finset.univ.image γ) (ρ + ρ')) :
    hTwistR272 γ χ X B' z = 0 := by
  classical
  unfold hTwistR272
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  obtain ⟨hfne, hpne⟩ := mul_ne_zero_iff.mp hne
  have hzyB' : z - y ∈ B' :=
    mem_of_prob271_ne_zero (prob271_ne_zero_of_probTwist_ne272 hpne)
  have hex : ∃ x, probTwist272 χ X x *
      ((prob271 (coordKer γ) (y - x) : ℝ) : ℂ) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hfne (Finset.sum_eq_zero fun x _ => hc x)
  obtain ⟨x, hxne⟩ := hex
  obtain ⟨hpx, hpk⟩ := mul_ne_zero_iff.mp hxne
  have hxX : x ∈ X :=
    mem_of_prob271_ne_zero (prob271_ne_zero_of_probTwist_ne272 hpx)
  have hyxK : y - x ∈ coordKer γ := by
    apply mem_of_prob271_ne_zero
    intro hz0
    apply hpk
    simp [hz0]
  have hxB : x ∈ bohrSet (Finset.univ.image γ) ρ := hXB hxX
  have hγeq : ∀ j, γ j y = γ j x := by
    intro j
    have hk : γ j (y - x) = 1 := mem_coordKer.mp hyxK j
    rw [AddChar.map_sub_eq_div] at hk
    have hne0 : γ j x ≠ 0 :=
      norm_pos_iff.mp (by rw [AddChar.norm_apply]; norm_num)
    exact (div_eq_one_iff_eq hne0).mp hk
  have hyB : y ∈ bohrSet (Finset.univ.image γ) ρ := by
    rw [mem_bohrSet] at hxB ⊢
    intro ψ hψ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hψ
    rw [hγeq j]
    exact hxB (γ j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hsum := add_mem_bohrSet hyB (hB'sub hzyB')
  have heqz : y + (z - y) = z := by abel
  rw [heqz] at hsum
  exact hz hsum

/-- Reindexing a twisted probability sum by a shift. -/
theorem sum_probTwist_sub272 (χ : AddChar G ℂ) (A : Finset G) (y : G) :
    (∑ z, probTwist272 χ A (z - y)) = ∑ t, probTwist272 χ A t := by
  calc (∑ z, probTwist272 χ A (z - y))
      = ∑ u, probTwist272 χ A (y + u - y) :=
        (Equiv.sum_comp (Equiv.addLeft y)
          (fun z => probTwist272 χ A (z - y))).symm
    _ = ∑ u, probTwist272 χ A u :=
        Finset.sum_congr rfl fun u _ => by rw [add_sub_cancel_left]

/-- Total twisted mass of a subset is its μ̂ at χ. -/
theorem sum_probTwist272 {A : Finset G} (hA : A.Nonempty)
    (χ : AddChar G ℂ) :
    (∑ x, probTwist272 χ A x) =
      fourierCoeff (densityOfSubset A) χ := by
  classical
  rw [fourierCoeff_densityOfSubset_apply hA]
  have hterm : ∀ x : G,
      probTwist272 χ A x =
        if x ∈ A then (((A.card : ℂ))⁻¹) * (starRingEnd ℂ) (χ x) else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [probTwist272, prob271, hx]
  calc (∑ x, probTwist272 χ A x)
      = ∑ x, (if x ∈ A then (((A.card : ℂ))⁻¹) *
          (starRingEnd ℂ) (χ x) else 0) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ A, (((A.card : ℂ))⁻¹) * (starRingEnd ℂ) (χ x) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (((A.card : ℂ))⁻¹) * ∑ x ∈ A, (starRingEnd ℂ) (χ x) :=
        (Finset.mul_sum _ _ _).symm

/-- Total mass of the twisted fibre average = total twisted mass of X. -/
theorem sum_fbarTwistR272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X : Finset G} :
    (∑ y, fbarTwistR272 γ χ X y) = ∑ x, probTwist272 χ X x := by
  classical
  have hinner : ∀ x : G,
      (∑ y, ((prob271 (coordKer γ) (y - x) : ℝ) : ℂ)) = 1 := by
    intro x
    rw [← Complex.ofReal_sum,
      sum_prob271_sub271 (coordKer_nonempty271 γ) x]
    simp
  calc (∑ y, fbarTwistR272 γ χ X y)
      = ∑ y, ∑ x, probTwist272 χ X x *
          ((prob271 (coordKer γ) (y - x) : ℝ) : ℂ) := rfl
    _ = ∑ x, ∑ y, probTwist272 χ X x *
          ((prob271 (coordKer γ) (y - x) : ℝ) : ℂ) :=
        Finset.sum_comm
    _ = ∑ x, probTwist272 χ X x *
          ∑ y, ((prob271 (coordKer γ) (y - x) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x, probTwist272 χ X x :=
        Finset.sum_congr rfl fun x _ => by rw [hinner x, mul_one]

/-- **Total mass of the twisted convolution:**
`∑_z h_χ(z) = relCoeff X χ · μ̂_{B'}χ`.  The second factor
`‖μ̂_{B'}χ‖²` is the only `B'`-weight loss in the coset bound. -/
theorem sum_hTwistR_eq272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} {X B' : Finset G} (hX : X.Nonempty)
    (hB' : B'.Nonempty) :
    (∑ z, hTwistR272 γ χ X B' z) =
      relCoeff264 X χ * fourierCoeff (densityOfSubset B') χ := by
  have htot : (∑ z, hTwistR272 γ χ X B' z) =
      (∑ x, probTwist272 χ X x) * (∑ t, probTwist272 χ B' t) := by
    calc (∑ z, hTwistR272 γ χ X B' z)
        = ∑ z, ∑ y, fbarTwistR272 γ χ X y *
            probTwist272 χ B' (z - y) := rfl
      _ = ∑ y, ∑ z, fbarTwistR272 γ χ X y *
            probTwist272 χ B' (z - y) := Finset.sum_comm
      _ = ∑ y, fbarTwistR272 γ χ X y *
            ∑ z, probTwist272 χ B' (z - y) :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y, fbarTwistR272 γ χ X y *
            (∑ t, probTwist272 χ B' t) :=
          Finset.sum_congr rfl fun y _ => by
            rw [sum_probTwist_sub272]
      _ = (∑ y, fbarTwistR272 γ χ X y) *
            (∑ t, probTwist272 χ B' t) := (Finset.sum_mul _ _ _).symm
      _ = (∑ x, probTwist272 χ X x) * (∑ t, probTwist272 χ B' t) := by
          rw [sum_fbarTwistR272]
  rw [htot, sum_probTwist272 hX, sum_probTwist272 hB']
  rfl

/-! ## §F. Dilate lower bound for the coset weighted sum -/

/-- **Coset dilate bound:** for `X ⊆ Bohr(Γ,ρ)`, `B' ⊆ Bohr(Γ,ρ')`
nonempty, `τ₀ ≤ ‖relX χ‖`, `m ≤ ‖μ̂_{B'}χ‖`,
`(|G|/|Bohr(Γ,ρ+ρ')|)·(τ₀²m²) ≤` χ-coset weighted sum.
Cauchy over the dilate support of `h_χ` (§E), via `‖∑h_χ‖ ≤ ∑‖h_χ‖`. -/
theorem coset_weighted_ge_dilate272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ ρ' : ℝ} {X B' : Finset G} {χ : AddChar G ℂ}
    (hρnn : 0 ≤ ρ) (hρ'nn : 0 ≤ ρ')
    (hX : X.Nonempty) (hB' : B'.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hB'sub : B' ⊆ bohrSet (Finset.univ.image γ) ρ')
    {τ0 m : ℝ} (hτ0nn : 0 ≤ τ0) (hmnn : 0 ≤ m)
    (hτ0 : τ0 ≤ ‖relCoeff264 X χ‖)
    (hm : m ≤ ‖fourierCoeff (densityOfSubset B') χ‖) :
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ)) *
        (τ0 ^ 2 * m ^ 2) ≤
      ∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
        ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2 := by
  classical
  set D := bohrSet (Finset.univ.image γ) (ρ + ρ') with hDdef
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨0, zero_mem_bohrSet (add_nonneg hρnn hρ'nn)⟩
  have hsupp : ∀ z ∉ D, hTwistR272 γ χ X B' z = 0 :=
    fun z hz => hTwistR_eq_zero_of_not_mem272 hXB hB'sub hz
  have hsumD : (∑ z ∈ D, hTwistR272 γ χ X B' z) =
      ∑ z, hTwistR272 γ χ X B' z :=
    Finset.sum_subset (Finset.subset_univ D) (fun z _ hz => hsupp z hz)
  have hsumsqD : (∑ z ∈ D, ‖hTwistR272 γ χ X B' z‖ ^ 2) =
      ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ D) fun z _ hz => ?_
    rw [hsupp z hz]
    simp
  have hnormsum : ‖∑ z, hTwistR272 γ χ X B' z‖ ≤
      ∑ z ∈ D, ‖hTwistR272 γ χ X B' z‖ := by
    calc ‖∑ z, hTwistR272 γ χ X B' z‖
        = ‖∑ z ∈ D, hTwistR272 γ χ X B' z‖ := by rw [hsumD]
      _ ≤ ∑ z ∈ D, ‖hTwistR272 γ χ X B' z‖ := norm_sum_le _ _
  have hCS : (∑ z ∈ D, ‖hTwistR272 γ χ X B' z‖) ^ 2 ≤
      (D.card : ℝ) * ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ))
      (fun z => ‖hTwistR272 γ χ X B' z‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
    rwa [hsumsqD] at h
  have hτm : τ0 * m ≤ ‖∑ z, hTwistR272 γ χ X B' z‖ := by
    rw [sum_hTwistR_eq272 hX hB', norm_mul]
    exact mul_le_mul hτ0 hm hmnn (norm_nonneg _)
  have hτmsq : (τ0 * m) ^ 2 ≤
      (D.card : ℝ) * ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 :=
    le_trans (pow_le_pow_left₀ (mul_nonneg hτ0nn hmnn)
      (le_trans hτm hnormsum) 2) hCS
  calc ((Fintype.card G : ℝ) / (D.card : ℝ)) * (τ0 ^ 2 * m ^ 2)
      = ((Fintype.card G : ℝ) * (τ0 * m) ^ 2) / (D.card : ℝ) := by
        rw [div_mul_eq_mul_div, mul_pow]
    _ ≤ (Fintype.card G : ℝ) * ∑ z, ‖hTwistR272 γ χ X B' z‖ ^ 2 := by
        rw [div_le_iff₀ hDpos]
        have hmul := mul_le_mul_of_nonneg_left hτmsq
          (Nat.cast_nonneg (Fintype.card G))
        nlinarith [hmul]
    _ = ∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2 :=
        (coset_weighted_eq272).symm

/-- **Dilate ratio from regularity** (the second half of Sub332
`span_weighted_ge_of_regular271`, extracted): with `u = 100|Γ|ρ'/ρ`,
`(|G|/|B|)(1−u) ≤ |G|/|Bohr(Γ,ρ+ρ')|` when `B = Bohr(Γ,ρ)` is regular
and `ρ'/ρ ≤ 1/(100|Γ|)`. -/
theorem dilate_ratio_ge272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ ρ' : ℝ}
    (hρ0 : 0 < ρ) (hρ'pos : 0 < ρ')
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    (hδ : ρ' / ρ ≤ 1 / (100 * ((Finset.univ.image γ).card : ℝ))) :
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
        (1 - 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ)) ≤
      (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) := by
  classical
  have hδpos : 0 < ρ' / ρ := div_pos hρ'pos hρ0
  obtain ⟨-, hup⟩ := hregB (ρ' / ρ) hδpos hδ
  have hρeq : (1 + ρ' / ρ) * ρ = ρ + ρ' := by
    field_simp [hρ0.ne']
  rw [hρeq] at hup
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hDpos : (0 : ℝ) <
      ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨0, zero_mem_bohrSet (add_nonneg hρ0.le hρ'pos.le)⟩
  set u : ℝ := 100 * ((Finset.univ.image γ).card : ℝ) * (ρ' / ρ) with hudef
  have hu : 0 ≤ u := by
    rw [hudef]
    positivity
  have hupil : ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) ≤
      (1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
    have e : (1 + 100 * (ρ' / ρ) * ((Finset.univ.image γ).card : ℝ)) *
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) =
        (1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) := by
      rw [hudef]
      ring
    rwa [e] at hup
  have hfrac : (Fintype.card G : ℝ) /
        ((1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
      (Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) (ρ + ρ')).card : ℝ) :=
    div_le_div_of_nonneg_left hNpos.le hDpos hupil
  have hRnn : 0 ≤ (Fintype.card G : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) :=
    div_nonneg hNpos.le hBpos.le
  have hstep : ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (1 - u) ≤
      (Fintype.card G : ℝ) /
        ((1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) := by
    have e : (Fintype.card G : ℝ) /
          ((1 + u) * ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) =
        ((Fintype.card G : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) / (1 + u) := by
      rw [mul_comm (1 + u) ((bohrSet (Finset.univ.image γ) ρ).card : ℝ),
        div_mul_eq_div_div]
    rw [e]
    exact mul_one_sub_le_div271 hRnn hu
  exact le_trans hstep hfrac

/-! ## §G. Floor-scale closeness of `μ̂_{B'}χ` (parametrised 1/2 lemma) -/

/-- Parametrised average closeness: if `‖χt−1‖ ≤ r` on `A` then
`‖avg_A conjχ − 1‖ ≤ r` (Sub293 `norm_avg_conj_sub_one_le263` proof with
`1/2` replaced by `r`). -/
theorem norm_avg_conj_sub_one_le272 {A : Finset G} (hA : A.Nonempty)
    {χ : AddChar G ℂ} {r : ℝ} (hclose : ∀ t ∈ A, ‖χ t - 1‖ ≤ r) :
    ‖((A.card : ℂ))⁻¹ * ∑ t ∈ A, (starRingEnd ℂ) (χ t) - 1‖ ≤ r := by
  classical
  have hcardC : ((A.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hcardR : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hsum1 : (∑ t ∈ A, ((starRingEnd ℂ) (χ t) - 1)) =
      (∑ t ∈ A, (starRingEnd ℂ) (χ t)) - ((A.card : ℂ)) := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  have heq : ((A.card : ℂ))⁻¹ * ∑ t ∈ A, (starRingEnd ℂ) (χ t) - 1 =
      ((A.card : ℂ))⁻¹ * ∑ t ∈ A, ((starRingEnd ℂ) (χ t) - 1) := by
    rw [hsum1, mul_sub, inv_mul_cancel₀ hcardC]
  rw [heq, norm_mul]
  have hnorm_inv : ‖((A.card : ℂ))⁻¹‖ = ((A.card : ℝ))⁻¹ := by simp
  rw [hnorm_inv]
  have hsumle : ‖∑ t ∈ A, ((starRingEnd ℂ) (χ t) - 1)‖ ≤
      (A.card : ℝ) * r := by
    calc ‖∑ t ∈ A, ((starRingEnd ℂ) (χ t) - 1)‖
        ≤ ∑ t ∈ A, ‖(starRingEnd ℂ) (χ t) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ A, r := by
          refine Finset.sum_le_sum fun t ht => ?_
          have heq2 : (starRingEnd ℂ) (χ t) - 1 =
              (starRingEnd ℂ) (χ t - 1) := by
            rw [map_sub]
            simp
          rw [heq2, Complex.norm_conj]
          exact hclose t ht
      _ = (A.card : ℝ) * r := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ((A.card : ℝ))⁻¹ * ‖∑ t ∈ A, ((starRingEnd ℂ) (χ t) - 1)‖
      ≤ ((A.card : ℝ))⁻¹ * ((A.card : ℝ) * r) :=
        mul_le_mul_of_nonneg_left hsumle (inv_nonneg.mpr hcardR.le)
    _ = r := by field_simp [hcardR.ne']

/-- **`‖μ̂_{B'}χ‖ ≥ 1−ρ'` on `B' = Bohr(insert χ Γ,ρ')`** (Sub300's
`half_le_norm_fourierCoeff_bohr_insert265` with `1/2` replaced by `ρ'`). -/
theorem one_sub_le_norm_fourierCoeff_bohr_insert272
    {Γ : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} {ρ' : ℝ}
    (hρ'nn : 0 ≤ ρ') :
    (1 - ρ') ≤ ‖fourierCoeff (densityOfSubset
      (bohrSet (insert χ Γ) ρ')) χ‖ := by
  classical
  have hBne : (bohrSet (insert χ Γ) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hρ'nn⟩
  have hclose : ∀ t ∈ bohrSet (insert χ Γ) ρ', ‖χ t - 1‖ ≤ ρ' :=
    fun t ht => norm_sub_one_le_of_mem_bohr_insert265 ht
  rw [fourierCoeff_densityOfSubset_apply hBne]
  have havg := norm_avg_conj_sub_one_le272 hBne hclose
  have htri := abs_norm_sub_norm_le
    ((((bohrSet (insert χ Γ) ρ').card : ℂ))⁻¹ *
      ∑ t ∈ bohrSet (insert χ Γ) ρ', (starRingEnd ℂ) (χ t)) (1 : ℂ)
  rw [norm_one] at htri
  have habs := (abs_le.mp (le_trans htri havg)).1
  linarith [habs]

/-- Singleton weight: `‖μ̂_{{0}}ψ‖ = 1` for every character ψ. -/
theorem norm_fourierCoeff_density_singleton272 (ψ : AddChar G ℂ) :
    ‖fourierCoeff (densityOfSubset ({0} : Finset G)) ψ‖ = 1 := by
  classical
  have hne : ({0} : Finset G).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  rw [fourierCoeff_densityOfSubset_apply hne]
  simp

/-- **Unweighted coset mass at the correct scale `R·τ₀²`:**
`(|G|/|B|)·τ₀² ≤ ∑_{θ∈spanΓ}‖relX(χ+θ)‖²` for `X ⊆ B = Bohr(Γ,ρ)`.
The §F dilate bound at `B' = {0}`, `ρ' = 0`, `m = 1`.  (Contrast the
single-χ term `τ₀²`: that is only the θ = 0 summand.) -/
theorem coset_unweighted_ge272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ : ℝ} {X : Finset G} {χ : AddChar G ℂ}
    (hρnn : 0 ≤ ρ) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    {τ0 : ℝ} (hτ0nn : 0 ≤ τ0) (hτ0 : τ0 ≤ ‖relCoeff264 X χ‖) :
    ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * τ0 ^ 2 ≤
      ∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 := by
  classical
  have hB'sub : ({0} : Finset G) ⊆
      bohrSet (Finset.univ.image γ) 0 := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    rw [hx]
    exact zero_mem_bohrSet le_rfl
  have hmain := coset_weighted_ge_dilate272 hρnn (le_refl 0) hX
    ⟨0, Finset.mem_singleton_self 0⟩ hXB hB'sub hτ0nn zero_le_one hτ0
    (m := 1) (by
      rw [norm_fourierCoeff_density_singleton272])
  simpa [norm_fourierCoeff_density_singleton272] using hmain

/-- Span-weighted + coset-weighted ≤ the full weighted sum `W270`
(disjoint index sets, off-union terms dropped). -/
theorem span_add_coset_le_weighted272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {X B' : Finset G} {χ : AddChar G ℂ}
    (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) +
    (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
      ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2) ≤
      weightedSum270 X B' := by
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
  calc (∑ ψ ∈ spanChars268 γ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2) +
        (∑ θ ∈ spanChars268 γ, ‖relCoeff264 X (χ + θ)‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') (χ + θ)‖ ^ 2)
      = ∑ ψ ∈ (spanChars268 γ ∪ coset272 γ χ),
          ‖relCoeff264 X ψ‖ ^ 2 *
            ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 := by
        rw [hcos_eq, Finset.sum_union hdisj]
    _ ≤ ∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2 *
          ‖fourierCoeff (densityOfSubset B') ψ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun ψ _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) 2)
            (pow_nonneg (norm_nonneg _) 2))
    _ = weightedSum270 X B' := rfl

/-! ## §H. The repaired (iii-V): c₀ = τ₀²/2 -/

/-- Arithmetic core: `(1+t/2) ≤ (1−u)(1+49t/64)` when `0≤u≤t/10000`,
`0≤t≤1/16`.  The loss `u(1+49t/64) ≤ t/5000` is dwarfed by the gain
`17t/64`. -/
theorem factor_ge272 {R u t : ℝ} (hR : 0 ≤ R) (hu0 : 0 ≤ u)
    (hu : u ≤ t / 10000) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 16) :
    R * (1 + t / 2) ≤ R * ((1 - u) * (1 + 49 * t / 64)) := by
  have hfac : 1 + t / 2 ≤ (1 - u) * (1 + 49 * t / 64) := by
    have hloss : u * (1 + 49 * t / 64) ≤ t / 5000 := by
      calc u * (1 + 49 * t / 64)
          ≤ (t / 10000) * 2 :=
            mul_le_mul hu (by linarith [ht])
              (by linarith [ht0]) (div_nonneg ht0 (by norm_num))
        _ = t / 5000 := by ring
    nlinarith [hloss, ht0]
  exact mul_le_mul_of_nonneg_left hfac hR

/-- **(iii-V) proved with `c₀ = τ₀²/2` (normalisation repaired).**
In the base 267 setup (`B = Bohr(Γ,ρ)` regular, `X ⊆ B` nonempty,
χ active (i), `0<τ₀≤1/4`, `τ₀ ≤ ‖relCoeff264 X χ‖`), at every regular
`ρ' ∈ [floor,2·floor]`:

`0 < τ₀²/2 ∧ (|G|/|B|)(1+τ₀²/2) ≤ W270 X B' ∧ β ≤ 1/(1+τ₀²/2)`.

The third conjunct is (iii-β): it is *derived* (Sub325 necessity, §B),
not assumed.  Proof: span bound (Sub332 regular form, factor `1−u`)
plus coset bound (§F dilate + §G ratio + `‖μ̂_{B'}χ‖ ≥ 7/8`, factor
`(1−u)·τ₀²·49/64`), disjoint (§B), then §H arithmetic with
`u ≤ τ₀²/(10000|Γ|) ≤ τ₀²/10000` (Sub332 floor bounds). -/
theorem iiiV270_proved_c0 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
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
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') ∧
      (X.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
        1 / (1 + τ0 ^ 2 / 2) := by
  classical
  intro ρ' hρ'ge hρ'le _hreg'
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
  have hcomb := span_add_coset_le_weighted272 hχact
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
      weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') :=
    le_trans hfactor (le_trans (by rw [hexpand]; linarith [hSreg, hcos_ge])
      hcomb)
  have hBne : (bohrSet (Finset.univ.image γ) ρ).Nonempty :=
    ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hβ : (X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
      1 / (1 + τ0 ^ 2 / 2) := by
    have hc0 : (0 : ℝ) < 1 + τ0 ^ 2 / 2 := by
      have h := pow_pos hτ0pos 2
      linarith
    exact beta_le_of_weighted_ge270 hc0 hX hBne hB'ne hW
  refine ⟨by have h := pow_pos hτ0pos 2; linarith, hW, hβ⟩

/-- Verbatim `1/64` form (Sub310 `hVrel` at c₀ = 1/64), under the extra
threshold `1/32 ≤ τ₀²` (equivalently `τ₀²/2 ≥ 1/64`). -/
theorem iiiV270_at_one_div_64_of_tau272 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {ρ : ℝ}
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
        weightedSum270 X (bohrSet (insert χ (Finset.univ.image γ)) ρ') := by
  intro ρ' hge hle hreg'
  have hmain := (iiiV270_proved_c0 hρ0 hρ2 hdpos hregB hX hXB hχact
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

/-- **Density consequence at c₀ = τ₀²/2** (link (ii) used): at every
regular floor radius there is a centre `x'` with
`β(1+τ₀²/2) ≤ dens127 S B' x'` (Sub314 `exists_dens_of_weighted_ge268`). -/
theorem dens_gain_of_iiiV272 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {S X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      ∃ x' : G,
        ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + τ0 ^ 2 / 2) ≤
          dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x' := by
  intro ρ' hρ'ge hρ'le hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB
    hρ'ge hρ'le
  have hW := (iiiV270_proved_c0 hρ0 hρ2 hdpos hregB hX hXB hχact hτ0pos
    hτ014 hτ0coeff ρ' hρ'ge hρ'le hreg').2.1
  unfold weightedSum270 at hW
  exact exists_dens_of_weighted_ge268 hX hρ0 hlink hb.1 hW

/-! ## §I. Terminal branch and the density-or-terminal dichotomy -/

/-- **Density gain is impossible above the β threshold** (any c₀ > −1):
if `β > 1/(1+c₀)` then `β(1+c₀) > 1 ≥ dens127` for every centre. -/
theorem not_dens_gain_of_beta_gt272 {S B' : Finset G} (hB' : B'.Nonempty)
    {β c0 : ℝ} (hc0 : 0 < 1 + c0) (hβ : 1 / (1 + c0) < β) (x' : G) :
    ¬ β * (1 + c0) ≤ dens127 S B' x' := by
  intro hle
  have h1le := dens127_le_one265 (S := S) hB' x'
  have hgt : (1 : ℝ) < β * (1 + c0) := by
    have h := mul_lt_mul_of_pos_right hβ hc0
    rwa [one_div_mul_cancel hc0.ne'] at h
  linarith

/-- **Terminal domination component (general c₀):** in any
domination-`∨`-transfer dichotomy, the branch
`β > 1/(1+c₀)` forces the domination disjunct `P`.  Sub325
`dom_of_beta_gt270` is this at c₀ = 1/64 for the verbatim
`RelPerStep269` conclusion shape. -/
theorem dom_of_beta_gt272 {P : Prop} {S B' : Finset G} {β c0 : ℝ}
    (hc0 : 0 < 1 + c0) (hB' : B'.Nonempty)
    (hβ : 1 / (1 + c0) < β)
    (hdich : P ∨ ∃ x' : G, β * (1 + c0) ≤ dens127 S B' x') :
    P := by
  rcases hdich with hP | ⟨x', hx'⟩
  · exact hP
  · exact absurd hx' (not_dens_gain_of_beta_gt272 hB' hc0 hβ x')

/-- **Density-gain-or-terminal dichotomy at c₀ = τ₀²/2**, per regular
floor radius: either `β ≤ 1/(1+τ₀²/2)` and the density gain
`β(1+τ₀²/2) ≤ dens127 S B' x'` holds for some centre (proved,
`dens_gain_of_iiiV272`), or `β > 1/(1+τ₀²/2)` and the density gain is
impossible for every centre (so any supplied dichotomy collapses to
domination by `dom_of_beta_gt272`).  Under the base setup the first
branch always occurs: the second is excluded by the derived (iii-β)
conjunct of `iiiV270_proved_c0`. -/
theorem dens_or_terminal272 {k : ℕ} {γ : Fin k → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    (hregB : IsRegularBohr (Finset.univ.image γ) ρ)
    {S X : Finset G} (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hlink : ∃ x0 : G, X = (S ∩ (bohrSet (Finset.univ.image γ) ρ).image
      (fun b => x0 + b)).image (fun s => s - x0))
    {χ : AddChar G ℂ} (hχact : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {τ0 : ℝ} (hτ0pos : 0 < τ0) (hτ014 : τ0 ≤ 1 / 4)
    (hτ0coeff : τ0 ≤ ‖relCoeff264 X χ‖) :
    ∀ ρ' : ℝ, floor265 (Finset.univ.image γ) ρ τ0 X ≤ ρ' →
      ρ' ≤ 2 * floor265 (Finset.univ.image γ) ρ τ0 X →
      IsRegularBohr (insert χ (Finset.univ.image γ)) ρ' →
      (((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) ≤
          1 / (1 + τ0 ^ 2 / 2) ∧
        ∃ x' : G,
          ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (1 + τ0 ^ 2 / 2) ≤
            dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x') ∨
      (∀ x' : G,
        ¬ ((X.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
            (1 + τ0 ^ 2 / 2) ≤
            dens127 S (bohrSet (insert χ (Finset.univ.image γ)) ρ') x') := by
  intro ρ' hρ'ge hρ'le hreg'
  have hb := floor_interval_bounds270 hρ0 hρ2 hdpos hτ0pos hτ014 hX hXB
    hρ'ge hρ'le
  have hB'ne : (bohrSet (insert χ (Finset.univ.image γ)) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hb.1.le⟩
  by_cases hβle : (X.card : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) ≤
      1 / (1 + τ0 ^ 2 / 2)
  · refine Or.inl ⟨hβle, ?_⟩
    exact dens_gain_of_iiiV272 hρ0 hρ2 hdpos hregB hX hXB hlink hχact
      hτ0pos hτ014 hτ0coeff ρ' hρ'ge hρ'le hreg'
  · refine Or.inr fun x' => ?_
    push_neg at hβle
    have hc0 : (0 : ℝ) < 1 + τ0 ^ 2 / 2 := by
      have h := pow_pos hτ0pos 2
      linarith
    exact not_dens_gain_of_beta_gt272 hB'ne hc0 hβle x'

end Erdos787Analytic.Sub334IiivFix

#print axioms Erdos787Analytic.Sub334IiivFix.coset_weighted_eq272
#print axioms Erdos787Analytic.Sub334IiivFix.coset_unweighted_ge272
#print axioms Erdos787Analytic.Sub334IiivFix.iiiV270_proved_c0
#print axioms Erdos787Analytic.Sub334IiivFix.dens_gain_of_iiiV272
#print axioms Erdos787Analytic.Sub334IiivFix.dom_of_beta_gt272
