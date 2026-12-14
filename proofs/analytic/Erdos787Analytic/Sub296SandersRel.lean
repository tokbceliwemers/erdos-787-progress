import Erdos787Analytic.Sub293SandersIter
import Erdos787Analytic.Sub286BogSharp
import Erdos787Analytic.SandersAssembly
import Erdos787Analytic.RelativeEntropy
import Erdos787Analytic.RelativeMeasure
import Erdos787Analytic.RelativeChang
import Erdos787Analytic.ChangEntropyIncrement
import Erdos787Analytic.FiniteEntropy
import Erdos787Analytic.BohrWeight
import Erdos787Analytic.BohrRegular
import Erdos787Analytic.Sub282Km58
import Erdos787Analytic.MidpointCount

/-!
# Sub264 DRAFT (not compiled): Bohr-relative Sanders step

Scratch only: `C:\Temp\opencode\sub264_sanders_rel.lean`.  Report:
`C:\Temp\opencode\sub264_sanders_rel.md`.  DRAFT-ONLY round: this file
was NOT compiled (full-tree `verify_all.py` running elsewhere; no
lake/lean/elan invoked).  There are no `sorry`s: the one missing
ingredient is isolated as the explicit hypothesis-definition
`RelTransfer264` (§G), and everything else is either proved here from
in-tree lemmas (names grep-verified against the tree) or proved
conditionally on `RelTransfer264`.

Namespace `Erdos787Analytic.Sub296SandersRel`.

Setting (general finite abelian `G`; the application is `G = ZMod N`):
`S ⊆ G` nonempty, `α = |S|/|G|`, `B = Bohr(Γ,ρ)` regular,
`X = S ∩ (x₀+B)` translated to `X₀ ⊆ B`, relative density
`β = |X₀|/|B|`.  The relative Fourier coefficient is
`relCoeff264 X₀ ψ = fourierCoeff (densityOfSubset X₀) ψ`
(= `β⁻¹ E_{μ_B}[1_X conj ψ]` up to the translation phase; see report
§2).  `specFourth`/`compFourth` at `1/4` for `X₀` are the Sub286
definitions applied to the finset `X₀`.

What is proved unconditionally here:
* §B relativised fourth-mass algebra (Sub293 §A applied to `X₀`):
  `1 ≤ specFourth^B`, `¬dom^B ⇒ 1/2 ≤ compFourth^B`,
  `16·compFourth^B ≤ ∑_{off}‖relCoeff‖²`, hence off-mass `≥ 8`;
  relative Parseval with the exact scaling `∑‖relCoeff‖² = (|G|/|B|)/β`.
* §C parametrized relative closeness: maximal dissociated `D' ⊆ E`
  gives `‖χt-1‖ ≤ 1/2` on `Bohr(Γ∪D',ρ')`, `ρ'=1/(4(|D'|+1))`, and
  `‖μ̂_{Bohr(Γ∪D',ρ')}χ‖ ≥ 1/2` on `E` (Sub293 §B relativised).
* §D clean closeness wrapper: in-tree
  `exists_dissociated_bohr_closeness_clean` at `ν=1/2`, with its exact
  radius floor and clean card bound `|Δ|τ² ≤ 2log(2|B|/|X|)+2log2`.
* §F entropy: per-step deficit
  `H_{μ_S}(Φ_{snoc γ χ}) + ½·condMeanSq264 γ μ_S χ ≤ H_{μ_S}(Φ_γ) +
  log|χ(ker Φ_γ)|` (assembly of in-tree `entropy_prod_eq_add_entropy_cond`
  + `sum_mul_entropy_charValue_le` + `entropy_joint_eq_entropy_coordMap_snoc`),
  and Jensen `‖μ̂_A χ‖² ≤ condMeanSq264 γ μ_A χ`
  (`sq_abs_sum_le_sum_sq_abs_condMean`).
* §H termination/budget skeleton conditional on `RelTransfer264`:
  density-growth termination reusing in-tree `exists_dom_le263`,
  abstract entropy step-count, rank `≤1000L²` algebra, and the in-tree
  budget `two_pow_le_K_of_sq263`.

What is NOT proved (the exact gap, §G): `RelTransfer264` itself.
Closeness (§C/§D) alone does not give the relative density gain:
the `B`-average second moment is a triple sum
(`weighted_second_moment124`, MidpointCount:6864), not diagonal
Parseval, and its off-diagonal error `errBound138` can be large
(MidpointCount:11772 caveat; `obstruction142`, :16135, gives
`errBound138 ≥ 3/4` in a concrete case).  See report §§4-5.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub286BogSharp
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub293SandersIter

namespace Erdos787Analytic.Sub296SandersRel

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §A. Relative coefficients, triple term, conditional means -/

/-- Relative Fourier coefficient of `X ⊆ B` at `ψ`: the global
coefficient of the (translated) finset `X₀ ⊆ B`.  With
`β=|X₀|/|B|` this is `β⁻¹·E_{y∼μ_B}[1_X(y) conj ψ(y)]` up to the
translation phase `ψ(x₀)`. -/
noncomputable def relCoeff264 (X : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  fourierCoeff (densityOfSubset X) ψ

theorem relCoeff264_zero {X : Finset G} (hX : X.Nonempty) :
    relCoeff264 X 0 = 1 :=
  fourierCoeff_densityOfSubset_zero hX

/-- The `B`-localised triple-sum term (general-`G` analogue of in-tree
`Sub138LocalizedIncrement.tripleTerm138`, MidpointCount:11495, which is
stated for `ZMod p`; the identity behind it,
`weighted_second_moment124`, MidpointCount:6864, is for general `G`):
`μ̂_Tψ μ̂_Tχ μ̂_Cψ μ̂_Cχ μ̂_B(-ψ-χ)`.  The diagonal `χ=-ψ` terms are the
Parseval terms; the off-diagonal terms are the obstruction. -/
noncomputable def tripleTerm264 (T C B : Finset G) (ψ χ : AddChar G ℂ) : ℂ :=
  fourierCoeff (densityOfSubset T) ψ * fourierCoeff (densityOfSubset T) χ *
    fourierCoeff (densityOfSubset C) ψ * fourierCoeff (densityOfSubset C) χ *
    fourierCoeff (densityOfSubset B) (-ψ - χ)

/-- Weighted squared fibre conditional means of `conj χ` under `p`
given the coordinate map of `γ`:
`Q_γ(p,χ) = ∑_v P_v ‖E_p[conj χ | Φ_γ=v]‖²`, with `P_v` the
`p`-mass of the fibre.  Exactly the sum in the RHS of in-tree
`sum_mul_entropy_charValue_le` (ChangEntropyIncrement:454) and of
`sq_abs_sum_le_sum_sq_abs_condMean` (FiniteEntropy:682). -/
noncomputable def condMeanSq264 {k : ℕ} (γ : Fin k → AddChar G ℂ) (p : G → ℝ)
    (χ : AddChar G ℂ) : ℝ :=
  ∑ v, (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i) *
    ‖(∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v),
        (p i : ℂ) * (starRingEnd ℂ) (χ i)) /
      ((∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), p i : ℝ) : ℂ)‖ ^ 2

/-- Antitonicity of Bohr sets in the frequency finset. -/
theorem bohrSet_subset_of_subset264 {Γ₁ Γ₂ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (h : Γ₁ ⊆ Γ₂) : bohrSet Γ₂ ρ ⊆ bohrSet Γ₁ ρ := by
  intro t ht
  rw [mem_bohrSet] at ht ⊢
  exact fun γ hγ => ht γ (h hγ)

/-- An active character (`χ` nonconstant on `ker Φ_γ`) does not lie in
the range of `γ`; adjoining it raises the coordinate rank by one. -/
theorem not_mem_image_of_active264 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : ∃ y ∈ coordKer γ, χ y ≠ 1) :
    χ ∉ Finset.univ.image γ := by
  intro hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  obtain ⟨y, hy, hyχ⟩ := hχ
  exact hyχ (by rw [← hi]; exact mem_coordKer.mp hy i)

/-! ## §B. Relativised fourth-mass algebra and Parseval scaling -/

/-- `1 ≤ specFourth^B` (trivial character, `relCoeff264 X 0 = 1`). -/
theorem one_le_specFourthRel264 {X : Finset G} (hX : X.Nonempty) :
    (1 : ℝ) ≤ specFourth X (1 / 4 : ℝ) :=
  one_le_specFourth263 hX

/-- Failure of relative domination at `1/4` forces `1/2 ≤ compFourth^B`. -/
theorem half_le_compFourthRel_of_not_dom264 {X : Finset G} (hX : X.Nonempty)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) ≤ compFourth X (1 / 4 : ℝ) :=
  half_le_compFourth_of_not_dom263 hX hnd

/-- `16 * compFourth^B ≤ ∑_{off} ‖relCoeff264‖²`. -/
theorem sixteen_mul_compFourthRel_le264 (X : Finset G) :
    16 * compFourth X (1 / 4 : ℝ) ≤
      ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖relCoeff264 X ψ‖),
        ‖relCoeff264 X ψ‖ ^ 2 :=
  sixteen_mul_compFourth_le263 X

/-- **Off-spectrum relative `L²` mass `≥ 8` from `¬dom^B`** (the
relativised Sub293 §A computation; `relCoeff264` is definitionally
`fourierCoeff (densityOfSubset X)`, so the in-tree algebra applies
verbatim with `X₀` in place of `S`). -/
theorem eight_le_sum_sq_off_rel264 {X : Finset G} (hX : X.Nonempty)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)) :
    (8 : ℝ) ≤ ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => ¬ (1 / 4 : ℝ) ≤ ‖relCoeff264 X ψ‖),
        ‖relCoeff264 X ψ‖ ^ 2 := by
  have hcomp := half_le_compFourthRel_of_not_dom264 hX hnd
  have h16 := sixteen_mul_compFourthRel_le264 X
  linarith [hcomp, h16]

/-- Relative Parseval (global for `X₀`): `∑_ψ‖relCoeff264‖² = |G|/|X₀|`.
-/
theorem sum_relCoeff_sq_eq264 {X : Finset G} (hX : X.Nonempty) :
    (∑ ψ : AddChar G ℂ, ‖relCoeff264 X ψ‖ ^ 2) =
      (Fintype.card G : ℝ) / (X.card : ℝ) :=
  sum_norm_fourierCoeff_density_sq127 hX

/-- The Parseval scaling obstruction in one line: with
`β = |X|/|B|`, `∑‖relCoeff‖² = (|G|/|B|)/β`, **not** `1/β`.
The factor `|G|/|B| ≥ 1` is exactly what the global Parseval
argument of Sub293 §§B-C loses when relativised naively. -/
theorem sum_relCoeff_sq_eq_div264 {X B : Finset G}
    (hX : (0 : ℝ) < (X.card : ℝ)) (hB : (0 : ℝ) < (B.card : ℝ))
    (hG : (0 : ℝ) < (Fintype.card G : ℝ)) :
    (Fintype.card G : ℝ) / (X.card : ℝ) =
      ((Fintype.card G : ℝ) / (B.card : ℝ)) / ((X.card : ℝ) / (B.card : ℝ)) := by
  field_simp [hX.ne', hB.ne', hG.ne']

/-- The global density gain for `X₀` (Sub293 off-spectrum step applied
to `X₀`) is `≥ 3|X₀|/|G|` on some translate of a Bohr set `C'`;
divided by the relative density `β=|X|/|B|` this is only
`3|B|/|G|` (next lemma) — the collapse noted in Sub263 report §3.
This is **not** a relative density gain. -/
theorem exists_global_gain_rel264 {X : Finset G} (hX : X.Nonempty)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)) :
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ) (x : G),
      3 * ((X.card : ℝ) / (Fintype.card G : ℝ)) ≤ dens127 X (bohrSet D' ρ') x := by
  obtain ⟨D', ρ', x, _h1, _h2, _h3, _h4, _h5, _h6, hdens3, _h8⟩ :=
    sanders_step_offspec263 hX hnd
  exact ⟨D', ρ', x, hdens3⟩

theorem global_gain_div_relDensity_eq264 {X B : Finset G}
    (hX : (0 : ℝ) < (X.card : ℝ)) (hB : (0 : ℝ) < (B.card : ℝ))
    (hG : (0 : ℝ) < (Fintype.card G : ℝ)) :
    3 * ((X.card : ℝ) / (Fintype.card G : ℝ)) /
        ((X.card : ℝ) / (B.card : ℝ)) =
      3 * ((B.card : ℝ) / (Fintype.card G : ℝ)) := by
  field_simp [hX.ne', hB.ne', hG.ne']

/-! ## §C. Parametrised relative closeness (Sub293 §B relativised) -/

/-- Maximal dissociated `D' ⊆ E` gives `1/2`-closeness of all of `E`
on the sub-Bohr set `Bohr(Γ∪D',ρ') ⊆ Bohr(Γ,ρ')`, via the in-tree
representation lemma `norm_sub_one_le_of_rep`
(RelativeCloseness:116) applied with frequency finset `Γ∪D'`.
Also `‖μ̂_{Bohr(Γ∪D',ρ')}χ‖ ≥ 1/2` on `E`.  This is the closeness
input; by itself it does **not** give a relative density gain (§E). -/
theorem exists_rel_bohr_closeness264 {Γ : Finset (AddChar G ℂ)}
    (E : Finset (AddChar G ℂ)) (h0E : (0 : AddChar G ℂ) ∉ E) :
    ∃ (D' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      DissociatedSet D' ∧ D' ⊆ E ∧ ρ' = 1 / (4 * ((D'.card : ℝ) + 1)) ∧
      0 < ρ' ∧ (bohrSet (Γ ∪ D') ρ').Nonempty ∧
      bohrSet (Γ ∪ D') ρ' ⊆ bohrSet Γ ρ' ∧
      (∀ χ ∈ E, ∀ t ∈ bohrSet (Γ ∪ D') ρ', ‖χ t - 1‖ ≤ 1 / 2) ∧
      (∀ χ ∈ E, (1 / 2 : ℝ) ≤
        ‖fourierCoeff (densityOfSubset (bohrSet (Γ ∪ D') ρ')) χ‖) ∧
      (((ρ' / 10) ^ (Γ ∪ D').card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ ∪ D') ρ').card : ℝ)) := by
  classical
  obtain ⟨D', hDsub, hDdis, hDmax, -⟩ := exists_maximal_dissociated_span E
  set d : ℝ := (D'.card : ℝ) with hddef
  set ρ' : ℝ := 1 / (4 * (d + 1)) with hρ'def
  have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ'pos : 0 < ρ' := by rw [hρ'def]; positivity
  have hρ'nn : (0 : ℝ) ≤ ρ' := hρ'pos.le
  have hB'ne : (bohrSet (Γ ∪ D') ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hρ'nn⟩
  have hsub : bohrSet (Γ ∪ D') ρ' ⊆ bohrSet Γ ρ' :=
    bohrSet_subset_of_subset264 Finset.subset_union_left
  have hclose : ∀ χ ∈ E, ∀ t ∈ bohrSet (Γ ∪ D') ρ', ‖χ t - 1‖ ≤ 1 / 2 := by
    intro χ hχ t ht
    obtain ⟨S₁, hS₁, T₁, hT₁, hrep⟩ :=
      exists_subset_add_eq_sum_of_maximal_dissociated hDdis hDmax hDsub hχ
    have h1 := norm_sub_one_le_of_rep ht hS₁ hT₁ hrep
    have hcardle : S₁.card + T₁.card ≤ 2 * D'.card := by
      have hSle := Finset.card_le_card hS₁
      have hTle := Finset.card_le_card hT₁
      omega
    have hcastle : (((S₁.card + T₁.card : ℕ)) : ℝ) ≤ 2 * d := by
      rw [hddef]
      exact_mod_cast hcardle
    refine le_trans h1 (le_trans
      (mul_le_mul_of_nonneg_right hcastle hρ'nn) ?_)
    rw [hρ'def, mul_one_div,
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (d + 1))]
    have heq : (1 / 2 : ℝ) * (4 * (d + 1)) = 2 * d + 2 := by ring
    rw [heq]
    linarith [hdnn]
  have hBspec : ∀ χ ∈ E, (1 / 2 : ℝ) ≤
      ‖fourierCoeff (densityOfSubset (bohrSet (Γ ∪ D') ρ')) χ‖ := by
    intro χ hχ
    rw [fourierCoeff_densityOfSubset_apply hB'ne]
    have havg := norm_avg_conj_sub_one_le263 hB'ne (hclose χ hχ)
    have htri := abs_norm_sub_norm_le
      (((bohrSet (Γ ∪ D') ρ').card : ℂ)⁻¹ *
        ∑ t ∈ bohrSet (Γ ∪ D') ρ', (starRingEnd ℂ) (χ t)) (1 : ℂ)
    rw [norm_one] at htri
    have habs := (abs_le.mp (le_trans htri havg)).1
    linarith [habs]
  have hρ'le2 : ρ' ≤ 2 := by
    rw [hρ'def]
    have h1 : (1 : ℝ) / (4 * (d + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith [hdnn])
    linarith [h1]
  have hsize := pow_card_mul_le_card_bohrSet (Γ := Γ ∪ D') (ρ := ρ') hρ'nn hρ'le2
  exact ⟨D', ρ', hDdis, hDsub, rfl, hρ'pos, hB'ne, hsub, hclose, hBspec, hsize⟩

/-! ## §D. Clean relative closeness wrapper (in-tree, verbatim form) -/

/-- Clean Chang--Sanders closeness at `ν=1/2` for `X ⊆ B=Bohr(Γ,ρ)`
regular: in-tree `exists_dissociated_bohr_closeness_clean`
(SandersAssembly:277) with `δ=τ`.  Radius floor and card bound are
the in-tree ones, transcribed.  Note the conclusion's `Δ` is only
known to lie in `Spec_τ(X₀)`; dissociativity-modulo is the separate
in-tree `exists_dissociatedModulo_card_bound` (SandersAssembly:50),
whose `Δ` is dissociated modulo `bohrLargeSpec Γ ρ'`. -/
theorem exists_rel_closeness_clean264 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hregB : IsRegularBohr Γ ρ)
    (hdpos : 0 < (Γ.card : ℝ))
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ Δ : Finset (AddChar G ℂ),
      Δ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => τ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      (Δ.card : ℝ) * τ ^ 2 ≤
        2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
        ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ 1 / 2 ∧
        ((ρ * (1 / 2) * τ ^ 2) /
          (1000000 * (Γ.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2)))) ≤ ρ'' ∧
        ∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar G ℂ => τ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ 1 / 2 :=
  exists_dissociated_bohr_closeness_clean (ν := 1 / 2) hρ0 hρ2 hregB hdpos
    hX hXne hτ hτ1 (by norm_num) (by norm_num)

/-! ## §F. Entropy: per-step deficit and conditional-mean Jensen -/

/-- Per-step entropy deficit for adjoining one active character,
under the fixed uniform distribution `μ_S`:
`H(Φ_{snoc γ χ}) + ½·Q_γ(μ_S,χ) ≤ H(Φ_γ) + log|χ(ker Φ_γ)|`.
Assembly of in-tree `entropy_prod_eq_add_entropy_cond`
(FiniteEntropy:838), `sum_mul_entropy_charValue_le`
(ChangEntropyIncrement:454) and
`entropy_joint_eq_entropy_coordMap_snoc` (ChangEntropyIncrement:299).
Note the direction: in-tree telescoping budgets the **deficit**
`log|χ(ker Φ)| - ΔH ≥ ½Q`, not a lower bound on `ΔH` itself. -/
theorem entropy_snoc_add_half_condMeanSq_le264 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {χ : AddChar G ℂ} (hχ : ∃ y ∈ coordKer γ, χ y ≠ 1)
    {S : Finset G} (hS : S.Nonempty) :
    entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage (Fin.snoc γ χ) i = v),
          (if i ∈ S then ((S.card : ℝ))⁻¹ else 0 : ℝ)) +
        (1 / 2) * condMeanSq264 γ (fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0) χ ≤
      entropy (fun v => ∑ i ∈ Finset.univ.filter
          (fun i => coordMapImage γ i = v),
          (if i ∈ S then ((S.card : ℝ))⁻¹ else 0 : ℝ)) +
        Real.log (((coordKer γ).image χ).card : ℝ) := by
  classical
  set pS : G → ℝ := fun i => if i ∈ S then ((S.card : ℝ))⁻¹ else 0 with hpSdef
  have hp : ∀ i, 0 ≤ pS i := fun i => uniformSubset_nonneg i
  have hp1 : ∑ i, pS i = 1 := sum_uniformSubset_eq_one hS
  have hchain := entropy_prod_eq_add_entropy_cond pS hp hp1
    (coordMapImage γ) (charImage χ)
  have hcond := sum_mul_entropy_charValue_le hχ pS hp hp1
  have hj := entropy_joint_eq_entropy_coordMap_snoc γ χ pS hp
  have hQ : condMeanSq264 γ pS χ =
      ∑ v, (∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), pS i) *
        ‖(∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v),
            (pS i : ℂ) * (starRingEnd ℂ) (χ i)) /
          ((∑ i ∈ Finset.univ.filter (fun i => coordMapImage γ i = v), pS i : ℝ) : ℂ)‖ ^ 2 :=
    rfl
  rw [hQ]
  linarith [hchain, hcond, hj]

/-- Jensen: the squared global coefficient is at most the weighted
squared fibre conditional means, for `p = μ_A` (any nonempty `A`,
in particular `A=S` globally or `A=X₀` relatively):
`‖μ̂_A χ‖² ≤ Q_γ(μ_A,χ)`.  In-tree:
`sq_abs_sum_le_sum_sq_abs_condMean` (FiniteEntropy:682) +
`sum_uniformSubset_mul_conj_eq_fourierCoeff` (ChangEntropyIncrement:153).
Consequently the in-tree active term `½‖μ̂_Sχ‖²` of
`sum_activeFourierTerm_le_log_div` (ChangEntropyIncrement:975) is
`≤ ½Q`; the `Q`-telescoping `∑½Q_j ≤ log(|G|/|S|)` is the assembly
of §F above with `card_coordKer_eq_card_image_mul_card_coordKer_snoc`
(CoordinateFibers:339) and data processing (`relEntropy_map_le`,
FiniteEntropy:585; `relEntropy_uniform_eq_log_card_sub_entropy`, :1165;
`relEntropy_subset_uniform`, :355) — see report §6, Lemma E2. -/
theorem norm_fourierCoeff_sq_le_condMeanSq264 {k : ℕ} {γ : Fin k → AddChar G ℂ}
    {A : Finset G} (hA : A.Nonempty) (χ : AddChar G ℂ) :
    ‖fourierCoeff (densityOfSubset A) χ‖ ^ 2 ≤
      condMeanSq264 γ (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0) χ := by
  classical
  set pA : G → ℝ := fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0 with hpAdef
  have hp : ∀ i, 0 ≤ pA i := fun i => uniformSubset_nonneg i
  have hp1 : ∑ i, pA i = 1 := sum_uniformSubset_eq_one hA
  have hJ := sq_abs_sum_le_sum_sq_abs_condMean pA hp hp1
    (coordMapImage γ) (fun i => (starRingEnd ℂ) (χ i))
  rw [sum_uniformSubset_mul_conj_eq_fourierCoeff hA χ] at hJ
  exact hJ

/-! ## §G. The missing transfer lemma (target statement, as hypothesis) -/

/-- **Target: Bohr-relative Sanders transfer `RelTransfer264 c₀ c₁`.**
For every ordered frequency family `γ` (range `Γ`), regular
`B=Bohr(Γ,ρ)`, nonempty `X₀ ⊆ B` with `¬dom^B(X₀)`, there exist one
active character `χ` (nonconstant on `ker Φ_γ`, hence
`χ ∉ range γ` by `not_mem_image_of_active264`), a scale
`0<τ≤1/4` with `τ ≤ ‖relCoeff264 X₀ χ‖`, a regular sub-radius `ρ'`
with the clean-closeness floor at `(ν,δ)=(1/2,τ)`, a translate centre
`x'`, such that the relative density in `x'+Bohr(Γ∪{χ},ρ')` is
`≥ β(1+c₀)` and the entropy active gain under the **fixed** `μ_S`
satisfies `c₁ ≤ Q_γ(μ_S,χ)/2`.

STATUS: **not proved, not in tree.**  §C/§D closeness gives candidates
`Δ`/`D'` of uncontrolled size and `‖μ̂_C‖≥1/2` on a spectrum, but
neither the `B`-average density gain (triple-sum obstruction, §E) nor
`Q_γ(μ_S,χ) ≥ 2c₁` (fibre conditional means under `μ_S` vs spectrum
of `X₀`) follows from closeness_clean alone.  Constants `c₀,c₁>0`
are to be absolute; the draft termination in §H only needs
`c₀>0` (density) resp. `c₁>0` (entropy budget). -/
def RelTransfer264 (c₀ c₁ : ℝ) : Prop :=
  ∀ {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ)
    (hnd : ¬ compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)),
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

/-- Relative dichotomy, conditional on `RelTransfer264`: either
relative fourth-mass domination for `X₀`, or the rank-`+1` transfer
step.  (Immediate by cases from the definition; the content is
entirely in `RelTransfer264`.) -/
theorem rel_dichotomy_of_transfer264 {c₀ c₁ : ℝ} (hT : RelTransfer264 (G := G) c₀ c₁)
    {k : ℕ} (γ : Fin k → AddChar G ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hreg : IsRegularBohr (Finset.univ.image γ) ρ)
    (hdpos : 0 < ((Finset.univ.image γ).card : ℝ))
    {S X : Finset G} (hS : S.Nonempty) (hX : X.Nonempty)
    (hXB : X ⊆ bohrSet (Finset.univ.image γ) ρ) :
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
  by_cases hdom : compFourth X (1 / 4 : ℝ) < (1 / 2 : ℝ) * specFourth X (1 / 4 : ℝ)
  · exact Or.inl hdom
  · exact Or.inr (hT γ hρ0 hρ2 hreg hdpos hS hX hXB hdom)

/-! ## §H. Termination and budget skeleton (conditional on the step) -/

/-- Density termination: relative densities `β_j ≤ 1` growing by
`(1+c₀)` at every non-dominating step reach domination within
`log(4/β₀)/log(1+c₀)+1` steps.  Reuses in-tree `exists_dom_le263`
(Sub293SandersIter:482) applied to `β_j/2` (to meet its `≤1/2`
hypothesis); the `4/β₀` in place of `2/β₀` is the only loss. -/
theorem exists_rel_dom_le264 {β : ℕ → ℝ} {c₀ : ℝ} {Dom : ℕ → Prop}
    (hβpos : 0 < β 0) (hβle : ∀ j, β j ≤ 1) (hc₀ : 0 < c₀)
    (hstep : ∀ j, Dom j ∨ β j * (1 + c₀) ≤ β (j + 1)) :
    ∃ j, Dom j ∧ (j : ℝ) ≤ Real.log (4 / β 0) / Real.log (1 + c₀) + 1 := by
  obtain ⟨j, hjDom, hjle⟩ := exists_dom_le263 (a := fun j => β j / 2)
    (α0 := β 0 / 2) (c := c₀) (Dom := Dom)
    (by linarith [hβpos]) (by linarith [hβle 0]) hc₀ rfl
    (fun j => by linarith [hβle j])
    (fun j => (hstep j).elim Or.inl (fun h => Or.inr (by linarith [h])))
  refine ⟨j, hjDom, ?_⟩
  have h4 : (2 : ℝ) / (β 0 / 2) = 4 / β 0 := by
    field_simp [ne_of_gt hβpos]
    ring
  rw [h4] at hjle
  exact hjle

/-- Entropy step count (abstract): if every step gains active
entropy `≥ c₁` and the total active budget is `≤ L`, then
`steps · c₁ ≤ L`.  To be instantiated with `a_j = Q/2` and
`L = log(|G|/|S|)` once Lemma E2 (report §6) is assembled. -/
theorem mul_le_of_forall_le_and_sum_le264 {a : ℕ → ℝ} {n : ℕ} {c₁ L : ℝ}
    (hge : ∀ j ∈ Finset.range n, c₁ ≤ a j)
    (hsum : (∑ j ∈ Finset.range n, a j) ≤ L) :
    (n : ℝ) * c₁ ≤ L := by
  calc (n : ℝ) * c₁ = ∑ _j ∈ Finset.range n, c₁ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range n, a j := Finset.sum_le_sum hge
    _ ≤ L := hsum

/-- Rank algebra: initial rank `≤32L` plus `≤968L²` steps (for
`L ≥ 1`) gives total rank `≤1000L²` — the hypothesis shape of the
in-tree quadratic budget `two_pow_le_K_of_sq263`. -/
theorem rank_add_le264 {k0 steps : ℕ} {L : ℝ}
    (hk0 : (k0 : ℝ) ≤ 32 * L) (hsteps : (steps : ℝ) ≤ 968 * L ^ 2)
    (hL1 : 1 ≤ L) :
    ((k0 + steps : ℕ) : ℝ) ≤ 1000 * L ^ 2 := by
  have hLL : L ≤ L ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (by linarith [hL1]) hL1
  have hcast : ((k0 + steps : ℕ) : ℝ) = (k0 : ℝ) + (steps : ℝ) := by
    push_cast
    ring
  rw [hcast]
  linarith [hk0, hsteps, hLL]

/-- Budget wrapper: rank `d ≤ 1000L²`, `L ≤ 724log x + 5`,
`2^88 ≤ x` give `2^d ≤ 8exp(363x)` — in-tree
`two_pow_le_K_of_sq263` (Sub293SandersIter:564), needs
`2^88 ≤ x`; see report §7 for the recomputation at
`d ≤ 32L + steps` with `steps = O(L)`. -/
theorem two_pow_le_K_rel264 {d : ℕ} {x L : ℝ}
    (hd : (d : ℝ) ≤ 1000 * L ^ 2) (hL0 : 0 ≤ L)
    (hx88 : (2 : ℝ) ^ 88 ≤ x)
    (hL : L ≤ 724 * Real.log x + 5) :
    ((2 : ℝ) ^ d) ≤ 8 * Real.exp (363 * x) :=
  two_pow_le_K_of_sq263 hd hL0 hx88 hL

end Erdos787Analytic.Sub296SandersRel
