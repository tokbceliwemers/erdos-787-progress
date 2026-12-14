import Erdos787Analytic.Sub511Defect
import Erdos787Analytic.Sub520Equi2
import Erdos787Analytic.Sub510Fibre
import Erdos787Analytic.Sub512Uniform2
import Erdos787Analytic.Sub545Dom

/-!
# Sub495 — fibre equidistribution over the prescribed `Γ = Spec_{1/2}` basis
# via an enlarged spectral span: priced-route refutation (B)

Scratch only: `C:\Temp\opencode\sub495_spectral.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub549Spectral`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub495_spectral.lean` (retry once). No sorry.
Never edit `proofs/`.

## Verdict (B): the enlarged-span spectral route is budget-refuted *as priced*

The question was whether `S` is equidistributed over the fibres of the
prescribed `Γ` (the maximal dissociated `Spec_{1/2}(S)` basis of Sub505),
with relative error `εeq ≤ 1/(10000·9216k²)`, by enlarging to
`Γ' = Γ₀ ∪ Spec_τ(S)` (Sub511: `τ = epsp/4`, Bohr radius `min ρ (epsp/2)`)
and using `Γ'`-fibre equidistribution, which would imply `Γ`-fibre
equidistribution by union of fibres.

What is proved here, § by §:

* **Prescribed-`Γ` span inclusion is fine (§1).** `Γ ⊆ Spec_{1/2}(S)
  ⊆ Spec_τ(S)` for every `τ ≤ 1/2` (`spec486_subset_specOf495`), hence
  `Γ ⊆ Γ₀ ∪ Spec_{epsp/4}` for `epsp ≤ 2` irrespective of `Γ₀`
  (`basis_subset_spectral495`), and `spanChars486 Γ ⊆ spanChars486 Γ'`
  (`span_basis_le_spectral495`).  Sub511's `Γ₀` may be taken to be the
  prescribed finset `Γ` itself; either way the inclusion holds.
* **Fibre-union transfer is fine (§2), in pointwise form.**  If every
  fine (`Γ'`) fibre density is `≥ β` (resp. `≤ β`, resp. within `δ` of
  `α`), so is every coarse (`Γ`) fibre density
  (`fiberDens_ge/le/abs_of_fine495`, via Sub510 `smooth487_eq_avg487`
  with `B' = coordKer γ`), and hence the averaged form `(i')_avg` of
  Sub510 for `γ` (`equipAvg_of_pointwise_fine495`, modulo the separate
  out-of-span `(ii)` for `γ`).  Note: `(i')_avg` for `γ'` *alone* does
  not transfer by this argument (the shift `V + y` need not lie in `S`).
* **The price/error tradeoff does not close (§§3–5).**  Sub511's
  pointwise `L²` defect on `Bohr(Γ₀ ∪ Spec_{epsp/4}, min ρ (epsp/2))` is
  `≤ epsp²α²α_L` (`pointwise_spectral487`).  The only in-tree extraction
  to *pointwise* relative fibre/smoothed-density error `εeq` is Sub520's,
  which loses `√N` (`defect_pointwise_sq_le489`) and therefore *requires*
  `epsp² ≤ εeq²α_L/N` (`epsp_sq_le489`, aliased as
  `required_epsp_sq495`).  But Sub511's Parseval dimension price is
  `|Γ'| ≤ |Γ₀| + 16/(α·epsp²)` (`spectral_card_price495`, from
  `spec_card_mul_sq_le266`: `|Spec_δ|δ² ≤ 1/α`), and the sharper Chang
  dissociated-span price is `|D| ≤ 2τ⁻²log(1/α)` at `τ = epsp/4`, i.e.
  `32·log(1/α)/epsp²` (`chang_dim_le495`, from
  `card_mul_sq_le_two_mul_log_of_dissociated`:
  `|σ|·η² ≤ 2log(|G|/|A|)`).  Under the required `epsp² ≤ εeq²α_L/N`
  with `α, α_L, εeq ≤ 1`, both prices are `≥ 16N`
  (`parseval_price_ge495`, `chang_price_ge495`).  The cover budget of
  Sub523 (`dim·log2 + ET + ER ≤ 363kf + log 8`) forces in particular
  `dim ≤ 524kf + 3` (the prompt's `523kf` form drops the `log 8`
  slack; immaterial below since both prices are `≥ 16N`).  Hence no
  `epsp` satisfies both the Sub520 requirement and either price
  `≤ 523kf` once `16N > 523kf`
  (`no_spectral_budget495`, `no_spectral_budget_chang495`); conversely a
  price `≤ 523kf` forces `epsp² ≥ 16/(α·523kf)` (Parseval) resp.
  `epsp² ≥ 32log(1/α)/(523kf)` (Chang)
  (`epsp_sq_ge_of_parseval_budget495`, `..._chang_...`), whose
  Sub520-certified relative error `√(N·epsp²/α_L)` is then `≫ εeq`.
  The exponent form of the same obstruction: if an extraction gave
  `τ ≤ εeq·exp(-c·log(1/α))` for some `c ≥ 0`, then at the tiny-density
  regime `log(1/α) ≥ 724·log kf` the Chang price `2τ⁻²log(1/α)`
  exceeds `523kf` already from the factor `εeq⁻² ≥ (10000·9216kf²)²`
  (`chang_price_gt_of_tau_le495`); the factor
  `exp(2c·log(1/α)) = kf^{1448c}` in the worst-case pricing only makes
  it larger.  At genuine scale `kf ≥ 2^88` one has `log kf ≥ 60`
  (`sixty_le_log_two_pow88_495`).

  **Scope of the refutation (load-bearing distinction).**  This refutes
  the route *as priced by the in-tree upper-bound lemmas* (Sub511
  Parseval price, Chang dissociated price, Sub520 `√N` extraction): the
  *certified* dimension exceeds the budget whenever the *certified*
  error meets `εeq`.  Chang/Parseval are upper bounds on `|Spec_τ|`
  (resp. on a dissociated spanning subset); they are not lower bounds
  for a particular `S`, whose actual spectrum could be smaller.  So
  (B) is a budget-refutation of this proof strategy at genuine scale,
  not a counterexample to fibre equidistribution itself.  Two further
  in-tree obstructions show the strategy has no repair along its own
  lines: (a) with Bohr smoothing `L`, `DefectAvg486` is vacuous
  (`rel_L = 0` out-of-span, Sub504 §3; at collapsed scale it holds with
  `epsp = 0` for *every* `A, γ`, Sub510 — reproved here as the witness
  `defectAvg_zero_and_fibre_small495` on `ZMod 8`, where simultaneously
  a fibre density is `1/4 < α/2`); (b) Sub317's `LpSampling267` route in
  Sub511 §5 is priced at `|Γ''| ≲ exp(2·Dexp)`, doubly exponential.
* **Is fibre equidistribution even needed? (§6) No for the Dom route;
  yes-but-insufficient for the WeightedAt route.**
  Sub545 `config494_of_sameCentre` (aliased as
  `config_of_dom_interfaces495`) produces the configuration `Dom438`
  data from `RowKept494 + MomentKM492avg` (+ good shift, density floor,
  threshold, `|Γ| ≤ 8000log k + 24000`) — no `Equip486/487`, no
  `(i')_avg`, no `DefectAvg486`, no `EquidZMod490`.  Its `εeq` is the
  `MomentKM492avg` parameter (`εeq ≤ 1/(10000·9216k²)`, Sub545
  `budget494`), not a fibre error.  The WeightedAt route
  (Sub488: `FibreUniformInt255 ⇒ WeightedAt`) via Sub507/Sub510 does
  consume fibre equidistribution: `uniform_of_equipAvg495` is Sub510
  `uniformZModAvg487`, `|V|² ≤ LamAvg487·pairSet` with
  `LamAvg487 α θ (α/2) N = 4/α + 16θN` (`lamAvg487_half495`).  But the
  `(ii)` out-of-span `L²` bound `Σ_out‖rel_{2S}‖² ≤ θ` at the strength
  `16θN ≤ (Dd kf)^198` (Sub507 §7) is false-strength: Parseval gives
  total mass `1/α_{2S}` (`parseval_total495`), so for `γ = ∅` the
  out-of-span mass is exactly `1/α_A - 1`
  (`outsum_gammaEmpty495`, using `relCoeff264 A 0 = 1`), a fixed
  positive constant in the Sub512 Stanley/hole family (there `≥ 1/65`,
  `.md` §6), while the required `θ ≤ (Dd kf)^198/(16N) → 0`.  The
  choice `γ0 ≈ α/2` (Sub545 good shift, `γ0 ≥ α/2`) only gives
  `γ0⁻¹ ≤ 2/α` (`gamma0_inv_le495`), the kernel bound `Bnd = 2/α` of
  Sub545; it does not improve `θ`, which is an `N⁻¹`-scale requirement
  against an `α⁻¹`-scale Parseval total.  And Sub512
  (`uniform_not_of_fibre_max495`, aliased) shows `(i')` exact
  (`γ = ∅`: fibre density `≡ α`) plus max-form `(ii')` `≤ 1/2` does
  not imply `UniformInt` at loss `(Dd kf)^198` at all.  So on the
  WeightedAt route, fibre equidistribution is necessary for the
  Sub510 `(i')_avg` input but the binding obstruction is `(ii)`, not
  the fibre error priced in §§3–5.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub549Spectral

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Audit checks (exact in-tree statements used below) -/

#check @Erdos787Analytic.Sub511Defect.pointwise_spectral487
#check @Erdos787Analytic.Sub511Defect.card_union_spec_le487
#check @Erdos787Analytic.Sub520Equi2.epsp_sq_le489
#check @Erdos787Analytic.Sub520Equi2.defect_pointwise_sq_le489
#check @Erdos787Analytic.card_mul_sq_le_two_mul_log_of_dissociated
#check @Erdos787Analytic.Sub305L2Sampling.spec_card_mul_sq_le266
#check @Erdos787Analytic.Sub510Fibre.smooth487_eq_avg487
#check @Erdos787Analytic.Sub510Fibre.uniformZModAvg487
#check @Erdos787Analytic.Sub512Uniform2.exists_equip487_not_uniform487_dd198
#check @Erdos787Analytic.Sub545Dom.config494_of_sameCentre

/-! ## §1. Prescribed-`Γ` span inclusion through the enlarged spectral span -/

/-- **Span monotonicity (finset annihilator form):** enlarging the
frequency finset enlarges its span.  `spanChars486 Γ` is triviality on
`ker Φ_Γ`; if `Γ ⊆ Γ'` then `ker Φ_Γ' ⊆ ker Φ_Γ`, so triviality on the
latter implies triviality on the former. -/
theorem spanChars486_mono495 {Γ Γ' : Finset (AddChar G ℂ)} (hΓΓ' : Γ ⊆ Γ') :
    Sub505Basis.spanChars486 Γ ⊆ Sub505Basis.spanChars486 Γ' := by
  intro ψ hψ
  rw [Sub505Basis.mem_spanChars486] at hψ ⊢
  intro t ht
  exact hψ t (fun γ hγ => ht γ (hΓΓ' hγ))

/-- **`Spec_{1/2} ⊆ Spec_τ` for `τ ≤ 1/2`** (both spectra are for
`relCoeff264 S`, i.e. `fourierCoeff (densityOfSubset S)`; `spec486`
spells the `1/2` case, `specOf262` the general `τ` case). -/
theorem spec486_subset_specOf495 {S : Finset G} {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    Sub505Basis.spec486 S ⊆
      Sub287Km85.specOf262 (densityOfSubset S) τ := by
  intro ψ hψ
  rw [Sub505Basis.mem_spec486] at hψ
  rw [Sub287Km85.mem_specOf262]
  exact le_trans hτ hψ

/-- **Prescribed basis inside the Sub511 enlarged span:** if `Γ` is the
Sub505 basis (`Γ ⊆ Spec_{1/2}(S)`) then `Γ ⊆ Γ₀ ∪ Spec_{epsp/4}(S)` for
every `Γ₀`, as soon as `epsp/4 ≤ 1/2` — in particular for Sub511's
`0 < epsp ≤ 1`.  (If instead `Γ ⊆ Γ₀` by choice, this is immediate too;
the point is that no choice of `Γ₀` is needed.) -/
theorem basis_subset_spectral495 {Γ Γ₀ : Finset (AddChar G ℂ)} {A : Finset G}
    (hΓ : Γ ⊆ Sub505Basis.spec486 A) {epsp : ℝ} (he : epsp ≤ 2) :
    Γ ⊆ Γ₀ ∪ Sub287Km85.specOf262 (densityOfSubset A) (epsp / 4) := by
  intro ψ hψ
  exact Finset.mem_union_right _
    ((spec486_subset_specOf495 (S := A) (τ := epsp / 4) (by linarith)) (hΓ hψ))

/-- **Span inclusion for the prescribed basis:** `span Γ ⊆ span Γ'` for
`Γ' = Γ₀ ∪ Spec_{epsp/4}(μ_S)`. -/
theorem span_basis_le_spectral495 {Γ Γ₀ : Finset (AddChar G ℂ)} {A : Finset G}
    (hΓ : Γ ⊆ Sub505Basis.spec486 A) {epsp : ℝ} (he : epsp ≤ 2) :
    Sub505Basis.spanChars486 Γ ⊆
      Sub505Basis.spanChars486
        (Γ₀ ∪ Sub287Km85.specOf262 (densityOfSubset A) (epsp / 4)) :=
  spanChars486_mono495 (basis_subset_spectral495 hΓ he)

/-- **Kernel antitonicity for families:** if the `γ`-frequencies are
among the `γ'`-frequencies, then `ker Φ_γ' ⊆ ker Φ_γ` (fine kernel is
smaller). -/
theorem coordKer_subset_of_image_subset495 {r r' : ℕ}
    {γ : Fin r → AddChar G ℂ} {γ' : Fin r' → AddChar G ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ') :
    coordKer γ' ⊆ coordKer γ := by
  intro y hy
  rw [mem_coordKer] at hy ⊢
  intro i
  have hmem : γ i ∈ Finset.univ.image γ' :=
    hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
  rw [← hj]
  exact hy j

/-- The coarse kernel `coordKer γ` is invariant under fine-kernel
translations (the periodicity hypothesis of Sub510
`smooth487_eq_avg487` with the fine family `γ'`). -/
theorem coordKer_add_mem_iff495 {r r' : ℕ}
    {γ : Fin r → AddChar G ℂ} {γ' : Fin r' → AddChar G ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    {y h' : G} (hh' : h' ∈ coordKer γ') :
    y + h' ∈ coordKer γ ↔ y ∈ coordKer γ := by
  have hh'γ : h' ∈ coordKer γ := coordKer_subset_of_image_subset495 hsub hh'
  constructor
  · intro hmem
    have h := Sub510Fibre.mem_coordKer_sub487 hmem hh'γ
    simpa using h
  · intro hmem
    exact Sub510Fibre.mem_coordKer_add487 hmem hh'γ

/-! ## §2. Fibre-union transfer: fine fibres ⇒ coarse fibres (pointwise) -/

/-- **Coarse fibre density is an average of fine fibre densities:**
`fiberDens_γ A t = 𝔼_{y∈kerΦ_γ} fiberDens_γ' A (t+y)` when
`γ`-frequencies ⊆ `γ'`-frequencies.  This is Sub510
`smooth487_eq_avg487` at `B' = coordKer γ` (fine family `γ'`), plus
`smooth487_coordKer487`. -/
theorem fiberDens_eq_avg_fine495 {r r' : ℕ}
    {γ : Fin r → AddChar G ℂ} {γ' : Fin r' → AddChar G ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    (A : Finset G) (t : G) :
    Sub510Fibre.fiberDens487Gen γ A t =
      ((coordKer γ).card : ℝ)⁻¹ *
        ∑ y ∈ coordKer γ, Sub510Fibre.fiberDens487Gen γ' A (t + y) := by
  classical
  have hBne : (coordKer γ).Nonempty :=
    ⟨0, mem_coordKer.mpr (fun i => (γ i).map_zero_eq_one)⟩
  have hper : ∀ (y h' : G), h' ∈ coordKer γ' →
      (y + h' ∈ coordKer γ ↔ y ∈ coordKer γ) :=
    fun y h' hh' => coordKer_add_mem_iff495 hsub hh'
  have h1 := Sub510Fibre.smooth487_eq_avg487 (γ := γ') (B' := coordKer γ)
    hper hBne A t
  have h2 := Sub510Fibre.smooth487_coordKer487 (γ := γ) A t
  rw [h2] at h1
  exact h1

theorem fiberDens_ge_of_fine495 {r r' : ℕ}
    {γ : Fin r → AddChar G ℂ} {γ' : Fin r' → AddChar G ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    {A : Finset G} {β : ℝ}
    (hβ : ∀ t : G, β ≤ Sub510Fibre.fiberDens487Gen γ' A t) (t : G) :
    β ≤ Sub510Fibre.fiberDens487Gen γ A t := by
  classical
  have hBne : (coordKer γ).Nonempty :=
    ⟨0, mem_coordKer.mpr (fun i => (γ i).map_zero_eq_one)⟩
  have hcard : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  rw [fiberDens_eq_avg_fine495 hsub A t]
  calc β = ((coordKer γ).card : ℝ)⁻¹ *
          ∑ _y ∈ coordKer γ, β := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard.ne', one_mul]
    _ ≤ ((coordKer γ).card : ℝ)⁻¹ *
          ∑ y ∈ coordKer γ, Sub510Fibre.fiberDens487Gen γ' A (t + y) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => hβ (t + y)) (inv_nonneg.mpr hcard.le)

theorem fiberDens_le_of_fine495 {r r' : ℕ}
    {γ : Fin r → AddChar G ℂ} {γ' : Fin r' → AddChar G ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    {A : Finset G} {β : ℝ}
    (hβ : ∀ t : G, Sub510Fibre.fiberDens487Gen γ' A t ≤ β) (t : G) :
    Sub510Fibre.fiberDens487Gen γ A t ≤ β := by
  classical
  have hBne : (coordKer γ).Nonempty :=
    ⟨0, mem_coordKer.mpr (fun i => (γ i).map_zero_eq_one)⟩
  have hcard : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  rw [fiberDens_eq_avg_fine495 hsub A t]
  calc ((coordKer γ).card : ℝ)⁻¹ *
          ∑ y ∈ coordKer γ, Sub510Fibre.fiberDens487Gen γ' A (t + y)
      ≤ ((coordKer γ).card : ℝ)⁻¹ * ∑ _y ∈ coordKer γ, β :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => hβ (t + y)) (inv_nonneg.mpr hcard.le)
    _ = β := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard.ne', one_mul]

/-- **Two-sided transfer:** `|fiberDens_γ' - α| ≤ δ` everywhere implies
`|fiberDens_γ - α| ≤ δ` everywhere — the union-of-fibres implication in
the form `dens_S(F) ≈ α ∀F` with error `δ`. -/
theorem fiberDens_abs_le_of_fine495 {r r' : ℕ}
    {γ : Fin r → AddChar G ℂ} {γ' : Fin r' → AddChar G ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    {A : Finset G} {α δ : ℝ}
    (hδ : ∀ t : G, |Sub510Fibre.fiberDens487Gen γ' A t - α| ≤ δ) (t : G) :
    |Sub510Fibre.fiberDens487Gen γ A t - α| ≤ δ := by
  have hge := fiberDens_ge_of_fine495 hsub
    (β := α - δ) (fun s => by
      have := (abs_le.mp (hδ s)).1
      linarith) t
  have hle := fiberDens_le_of_fine495 hsub
    (β := α + δ) (fun s => by
      have := (abs_le.mp (hδ s)).2
      linarith) t
  rw [abs_le]
  constructor <;> linarith

/-- **Pointwise fine ⇒ averaged `(i')_avg` coarse (ZMod form):** if every
`Γ'`-fibre density of `2S` is `≥ β`, then `∀ V ⊆ S,
β|V|² ≤ Σ_{a,b∈V} fiberDens_γ(2S)(a+b)` — the exact `(i')_avg` input
shape of Sub510 `EquipAvg487` (its `(ii)` component for `γ` is *not*
supplied by this; see `equipAvg_of_pointwise_fine495` in §6). -/
theorem fiberAvg_ge_of_pointwise_fine495 {N r r' : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {γ' : Fin r' → AddChar (ZMod N) ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    {S : Finset (ZMod N)} {β : ℝ}
    (hβ : ∀ t : ZMod N, β ≤
      Sub507Uniform.fiberDens486 γ' (Sub38ExtensionEnergy.twoS38 S) t)
    {V : Finset (ZMod N)} (_hVS : V ⊆ S) :
    β * (V.card : ℝ) ^ 2 ≤
      ∑ a ∈ V, ∑ b ∈ V,
        Sub507Uniform.fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b) := by
  classical
  have hpt : ∀ t : ZMod N, β ≤
      Sub510Fibre.fiberDens487Gen γ (Sub38ExtensionEnergy.twoS38 S) t := by
    intro t
    have h := fiberDens_ge_of_fine495 hsub (A := Sub38ExtensionEnergy.twoS38 S)
      (γ := γ) (γ' := γ') (by
        intro s
        rw [Sub510Fibre.fiberDens487Gen_eq_486]
        exact hβ s) t
    exact h
  have hconst : (∑ a ∈ V, ∑ b ∈ V, β) = β * (V.card : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, pow_two]
    ring
  rw [← hconst]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have h := hpt (a + b)
  rwa [Sub510Fibre.fiberDens487Gen_eq_486] at h

/-! ## §3. The two dimension prices, exact in-tree forms -/

/-- **Sub511 Parseval price (aliased verbatim):**
`|Γ₀ ∪ Spec_{epsp/4}(μ_A)| ≤ |Γ₀| + 16/(α_A·epsp²)`, from
`spec_card_mul_sq_le266` (`|Spec_δ|δ² ≤ 1/α_A` at `δ = epsp/4`). -/
theorem spectral_card_price495 {Γ₀ : Finset (AddChar G ℂ)} {A : Finset G}
    (hA : A.Nonempty) {epsp : ℝ} (he0 : 0 < epsp) :
    (((Γ₀ ∪ Sub287Km85.specOf262 (densityOfSubset A) (epsp / 4)).card : ℝ)) ≤
      (Γ₀.card : ℝ) + 16 / ((((A.card : ℝ) / (Fintype.card G : ℝ)) * epsp ^ 2)) :=
  Sub511Defect.card_union_spec_le487 hA he0

/-- **Chang dissociated-span price (exact in-tree form):** a dissociated
`σ ⊆ Spec_τ(A)` satisfies `|σ|·τ² ≤ 2·log(|G|/|A|) = 2·log(1/α_A)`
(`card_mul_sq_le_two_mul_log_of_dissociated`), hence
`|σ| ≤ 2·log(1/α_A)/τ²`.  At `τ = epsp/4` this is
`32·log(1/α_A)/epsp²` (next lemma).  This prices a dissociated *basis*
spanning `Spec_τ`, not the full spectrum (whose Parseval price is §3
first lemma); both are `≫` the budget in §4. -/
theorem chang_dim_le495 {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ)
    {τ : ℝ} (hτ : 0 < τ)
    (hspec : ∀ γ ∈ σ, τ ≤ ‖fourierCoeff (densityOfSubset A) γ‖) :
    (σ.card : ℝ) ≤
      2 * Real.log (1 / (((A.card : ℝ)) / (Fintype.card G : ℝ))) / τ ^ 2 := by
  have h := card_mul_sq_le_two_mul_log_of_dissociated hA hdis hτ.le hspec
  have hlog : Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) =
      Real.log (1 / (((A.card : ℝ)) / (Fintype.card G : ℝ))) := by
    rw [one_div_div]
  rw [le_div_iff₀ (pow_pos hτ 2)]
  rw [hlog] at h
  calc (σ.card : ℝ) * τ ^ 2
      ≤ 2 * Real.log (1 / (((A.card : ℝ)) / (Fintype.card G : ℝ))) := h
    _ = 2 * Real.log (1 / (((A.card : ℝ)) / (Fintype.card G : ℝ))) := rfl

/-- Chang price at the Sub511 threshold `τ = epsp/4`:
`|σ| ≤ 32·log(1/α_A)/epsp²`. -/
theorem chang_dim_le_epsp495 {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ)
    {epsp : ℝ} (he0 : 0 < epsp)
    (hspec : ∀ γ ∈ σ, epsp / 4 ≤ ‖fourierCoeff (densityOfSubset A) γ‖) :
    (σ.card : ℝ) ≤
      32 * Real.log (1 / (((A.card : ℝ)) / (Fintype.card G : ℝ))) / epsp ^ 2 := by
  have h := chang_dim_le495 hA hdis (show (0 : ℝ) < epsp / 4 by positivity) hspec
  refine le_trans h (le_of_eq ?_)
  have hpos : (0 : ℝ) < epsp ^ 2 := pow_pos he0 2
  field_simp
  ring

/-! ## §4. Required `epsp` (Sub520 `√N` extraction) vs the budget -/

/-- **Required accuracy (Sub520, aliased verbatim):** certifying
relative pointwise error `εeq` against reference `α·α_L` through the
Sub520 pointwise bound `‖τ_t f - f‖² ≤ N·epsp²·α²·α_L`
(`defect_pointwise_sq_le489`) requires
`N·epsp²·α²·α_L ≤ (εeq·α·α_L)²`, hence `epsp² ≤ εeq²α_L/N`. -/
theorem required_epsp_sq495 {N α αL εeq epsp : ℝ} (hN : 0 < N) (hα : 0 < α)
    (hαL : 0 < αL) (hepsp : 0 < epsp)
    (hrel : N * epsp ^ 2 * α ^ 2 * αL ≤ (εeq * (α * αL)) ^ 2) :
    epsp ^ 2 ≤ εeq ^ 2 * αL / N :=
  Sub520Equi2.epsp_sq_le489 hN hα hαL hepsp hrel

/-- Scalar consequence of the requirement: `epsp² ≤ 1/N` (using
`εeq²α_L ≤ 1`, Sub520 `epsq_mul_le_one489`). -/
theorem epsp_sq_le_inv495 {N αL εeq epsp : ℝ} (hN : 0 < N)
    (hα0 : 0 ≤ αL) (hα1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hreq : epsp ^ 2 ≤ εeq ^ 2 * αL / N) : epsp ^ 2 ≤ 1 / N := by
  refine le_trans hreq ?_
  have hαε : εeq ^ 2 * αL ≤ 1 := Sub520Equi2.epsq_mul_le_one489 hε0 hε1 hα0 hα1
  exact (div_le_div_iff_of_pos_right hN).mpr hαε

/-- **Parseval price lower bound under the requirement:** if
`epsp² ≤ εeq²α_L/N` (all of `α, α_L, εeq ∈ (0,1]`), then
`16N ≤ 16/(α·epsp²)` — Sub511's spectrum-size term alone exceeds `16N`.
(Strengthens Sub520 `spectral_price_ge489` by the factor `16`.) -/
theorem parseval_price_ge495 {N α αL εeq epsp : ℝ} (hN : 0 < N)
    (hα : 0 < α) (hα1 : α ≤ 1) (hepsp : 0 < epsp)
    (hα0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hreq : epsp ^ 2 ≤ εeq ^ 2 * αL / N) :
    16 * N ≤ 16 / (α * epsp ^ 2) := by
  have hle1 : epsp ^ 2 ≤ 1 / N := epsp_sq_le_inv495 hN hα0 hαL1 hε0 hε1 hreq
  have hαepsp : α * epsp ^ 2 ≤ 1 / N := by
    calc α * epsp ^ 2 ≤ 1 * epsp ^ 2 :=
          mul_le_mul_of_nonneg_right hα1 (sq_nonneg epsp)
      _ = epsp ^ 2 := one_mul _
      _ ≤ 1 / N := hle1
  have hpos : (0 : ℝ) < α * epsp ^ 2 := mul_pos hα (pow_pos hepsp 2)
  rw [le_div_iff₀ hpos]
  calc (16 * N) * (α * epsp ^ 2) ≤ (16 * N) * (1 / N) :=
        mul_le_mul_of_nonneg_left hαepsp (by positivity)
    _ = 16 := by field_simp

/-- **Chang price lower bound under the requirement:** if moreover
`log(1/α) ≥ 1/2` (e.g. `α ≤ 1/2`), then `16N ≤ 32·log(1/α)/epsp²`. -/
theorem chang_price_ge495 {N α αL εeq epsp : ℝ} (hN : 0 < N)
    (hepsp : 0 < epsp)
    (hα0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hreq : epsp ^ 2 ≤ εeq ^ 2 * αL / N)
    (hlogα : (1 : ℝ) / 2 ≤ Real.log (1 / α)) :
    16 * N ≤ 32 * Real.log (1 / α) / epsp ^ 2 := by
  have hle1 : epsp ^ 2 ≤ 1 / N := epsp_sq_le_inv495 hN hα0 hαL1 hε0 hε1 hreq
  have hprod : N * epsp ^ 2 ≤ 1 := by
    have h2 : N * epsp ^ 2 ≤ N * (1 / N) :=
      mul_le_mul_of_nonneg_left hle1 hN.le
    rwa [mul_one_div_cancel hN.ne'] at h2
  rw [le_div_iff₀ (pow_pos hepsp 2)]
  nlinarith [hprod, hlogα]

/-- **Main budget refutation (Parseval price):** no `epsp` satisfies both
the Sub520 requirement `epsp² ≤ εeq²α_L/N` for relative error `εeq` and
the necessary Sub523 budget consequence `16/(α·epsp²) ≤ 523kf`
(whenever `523kf < 16N`). -/
theorem no_spectral_budget495 {N α αL εeq epsp kf : ℝ} (hN : 0 < N)
    (hα : 0 < α) (hα1 : α ≤ 1) (hepsp : 0 < epsp)
    (hα0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hreq : epsp ^ 2 ≤ εeq ^ 2 * αL / N)
    (hbudget : 16 / (α * epsp ^ 2) ≤ 523 * kf)
    (hNlarge : 523 * kf < 16 * N) : False := by
  have hge := parseval_price_ge495 hN hα hα1 hepsp hα0 hαL1 hε0 hε1 hreq
  linarith [hge, hbudget, hNlarge]

/-- **Main budget refutation (Chang price):** same with the sharper
dissociated-span price `32·log(1/α)/epsp² ≤ 523kf`. -/
theorem no_spectral_budget_chang495 {N α αL εeq epsp kf : ℝ} (hN : 0 < N)
    (hepsp : 0 < epsp)
    (hα0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hε0 : 0 ≤ εeq) (hε1 : εeq ≤ 1)
    (hreq : epsp ^ 2 ≤ εeq ^ 2 * αL / N)
    (hlogα : (1 : ℝ) / 2 ≤ Real.log (1 / α))
    (hbudget : 32 * Real.log (1 / α) / epsp ^ 2 ≤ 523 * kf)
    (hNlarge : 523 * kf < 16 * N) : False := by
  have hge := chang_price_ge495 hN hepsp hα0 hαL1 hε0 hε1 hreq hlogα
  linarith [hge, hbudget, hNlarge]

/-- **Converse (minimal `epsp` fitting the Parseval budget):**
`16/(α·epsp²) ≤ 523kf` forces `epsp² ≥ 16/(α·523kf)`.  Via Sub520 the
certified relative error is then `√(N·epsp²/α_L) ≥ √(16N/(α·523kf·α_L))`,
vacuous at genuine scale — this is the `ε(τ)` side of the tradeoff. -/
theorem epsp_sq_ge_of_parseval_budget495 {α epsp kf : ℝ}
    (hα : 0 < α) (hkf : 0 < kf) (hepsp : 0 < epsp)
    (hbudget : 16 / (α * epsp ^ 2) ≤ 523 * kf) :
    16 / (α * (523 * kf)) ≤ epsp ^ 2 := by
  have hpos : (0 : ℝ) < α * epsp ^ 2 := mul_pos hα (pow_pos hepsp 2)
  have h16 : (16 : ℝ) ≤ (523 * kf) * (α * epsp ^ 2) :=
    (div_le_iff₀ hpos).mp hbudget
  rw [div_le_iff₀ (mul_pos hα (mul_pos (by norm_num) hkf))]
  calc (16 : ℝ) ≤ (523 * kf) * (α * epsp ^ 2) := h16
    _ = epsp ^ 2 * (α * (523 * kf)) := by ring

/-- **Converse (Chang):** `32·log(1/α)/epsp² ≤ 523kf` forces
`epsp² ≥ 32·log(1/α)/(523kf)`. -/
theorem epsp_sq_ge_of_chang_budget495 {α epsp kf : ℝ}
    (hkf : 0 < kf) (hepsp : 0 < epsp)
    (hbudget : 32 * Real.log (1 / α) / epsp ^ 2 ≤ 523 * kf) :
    32 * Real.log (1 / α) / (523 * kf) ≤ epsp ^ 2 := by
  have hpos : (0 : ℝ) < epsp ^ 2 := pow_pos hepsp 2
  have h16 : 32 * Real.log (1 / α) ≤ (523 * kf) * epsp ^ 2 :=
    (div_le_iff₀ hpos).mp hbudget
  rw [div_le_iff₀ (mul_pos (by norm_num) hkf)]
  calc 32 * Real.log (1 / α) ≤ (523 * kf) * epsp ^ 2 := h16
    _ = epsp ^ 2 * (523 * kf) := by ring

/-! ## §5. Exponent form: `τ ≤ εeq·α^c` extraction vs the Chang price -/

/-- `log(1/α) ≥ 0` for `0 < α ≤ 1`. -/
theorem log_one_div_nonneg495 {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ Real.log (1 / α) := by
  apply Real.log_nonneg
  rw [one_le_div hα]
  exact hα1

/-- Genuine-scale log: `60 ≤ log(2^88)` (hence `≤ log kf` whenever
`2^88 ≤ kf`, by monotonicity). -/
theorem sixty_le_log_two_pow88_495 :
    (60 : ℝ) ≤ Real.log ((2 : ℝ) ^ 88) := by
  rw [Real.log_pow]
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  push_cast
  nlinarith [h]

/-- **Exponent tradeoff (conditional on the extraction form):** suppose
an extraction argument required `τ ≤ εeq·exp(-c·log(1/α))`
(`= εeq·α^c` in rpow notation) for some `c ≥ 0`, with
`εeq ≤ 1/(10000·9216·kf²)` and `log(1/α) ≥ 724·log kf`, `kf ≥ 2`.
Then the Chang price `2·log(1/α)/τ²` exceeds `523kf` — already from
`εeq⁻² ≥ (10000·9216kf²)²` and `exp(-2c·log(1/α)) ≤ 1`; the discarded
factor `exp(2c·log(1/α)) ≥ kf^{1448c}` (worst-case pricing
`log(1/α) ≍ 724·log kf`) only enlarges the price.  In particular this
holds for every `c ≥ 0`, hence for every `c ≥ 1/724`. -/
theorem chang_price_gt_of_tau_le495 {kf α εeq τ c : ℝ}
    (hkf : 2 ≤ kf) (hα : 0 < α) (hα1 : α ≤ 1)
    (hLα : 724 * Real.log kf ≤ Real.log (1 / α))
    (hε : 0 < εeq) (hεle : εeq ≤ 1 / (10000 * 9216 * kf ^ 2))
    (hc : 0 ≤ c) (hτpos : 0 < τ)
    (hτ : τ ≤ εeq * Real.exp (-c * Real.log (1 / α))) :
    523 * kf < 2 * Real.log (1 / α) / τ ^ 2 := by
  have hkfpos : (0 : ℝ) < kf := by linarith
  have hLnn := log_one_div_nonneg495 hα hα1
  have hlogkf : (1 : ℝ) / 2 ≤ Real.log kf := by
    have h1 : Real.log 2 ≤ Real.log kf :=
      Real.log_le_log (by norm_num) hkf
    have h2 := Real.log_two_gt_d9
    norm_num at h2
    linarith
  have hLge : (362 : ℝ) ≤ Real.log (1 / α) := by linarith [hLα, hlogkf]
  -- τ² ≤ εeq² · exp(-2cL) ≤ εeq²
  have hexple : Real.exp (-c * Real.log (1 / α)) ≤ 1 := by
    calc Real.exp (-c * Real.log (1 / α))
        ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by
            have : (0 : ℝ) ≤ c * Real.log (1 / α) := mul_nonneg hc hLnn
            linarith)
      _ = 1 := Real.exp_zero
  have hτsq : τ ^ 2 ≤ εeq ^ 2 := by
    have h1 : τ ^ 2 ≤ (εeq * Real.exp (-c * Real.log (1 / α))) ^ 2 :=
      pow_le_pow_left₀ hτpos.le hτ 2
    refine le_trans h1 ?_
    rw [mul_pow]
    have hexp2 : (Real.exp (-c * Real.log (1 / α))) ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le hexple
    calc εeq ^ 2 * (Real.exp (-c * Real.log (1 / α))) ^ 2
        ≤ εeq ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp2 (sq_nonneg εeq)
      _ = εeq ^ 2 := mul_one _
  -- 523·kf·εeq² < 1 ≤ 2·log(1/α)
  have hεsq : εeq ^ 2 ≤ 1 / (10000 * 9216 * kf ^ 2) ^ 2 := by
    have h := pow_le_pow_left₀ hε.le hεle 2
    rwa [div_pow, one_pow] at h
  have hmain : 523 * kf * εeq ^ 2 < 2 * Real.log (1 / α) := by
    have hCpos : (0 : ℝ) < (10000 * 9216 * kf ^ 2) ^ 2 := by positivity
    have hεsq' : εeq ^ 2 ≤ ((10000 * 9216 * kf ^ 2) ^ 2)⁻¹ := by
      simpa [div_eq_mul_inv] using hεsq
    have hfrac : 523 * kf * εeq ^ 2 ≤
        523 * kf / (10000 * 9216 * kf ^ 2) ^ 2 := by
      calc 523 * kf * εeq ^ 2
          ≤ 523 * kf * ((10000 * 9216 * kf ^ 2) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hεsq' (by positivity)
        _ = 523 * kf / (10000 * 9216 * kf ^ 2) ^ 2 := by rw [div_eq_mul_inv]
    have hden : 523 * kf < (10000 * 9216 * kf ^ 2) ^ 2 := by
      have hkf3 : (8 : ℝ) ≤ kf ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ kf ^ 3 := pow_le_pow_left₀ (by norm_num) hkf 3
      have heq : (10000 * 9216 * kf ^ 2) ^ 2 =
          (10000 * 9216) ^ 2 * (kf ^ 3) * kf := by ring
      rw [heq]
      have hbig : (523 : ℝ) < (10000 * 9216) ^ 2 * kf ^ 3 := by
        nlinarith [hkf3, hkfpos]
      calc 523 * kf < ((10000 * 9216) ^ 2 * kf ^ 3) * kf :=
            mul_lt_mul_of_pos_right hbig hkfpos
        _ = (10000 * 9216) ^ 2 * (kf ^ 3) * kf := by ring
    have hfrac_lt : 523 * kf / (10000 * 9216 * kf ^ 2) ^ 2 < 1 :=
      (div_lt_one hCpos).mpr hden
    linarith [hfrac, hfrac_lt, hLge]
  rw [lt_div_iff₀ (pow_pos hτpos 2)]
  calc 523 * kf * τ ^ 2 ≤ 523 * kf * εeq ^ 2 :=
        mul_le_mul_of_nonneg_left hτsq (by positivity)
    _ < 2 * Real.log (1 / α) := hmain

/-! ## §6. Vacuity witness, `(ii)` recheck, and the two routes' needs -/

/-- **DefectAvg vacuity witness (`ZMod 8`):** simultaneously
`DefectAvg486 γ487 ρ S487 (Bohr ρ) 0` holds for some `ρ > 0`
(Sub510 `exists_defectAvg486_zero487`: at collapsed scale the average
is exactly `0` for every `A`) and the fibre density at `0` is
`1/4 < α/2 = 5/16` (Sub510 `fiberDens487_at_zero`).  Hence
`DefectAvg486` with Bohr `L` alone implies no fibre lower bound —
the spectral route must be priced through §§3–4, where it fails. -/
theorem defectAvg_zero_and_fibre_small495 :
    ∃ ρ : ℝ, 0 < ρ ∧
      Sub504Equi.DefectAvg486 Sub510Fibre.gamma487 ρ Sub510Fibre.S487
        (bohrSet (Finset.univ.image Sub510Fibre.gamma487) ρ) 0 ∧
      Sub507Uniform.fiberDens486 Sub510Fibre.gamma487 Sub510Fibre.S487 0 <
        (5 / 8 : ℝ) / 2 := by
  obtain ⟨ρ, hρpos, hdef⟩ :=
    Sub510Fibre.exists_defectAvg486_zero487 Sub510Fibre.gamma487
      Sub510Fibre.S487
  refine ⟨ρ, hρpos, hdef, ?_⟩
  rw [Sub510Fibre.fiberDens487_at_zero]
  norm_num

/-- `LamAvg487` at `β = α/2` is Sub507's `Lam486`: `4/α + 16θN`. -/
theorem lamAvg487_half495 {α θ : ℝ} (hα : α ≠ 0) (N : ℕ) :
    Sub510Fibre.LamAvg487 α θ (α / 2) N = 4 / α + 16 * θ * (N : ℝ) := by
  unfold Sub510Fibre.LamAvg487
  have he : α / 2 - α / 4 = α / 4 := by ring
  rw [he, inv_div]

/-- Parseval total for `2S` on `ZMod N` (Sub446
`sum_relCoeff_sq442`): `Σ_ψ ‖rel_{2S}ψ‖² = N/|2S| = 1/α_{2S}`. -/
theorem parseval_total495 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : A.Nonempty) :
    (∑ ψ : AddChar (ZMod N) ℂ, ‖Sub296SandersRel.relCoeff264 A ψ‖ ^ 2) =
      (N : ℝ) / (A.card : ℝ) := by
  have h := Sub446Cor.sum_relCoeff_sq442 hA
  rwa [ZMod.card N] at h

/-- `relCoeff264 A 0 = 1` for nonempty `A`. -/
theorem relCoeff264_zero495 {A : Finset G} (hA : A.Nonempty) :
    Sub296SandersRel.relCoeff264 A 0 = 1 := by
  classical
  have hc : ((A.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  rw [Sub446Cor.relCoeff264_apply442 hA]
  simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hc]

/-- The `γ0 ≈ α/2` choice (Sub545 good shift: `γ0 ≥ α/2`) gives only
the kernel bound `γ0⁻¹ ≤ 2/α` — it does not improve the out-of-span
`L²` parameter `θ` of §6 below. -/
theorem gamma0_inv_le495 {α γ0 : ℝ} (hα : 0 < α) (hγ : α / 2 ≤ γ0) :
    γ0⁻¹ ≤ 2 / α := by
  have h := inv_anti₀ (half_pos hα) hγ
  rwa [inv_div] at h

/-- **`γ = ∅` out-of-span mass is exactly `1/α_A - 1`:** for the empty
family, `spanChars268 γ = {0}`, so by Sub504's Parseval split the
out-of-span sum is the total `N/|A|` minus `‖rel_A 0‖² = 1`.  In the
Sub512 family this is a fixed positive constant (`≥ 1/65`, `.md` §6)
while Sub507's loss condition needs `θ ≤ (Dd kf)^198/(16N) → 0`. -/
theorem outsum_gammaEmpty495 {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hA : A.Nonempty) :
    (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ =>
          ψ ∉ Sub314Iiiv.spanChars268
            (Sub512Uniform2.gammaEmpty487 (N := N))),
      ‖Sub296SandersRel.relCoeff264 A ψ‖ ^ 2) =
      (N : ℝ) / (A.card : ℝ) - 1 := by
  classical
  have hspan : Sub314Iiiv.spanChars268
      (Sub512Uniform2.gammaEmpty487 (N := N)) = {0} := by
    ext ψ
    rw [Sub314Iiiv.mem_spanChars268]
    simp only [Finset.mem_singleton]
    constructor
    · intro h
      ext y
      have hy : y ∈ coordKer (Sub512Uniform2.gammaEmpty487 (N := N)) := by
        rw [Sub512Uniform2.coordKer_gammaEmpty487]
        exact Finset.mem_univ y
      rw [h y hy]
      simp
    · intro h y _
      rw [h]
      simp
  have hsplit := Sub504Equi.sum_out_rel_sq_eq_total_sub_span486
    (γ := Sub512Uniform2.gammaEmpty487 (N := N)) hA
  rw [hspan] at hsplit
  rw [Finset.sum_singleton, relCoeff264_zero495 hA] at hsplit
  rw [ZMod.card N] at hsplit
  rw [hspan]
  simpa using hsplit

/-- **Uniform from `(i')_avg` + `(ii)` (Sub510 `uniformZModAvg487`
aliased):** `|V|² ≤ LamAvg487 α θ β N · pairSet241c S V`.  Fibre
equidistribution supplies only the `(i')_avg` half; the `16θN` term
of `lamAvg487_half495` is controlled by `(ii)`, not by fibres. -/
theorem uniform_of_equipAvg495 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ β : ℝ}
    (hE : Sub510Fibre.EquipAvg487 γ S α θ β) :
    ∀ V ⊆ S, (V.card : ℝ) ^ 2
      ≤ Sub510Fibre.LamAvg487 α θ β N * Sub241cPairstep.pairSet241c S V :=
  Sub510Fibre.uniformZModAvg487 hE

/-- **Pointwise fine fibres + coarse `(ii)` ⇒ `EquipAvg487` for `γ`:**
the exact decomposition of what fibre equidistribution does and does
not supply on the Sub510 route. -/
theorem equipAvg_of_pointwise_fine495 {N r r' : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {γ' : Fin r' → AddChar (ZMod N) ℂ}
    (hsub : Finset.univ.image γ ⊆ Finset.univ.image γ')
    {S : Finset (ZMod N)} {α θ β : ℝ} (hSne : S.Nonempty)
    (hαeq : ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α)
    (hαpos : 0 < α) (hθnn : 0 ≤ θ) (hβ : α / 4 < β)
    (hfine : ∀ t : ZMod N, β ≤
      Sub507Uniform.fiberDens486 γ' (Sub38ExtensionEnergy.twoS38 S) t)
    (houtL2 : (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ Sub314Iiiv.spanChars268 γ),
      ‖Sub296SandersRel.relCoeff264
        (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2) ≤ θ) :
    Sub510Fibre.EquipAvg487 γ S α θ β :=
  ⟨hSne, hαeq, hαpos, hθnn, hβ,
    fun V hVS => fiberAvg_ge_of_pointwise_fine495 hsub hfine hVS, houtL2⟩

/-- **`(i')`+(ii')max ⇏ Uniform at `(Dd kf)^198` (Sub512 aliased):**
exact fibre equidistribution (`γ = ∅`) plus `max_out ≤ 1/2` holds
above the produced density floor, yet `|V|² ≤ (Dd kf)^198·pairSet`
fails.  Hence the Sub507/WeightedAt route cannot be closed by fibre
equidistribution alone; `(ii)` at `N⁻¹` strength is load-bearing and
false-strength (`outsum_gammaEmpty495`). -/
theorem uniform_not_of_fibre_max495 {kf : ℕ} (hkf : 1 ≤ kf) :
    ∃ k : ℕ,
      Sub512Uniform2.Equip487 Sub512Uniform2.gammaEmpty487
          (Sub512Uniform2.S487 (N := 64 * 3 ^ k + 1) k)
          (Sub512Uniform2.alpha487 (N := 64 * 3 ^ k + 1) k) ∧
        1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
          ≤ Sub512Uniform2.alpha487 (N := 64 * 3 ^ k + 1) k ∧
        ¬ (∀ V ⊆ Sub512Uniform2.S487 (N := 64 * 3 ^ k + 1) k,
            ((V.card : ℝ)) ^ 2
              ≤ (Sub69MdblBound.Dd kf) ^ 198
                * Sub241cPairstep.pairSet241c
                  (Sub512Uniform2.S487 (N := 64 * 3 ^ k + 1) k) V) :=
  Sub512Uniform2.exists_equip487_not_uniform487_dd198 hkf

/-- **Dom route bypasses fibre equidistribution entirely (Sub545
`config494_of_sameCentre` aliased):** the configuration follows from
`RowKept494 + MomentKM492avg` at a good shift — no `Equip486/487`,
no `(i')_avg`, no `DefectAvg486`, no `EquidZMod490`.  Its `εeq` is
the moment parameter `εeq ≤ 1/(10000·9216k²)`.  Hence the §4–§5
budget refutation does not touch this route; its remaining inputs
are `RowKept494`/`MomentKM492avg` (cf. Sub546 on the variance route
to the former). -/
theorem config_of_dom_interfaces495 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ Sub515Dom.alpha488 S)
    (hthr : oneThirteenthThreshold (Sub440Config.C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : Sub515Dom.alpha488 S / 2 ≤
      Sub515Dom.dens488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0)
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hRowKept : Sub545Dom.RowKept494 k
      (Sub515Dom.piece488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0)
      (Sub519Dom2.W0of (Sub515Dom.piece488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0))
      (Sub519Dom2.gamma0of (bohrSet Γ (Sub515Dom.rho488 k))
        (Sub515Dom.piece488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0)))
    (hAvg : Sub536Moment.MomentKM492avg (k := k)
      (Sub515Dom.piece488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0)
      (Sub519Dom2.W0of (Sub515Dom.piece488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0))
      (Sub519Dom2.gamma0of (bohrSet Γ (Sub515Dom.rho488 k))
        (Sub515Dom.piece488 S (bohrSet Γ (Sub515Dom.rho488 k)) x0))
      εeq) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j : Fin k, i < j → ∃ z ∈ S, a i + a j = z + z :=
  Sub545Dom.config494_of_sameCentre hk2 hNodd hSne hαlow hthr hΓcard
    hdens0 hε0 hεbudget hRowKept hAvg

#print axioms spanChars486_mono495
#print axioms spec486_subset_specOf495
#print axioms basis_subset_spectral495
#print axioms span_basis_le_spectral495
#print axioms fiberDens_eq_avg_fine495
#print axioms fiberDens_abs_le_of_fine495
#print axioms fiberAvg_ge_of_pointwise_fine495
#print axioms spectral_card_price495
#print axioms chang_dim_le495
#print axioms chang_dim_le_epsp495
#print axioms required_epsp_sq495
#print axioms parseval_price_ge495
#print axioms chang_price_ge495
#print axioms no_spectral_budget495
#print axioms no_spectral_budget_chang495
#print axioms epsp_sq_ge_of_parseval_budget495
#print axioms epsp_sq_ge_of_chang_budget495
#print axioms chang_price_gt_of_tau_le495
#print axioms defectAvg_zero_and_fibre_small495
#print axioms lamAvg487_half495
#print axioms parseval_total495
#print axioms relCoeff264_zero495
#print axioms gamma0_inv_le495
#print axioms outsum_gammaEmpty495
#print axioms uniform_of_equipAvg495
#print axioms equipAvg_of_pointwise_fine495
#print axioms uniform_not_of_fibre_max495
#print axioms config_of_dom_interfaces495

end Erdos787Analytic.Sub549Spectral
