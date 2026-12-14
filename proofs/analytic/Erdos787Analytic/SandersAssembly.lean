import Erdos787Analytic.BohrWeight
import Erdos787Analytic.RelativeMeasure
import Erdos787Analytic.RelativeCloseness
import Erdos787Analytic.BohrRegular

/-!
# Sanders parameter assembly: clean relative cardinality bound

Given a Bohr set `B = Bohr(Γ, ρ)`, a smaller Bohr width `ρ'`, an
enlarged width `ρ⁺ ≥ ρ + 2kρ'`, and `X ⊆ B` nonempty, this module
bounds a maximal dissociated-modulo-`S` subset `Δ` of the
`δ`-large spectrum of `X` (where `S = bohrLargeSpec Γ ρ'`) by
`|Δ| δ² ≤ 2 log (|Bohr(Γ,ρ⁺)| / |X|) + 2 log 2`, provided the
truncation level `k` exceeds that right-hand side divided by `δ²`.
The proof: any `Λ ⊆ Δ` with `|Λ| ≤ k` is `(log 2)`-dissociated
with respect to the Bohr weight `w = μ_{B⁺} * (μ_{B'})^{*2k}`
(weighted randomisation with `θ = (1/2)^{2k}`), `w` is constant
`1/|B⁺|` on `B ⊇ X`, so the weighted relative bound applies; if
`|Δ| > k` a `k`-subset already contradicts the choice of `k`.
No `d log (1/ρ)` error term appears.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A subset of a dissociated-modulo-`S` set is dissociated
modulo `S`. -/
theorem isDissociatedModulo_of_subset {S Δ Λ : Finset (AddChar G ℂ)}
    (hΔ : IsDissociatedModulo S Δ) (hΛΔ : Λ ⊆ Δ) :
    IsDissociatedModulo S Λ := by
  intro ε hsupp hvals hmem
  have hsuppΔ : ∀ γ ∉ Δ, ε γ = 0 :=
    fun γ hγ => hsupp γ (fun h => hγ (hΛΔ h))
  have hmemΔ : (∑ γ ∈ Δ, ε γ • γ) ∈ S := by
    have heq : (∑ γ ∈ Δ, ε γ • γ) = ∑ γ ∈ Λ, ε γ • γ := by
      rw [← Finset.sum_subset hΛΔ]
      intro γ _ hγΛ
      rw [hsupp γ hγΛ]
      simp
    rw [heq]
    exact hmem
  exact hΔ ε hsuppΔ hvals hmemΔ

/-- Clean relative cardinality bound for a maximal
dissociated-modulo-`S` subset of the large spectrum, in terms of
the enlarged Bohr set `Bohr(Γ, ρ⁺)`. -/
theorem exists_dissociatedModulo_card_bound {Γ : Finset (AddChar G ℂ)}
    {ρ ρ' ρplus : ℝ} (hρ'0 : 0 ≤ ρ') (hρplus0 : 0 ≤ ρplus)
    {k0 : ℕ} (hmρ : ρ + ((2 * k0 : ℕ) : ℝ) * ρ' ≤ ρplus)
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hk : (k0 : ℝ) * δ ^ 2 >
      2 * Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) +
        2 * Real.log 2) :
    ∃ Δ : Finset (AddChar G ℂ),
      Δ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      IsDissociatedModulo (bohrLargeSpec Γ ρ') Δ ∧
      (∀ Δ' : Finset (AddChar G ℂ),
        Δ' ⊆ Finset.univ.filter
            (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) →
        IsDissociatedModulo (bohrLargeSpec Γ ρ') Δ' → Δ ⊆ Δ' → Δ' = Δ) ∧
      (Δ.card : ℝ) * δ ^ 2 ≤
        2 * Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      (∀ χ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
        ∃ ε : AddChar G ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) ∧
          (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
          ∃ φ ∈ bohrLargeSpec Γ ρ', χ = (∑ γ ∈ Δ, ε γ • γ) + φ) := by
  classical
  set S := bohrLargeSpec Γ ρ' with hSdef
  set Spec : Finset (AddChar G ℂ) := Finset.univ.filter
    (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) with hSpecdef
  obtain ⟨Δ, hΔsub, hΔdis, hΔmax⟩ := exists_maximal_isDissociatedModulo S Spec
  set w := bohrWeight Γ ρplus ρ' (2 * k0) with hwdef
  have h'ne : (bohrSet Γ ρ').Nonempty := ⟨0, zero_mem_bohrSet hρ'0⟩
  have hplusne : (bohrSet Γ ρplus).Nonempty := ⟨0, zero_mem_bohrSet hρplus0⟩
  have hw : ∀ x, 0 ≤ w x := bohrWeight_nonneg Γ ρplus ρ' (2 * k0)
  have hw1 : (∑ x, w x) = 1 := sum_bohrWeight hplusne h'ne (2 * k0)
  have hBpluscardpos : (0 : ℝ) < ((bohrSet Γ ρplus).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hplusne
  have hXcardpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXne
  have hc0pos : (0 : ℝ) < ((bohrSet Γ ρplus).card : ℝ)⁻¹ :=
    inv_pos.mpr hBpluscardpos
  have hwX : ∀ x ∈ X, ((bohrSet Γ ρplus).card : ℝ)⁻¹ ≤ w x := by
    intro x hx
    exact le_of_eq (bohrWeight_eq_inv_card (2 * k0) hmρ h'ne (hX hx)).symm
  have hθ : ∀ ξ ∉ S, ‖∑ x, (w x : ℂ) * ξ x‖ ≤ (1 / 2 : ℝ) ^ (2 * k0) :=
    fun ξ hξ => norm_weightFourier_bohrWeight_le_of_notMem hplusne h'ne
      (2 * k0) hξ
  have hbound_of_le : ∀ Λ₀ : Finset (AddChar G ℂ), Λ₀ ⊆ Δ → Λ₀.card ≤ k0 →
      (Λ₀.card : ℝ) * δ ^ 2 ≤
        2 * Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) +
          2 * Real.log 2 := by
    intro Λ₀ hΛ₀Δ hΛ₀card
    have hdisΛ₀ : IsDissociatedModulo S Λ₀ :=
      isDissociatedModulo_of_subset hΔdis hΛ₀Δ
    have hθbound : (1 / 2 : ℝ) ^ (2 * k0) * (2 : ℝ) ^ Λ₀.card ≤ 1 := by
      calc (1 / 2 : ℝ) ^ (2 * k0) * (2 : ℝ) ^ Λ₀.card
          ≤ (1 / 2 : ℝ) ^ (2 * k0) * (2 : ℝ) ^ k0 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hΛ₀card)
              (by positivity)
        _ = (1 / 2 : ℝ) ^ k0 := by
            rw [pow_mul, ← mul_pow]
            norm_num
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hΛlog2 : IsDissociatedWrtMeasure w (Real.log 2) Λ₀ :=
      isDissociatedMeasure_log_two_of_dissociatedModulo hw hw1 hdisΛ₀
        (by positivity) hθ hθbound
    have hspecΛ₀ : ∀ γ ∈ Λ₀,
        δ ≤ ‖fourierCoeff (densityOfSubset X) γ‖ :=
      fun γ hγ => (Finset.mem_filter.mp (hΔsub (hΛ₀Δ hγ))).2
    have hmain := card_mul_sq_le_of_isDissociatedMeasure hw hXne hc0pos hwX
      hΛlog2 hδ.le hspecΛ₀
    have heq : (((bohrSet Γ ρplus).card : ℝ)⁻¹ * (X.card : ℝ))⁻¹ =
        ((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ) := by
      rw [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm]
    rwa [heq] at hmain
  have hrep : ∀ χ ∈ Spec,
      ∃ ε : AddChar G ℂ → ℤ, (∀ γ ∉ Δ, ε γ = 0) ∧
        (∀ γ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) ∧
        ∃ φ ∈ bohrLargeSpec Γ ρ', χ = (∑ γ ∈ Δ, ε γ • γ) + φ :=
    fun χ hχ => exists_rep_modulo_of_maximal hΔdis hΔmax hΔsub
      (zero_mem_bohrLargeSpec h'ne) (fun φ hφ => neg_mem_bohrLargeSpec hφ) hχ
  by_cases hΔk : Δ.card ≤ k0
  · exact ⟨Δ, hΔsub, hΔdis, hΔmax, hbound_of_le Δ (Finset.Subset.refl Δ) hΔk,
      hrep⟩
  · exfalso
    have hk0le : k0 ≤ Δ.card := Nat.le_of_not_le hΔk
    obtain ⟨Λ₀, hΛ₀Δ, hΛ₀card⟩ := Finset.exists_subset_card_eq hk0le
    have hle := hbound_of_le Λ₀ hΛ₀Δ (le_of_eq hΛ₀card)
    rw [hΛ₀card] at hle
    linarith [hle, hk]

/-- Clean relative Chang--Sanders closeness: under the same
parameter hypotheses as `exists_dissociatedModulo_card_bound`, plus
regularity of `B' = Bohr(Γ, ρ')` and `0 < |Γ|`, the spectrum
characters are `ν`-close to `1` on `Bohr(Γ ∪ Δ, ρ'')` for an explicit
`ρ'' > 0` with `ρ'' ≤ ρ`, `(2|Δ| + 2)ρ'' ≤ ν`, and
`ρ'' ≤ (ν / (800|Γ|)) ρ'`.  The cardinality bound has no
`d log (1/ρ)` error term. -/
theorem exists_clean_bohr_closeness {Γ : Finset (AddChar G ℂ)}
    {ρ ρ' ρplus : ℝ} (hρ0 : 0 < ρ) (hρ'0 : 0 < ρ') (hρplus0 : 0 ≤ ρplus)
    (hreg' : IsRegularBohr Γ ρ') (hdpos : 0 < (Γ.card : ℝ))
    {k0 : ℕ} (hmρ : ρ + ((2 * k0 : ℕ) : ℝ) * ρ' ≤ ρplus)
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hk : (k0 : ℝ) * δ ^ 2 >
      2 * Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) +
        2 * Real.log 2)
    {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ Δ : Finset (AddChar G ℂ),
      Δ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      IsDissociatedModulo (bohrLargeSpec Γ ρ') Δ ∧
      (Δ.card : ℝ) * δ ^ 2 ≤
        2 * Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
        ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
        ρ'' ≤ (ν / (800 * (Γ.card : ℝ))) * ρ' ∧
        ρ'' = min ρ (min (ν / ((2 * Δ.card + 2 : ℕ) : ℝ))
          ((ν / (800 * (Γ.card : ℝ))) * ρ')) ∧
        ∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν := by
  classical
  obtain ⟨Δ, hΔsub, hΔdis, _hΔmax, hcard, hrep⟩ :=
    exists_dissociatedModulo_card_bound hρ'0.le hρplus0 hmρ hX hXne hδ hk
  set η : ℝ := ν / (800 * (Γ.card : ℝ)) with hηdef
  have hη0 : 0 < η := div_pos hν (by positivity)
  have hηle : η ≤ 1 / (100 * (Γ.card : ℝ)) := by
    rw [hηdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ν * (100 * (Γ.card : ℝ)) ≤ 1 * (800 * (Γ.card : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hν1
        (show (0 : ℝ) ≤ 100 * (Γ.card : ℝ) by positivity)
      linarith [h2]
    linarith [h1]
  have h400 : 400 * (Γ.card : ℝ) * η = ν / 2 := by
    rw [hηdef]
    field_simp [hdpos.ne']
    ring
  set Dd : ℝ := ((2 * Δ.card + 2 : ℕ) : ℝ) with hDddef
  have hDdpos : (0 : ℝ) < Dd := by
    rw [hDddef]
    exact_mod_cast Nat.succ_pos _
  set ρ'' : ℝ := min ρ (min (ν / Dd) (η * ρ')) with hρ''def
  have hρ''pos : 0 < ρ'' :=
    lt_min hρ0 (lt_min (div_pos hν hDdpos) (mul_pos hη0 hρ'0))
  have hρ''leρ : ρ'' ≤ ρ := min_le_left _ _
  have hρ''le1 : ρ'' ≤ ν / Dd := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ''le2 : ρ'' ≤ η * ρ' := le_trans (min_le_right _ _) (min_le_right _ _)
  have hDρ'' : Dd * ρ'' ≤ ν := by
    calc Dd * ρ'' ≤ Dd * (ν / Dd) :=
          mul_le_mul_of_nonneg_left hρ''le1 hDdpos.le
      _ = ν := mul_div_cancel₀ ν hDdpos.ne'
  refine ⟨Δ, hΔsub, hΔdis, hcard, ρ'', hρ''pos, hρ''leρ, hDρ'', hρ''le2, rfl, ?_⟩
  intro γ hγ t ht
  obtain ⟨ε, _hεsupp, hεvals, φ, hφS, hγeq⟩ := hrep γ hγ
  have htΓ : ∀ ψ ∈ Γ, ‖ψ t - 1‖ ≤ ρ'' :=
    fun ψ hψ => (mem_bohrSet.mp ht) ψ (Finset.mem_union_left Δ hψ)
  have htΔ : ∀ ψ ∈ Δ, ‖ψ t - 1‖ ≤ ρ'' :=
    fun ψ hψ => (mem_bohrSet.mp ht) ψ (Finset.mem_union_right Γ hψ)
  have htΓmem : t ∈ bohrSet Γ ρ'' := mem_bohrSet.mpr htΓ
  have htη : t ∈ bohrSet Γ (η * ρ') := bohrSet_mono hρ''le2 htΓmem
  have hGK : ‖φ t - 1‖ ≤ ν / 2 := by
    have h1 := norm_sub_one_le_of_mem_bohrLargeSpec hρ'0.le hreg' hη0 hηle
      hφS htη
    rwa [h400] at h1
  have hconjγ : ∀ ψ : AddChar G ℂ, (starRingEnd ℂ) (ψ t) = (ψ t)⁻¹ := by
    intro ψ
    have h1 : (ψ t) * (starRingEnd ℂ) (ψ t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
      simp
    rw [mul_comm] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hterm : ∀ ψ ∈ Δ, ‖((ε ψ) • ψ) t - 1‖ ≤ ρ'' := by
    intro ψ hψ
    rcases hεvals ψ with h | h | h
    · have e1 : ((ε ψ) • ψ) t = (ψ t)⁻¹ := by
        rw [h]
        simp only [neg_one_smul]
        exact AddChar.neg_apply' ψ t
      rw [e1]
      have heq : ‖(ψ t)⁻¹ - 1‖ = ‖ψ t - 1‖ := by
        have h2 : (ψ t)⁻¹ - 1 = (starRingEnd ℂ) (ψ t - 1) := by
          rw [map_sub, hconjγ ψ]
          simp
        rw [h2, Complex.norm_conj]
      rw [heq]
      exact htΔ ψ hψ
    · rw [h]
      simp [hρ''pos.le]
    · rw [h]
      simp only [one_smul]
      exact htΔ ψ hψ
  have hP : ‖(∑ ψ ∈ Δ, (ε ψ) • ψ) t - 1‖ ≤ (Δ.card : ℝ) * ρ'' := by
    rw [AddChar.sum_apply]
    refine le_trans (norm_prod_sub_one_le
      (fun ψ _ => AddChar.norm_apply ((ε ψ) • ψ) t)) ?_
    calc (∑ ψ ∈ Δ, ‖((ε ψ) • ψ) t - 1‖)
        ≤ ∑ _ψ ∈ Δ, ρ'' := Finset.sum_le_sum hterm
      _ = (Δ.card : ℝ) * ρ'' := by rw [Finset.sum_const, nsmul_eq_mul]
  have hγt : γ t = ((∑ ψ ∈ Δ, (ε ψ) • ψ) t) * (φ t) := by
    rw [hγeq, AddChar.add_apply]
  have hΔρ'' : (Δ.card : ℝ) * ρ'' ≤ ν / 2 := by
    have h1 : Dd * ρ'' ≤ ν := hDρ''
    rw [hDddef] at h1
    push_cast at h1
    linarith [h1]
  calc ‖γ t - 1‖
      = ‖((∑ ψ ∈ Δ, (ε ψ) • ψ) t - 1) * (φ t) + (φ t - 1)‖ := by
        congr 1
        rw [hγt]
        ring
    _ ≤ ‖((∑ ψ ∈ Δ, (ε ψ) • ψ) t - 1) * (φ t)‖ + ‖φ t - 1‖ :=
        norm_add_le _ _
    _ = ‖(∑ ψ ∈ Δ, (ε ψ) • ψ) t - 1‖ + ‖φ t - 1‖ := by
        rw [norm_mul, AddChar.norm_apply, mul_one]
    _ ≤ (Δ.card : ℝ) * ρ'' + ν / 2 := add_le_add hP hGK
    _ ≤ ν := by linarith [hΔρ'']

/-- Clean relative Chang--Sanders theorem with explicit parameters:
for a regular Bohr set `B = Bohr(Γ, ρ)` (`0 < ρ ≤ 2`, `ρ` arbitrary,
`Γ` nonempty), `X ⊆ B` nonempty, `0 < δ`, and `0 < ν ≤ 1`, there is
a dissociated-modulo-`S` set `Δ` in the `δ`-large spectrum of `X`
with `|Δ| δ² ≤ 2 log (2|B| / |X|) + 2 log 2` (no
`d log (1/ρ)` error term) and a radius `ρ'' ∈ (0, ρ]` with
`(2|Δ| + 2)ρ'' ≤ ν` such that `‖γ t - 1‖ ≤ ν` for all
`γ ∈ Spec_δ(μ_X)` and `t ∈ Bohr(Γ ∪ Δ, ρ'')`. -/
theorem exists_dissociated_bohr_closeness_clean {Γ : Finset (AddChar G ℂ)}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hregB : IsRegularBohr Γ ρ)
    (hdpos : 0 < (Γ.card : ℝ))
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ Δ : Finset (AddChar G ℂ),
      Δ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      (Δ.card : ℝ) * δ ^ 2 ≤
        2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ∃ ρ'' : ℝ, 0 < ρ'' ∧ ρ'' ≤ ρ ∧
        ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
        ((ρ * ν * δ ^ 2) /
          (1000000 * (Γ.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
              2 * Real.log 2)))) ≤ ρ'' ∧
        ∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν := by
  classical
  have hd1 : (1 : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : 0 < Γ.card := by exact_mod_cast hdpos
    exact_mod_cast h1
  have hBne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBcardpos : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hXcardpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXne
  -- Target bound and truncation level.
  set T : ℝ := 2 * Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) +
    2 * Real.log 2 with hTdef
  set k0 : ℕ := ⌈T / δ ^ 2⌉₊ + 1 with hk0def
  have hk0ge1 : (1 : ℝ) ≤ (k0 : ℝ) := by
    rw [hk0def]
    simp
  have hk0pos : (0 : ℝ) < (k0 : ℝ) := lt_of_lt_of_le one_pos hk0ge1
  have hkT : T < (k0 : ℝ) * δ ^ 2 := by
    have hδ2pos : (0 : ℝ) < δ ^ 2 := by positivity
    have hceil : T / δ ^ 2 ≤ (⌈T / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil hδ2pos.le
    rw [div_mul_cancel₀ T hδ2pos.ne'] at hmul
    have hk0cast : (k0 : ℝ) = (⌈T / δ ^ 2⌉₊ : ℝ) + 1 := by
      rw [hk0def]
      push_cast
      ring
    rw [hk0cast]
    have h2 : (⌈T / δ ^ 2⌉₊ : ℝ) * δ ^ 2 ≤
        ((⌈T / δ ^ 2⌉₊ : ℝ) + 1) * δ ^ 2 := by
      have h3 : (0 : ℝ) ≤ δ ^ 2 := hδ2pos.le
      nlinarith [h3]
    linarith [hmul, h2, hδ2pos]
  -- Small regular dilate.
  set ρ0 : ℝ := ρ / (200 * (k0 : ℝ) * (Γ.card : ℝ)) with hρ0def
  have hρ0pos : 0 < ρ0 := by
    rw [hρ0def]
    positivity
  have hρ0le2 : ρ0 ≤ 2 := by
    have hle : ρ0 ≤ ρ := by
      rw [hρ0def]
      refine div_le_self hρ0.le ?_
      have h1 : (1 : ℝ) ≤ 200 * (k0 : ℝ) * (Γ.card : ℝ) := by
        nlinarith [hk0ge1, hd1, hk0pos, hdpos]
      exact h1
    linarith [hle, hρ2]
  obtain ⟨ρ', hρ'ge, hρ'leρ0, hreg'⟩ :=
    exists_isRegularBohr_dilate (Γ := Γ) hρ0pos hρ0le2
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by linarith [hρ0pos] : (0 : ℝ) < ρ0 / 2)
    hρ'ge
  set ρplus : ℝ := ρ + ((2 * k0 : ℕ) : ℝ) * ρ' with hρplusdef
  have hρplus0 : 0 ≤ ρplus := by
    rw [hρplusdef]
    positivity
  have hcast2k0 : ((2 * k0 : ℕ) : ℝ) = 2 * (k0 : ℝ) := by push_cast; ring
  have h2kρ' : ((2 * k0 : ℕ) : ℝ) * ρ' ≤ ρ / (100 * (Γ.card : ℝ)) := by
    calc ((2 * k0 : ℕ) : ℝ) * ρ'
        ≤ ((2 * k0 : ℕ) : ℝ) * ρ0 :=
          mul_le_mul_of_nonneg_left hρ'leρ0 (by positivity)
      _ = ρ / (100 * (Γ.card : ℝ)) := by
          rw [hρ0def, hcast2k0]
          field_simp [hk0pos.ne', hdpos.ne']
          ring
  -- Size of the enlarged Bohr set.
  have hBplus_le : ((bohrSet Γ ρplus).card : ℝ) ≤
      2 * ((bohrSet Γ ρ).card : ℝ) := by
    set δp : ℝ := ((2 * k0 : ℕ) : ℝ) * ρ' / ρ with hδpdef
    have hδp0 : 0 < δp := by
      rw [hδpdef]
      refine div_pos ?_ hρ0
      rw [hcast2k0]
      positivity
    have hδple : δp ≤ 1 / (100 * (Γ.card : ℝ)) := by
      rw [hδpdef, div_le_iff₀ hρ0]
      have heq : (1 / (100 * (Γ.card : ℝ))) * ρ = ρ / (100 * (Γ.card : ℝ)) := by
        ring
      rw [heq]
      exact h2kρ'
    have hreg2 := (hregB δp hδp0 hδple).2
    have hwidth : (1 + δp) * ρ = ρplus := by
      rw [hδpdef, hρplusdef]
      field_simp [hρ0.ne']
    rw [hwidth] at hreg2
    have h100 : 100 * δp * (Γ.card : ℝ) ≤ 1 := by
      have h1 : δp * (100 * (Γ.card : ℝ)) ≤ 1 := by
        have h2 : δp * (100 * (Γ.card : ℝ)) ≤
            (1 / (100 * (Γ.card : ℝ))) * (100 * (Γ.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hδple (by positivity)
        rwa [one_div_mul_cancel (by positivity : (100 * (Γ.card : ℝ)) ≠ 0)] at h2
      linarith [h1]
    have h3 : (1 + 100 * δp * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ) ≤
        2 * ((bohrSet Γ ρ).card : ℝ) := by
      have h4 : (1 + 100 * δp * (Γ.card : ℝ)) ≤ 2 := by linarith [h100]
      exact mul_le_mul_of_nonneg_right h4 hBcardpos.le
    exact le_trans hreg2 h3
  have hBpluscardpos : (0 : ℝ) < ((bohrSet Γ ρplus).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρplus0⟩
  have hk : (k0 : ℝ) * δ ^ 2 >
      2 * Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) +
        2 * Real.log 2 := by
    have hlogle : Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) ≤
        Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) := by
      refine Real.log_le_log (div_pos hBpluscardpos hXcardpos) ?_
      exact (div_le_div_iff_of_pos_right hXcardpos).mpr hBplus_le
    linarith [hkT, hlogle]
  obtain ⟨Δ, hΔsub, _hΔdis, hcard, ρ'', hρ''pos, hρ''leρ, hDρ'', _hρ''le2,
    hρ''eq, hclose⟩ :=
    exists_clean_bohr_closeness hρ0 hρ'pos hρplus0 hreg' hdpos
      (le_refl ρplus) hX hXne hδ hk hν hν1
  have hlogle : Real.log (((bohrSet Γ ρplus).card : ℝ) / (X.card : ℝ)) ≤
      Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    exact (div_le_div_iff_of_pos_right hXcardpos).mpr hBplus_le
  -- Quantitative lower bound for `ρ''`.
  have hTnn : 0 ≤ T := by
    rw [hTdef]
    have hLnn : 0 ≤ Real.log ((2 * ((bohrSet Γ ρ).card : ℝ)) / (X.card : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hXcardpos]
      have h1 : (X.card : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hX
      linarith [h1, hBcardpos.le]
    have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [hLnn, hlog2nn]
  have hδ2pos : (0 : ℝ) < δ ^ 2 := by positivity
  have hδ2le1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hΔT : (Δ.card : ℝ) * δ ^ 2 ≤ T := by
    rw [hTdef]
    linarith [hcard, hlogle]
  have hk0δ : (k0 : ℝ) * δ ^ 2 ≤ 2 * (1 + T) := by
    have hk0cast : (k0 : ℝ) = (⌈T / δ ^ 2⌉₊ : ℝ) + 1 := by
      rw [hk0def]
      push_cast
      ring
    have hceil_lt : (⌈T / δ ^ 2⌉₊ : ℝ) < T / δ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hTnn hδ2pos.le)
    have h1 : (k0 : ℝ) * δ ^ 2 ≤ (T / δ ^ 2 + 2) * δ ^ 2 := by
      have h2 : (k0 : ℝ) ≤ T / δ ^ 2 + 2 := by rw [hk0cast]; linarith [hceil_lt]
      exact mul_le_mul_of_nonneg_right h2 hδ2pos.le
    rw [add_mul, div_mul_cancel₀ T hδ2pos.ne'] at h1
    linarith [h1, hδ2le1, hTnn]
  have hdenompos : (0 : ℝ) < 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
    have h1 : (0 : ℝ) < 1 + T := by linarith [hTnn]
    positivity
  have hLbρ : (ρ * ν * δ ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T)) ≤ ρ := by
    rw [div_le_iff₀ hdenompos]
    have hνδ : ν * δ ^ 2 ≤ 1 := mul_le_one₀ hν1 (by positivity) hδ2le1
    have hd2 : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 := one_le_pow₀ hd1
    have hC1 : (1 : ℝ) ≤ 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
      have h1T : (1 : ℝ) ≤ 1 + T := by linarith [hTnn]
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
            refine mul_le_mul (mul_le_mul (by norm_num) hd2 (by norm_num)
              (by norm_num)) h1T (by norm_num) ?_
            positivity
    have h2 := mul_le_mul_of_nonneg_left hνδ hρ0.le
    have h3 := mul_le_mul_of_nonneg_left hC1 hρ0.le
    linarith [h2, h3]
  have hLbDd : (ρ * ν * δ ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T)) ≤
      ν / ((2 * Δ.card + 2 : ℕ) : ℝ) := by
    have hDdpos : (0 : ℝ) < ((2 * Δ.card + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    rw [div_le_div_iff₀ hdenompos hDdpos]
    have hΔle : (Δ.card : ℝ) ≤ T / δ ^ 2 := (le_div_iff₀ hδ2pos).mpr hΔT
    have hρδ : ρ * δ ^ 2 * ((2 * Δ.card + 2 : ℕ) : ℝ) ≤
        1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
      have hcastDd : ((2 * Δ.card + 2 : ℕ) : ℝ) = 2 * (Δ.card : ℝ) + 2 := by
        push_cast
        ring
      rw [hcastDd]
      have h1 : δ ^ 2 * (2 * (Δ.card : ℝ) + 2) ≤ 2 * (1 + T) := by
        have h3 : δ ^ 2 * (2 * (Δ.card : ℝ) + 2) =
            2 * ((Δ.card : ℝ) * δ ^ 2) + 2 * δ ^ 2 := by ring
        rw [h3]
        linarith [hΔT, hδ2le1, hTnn]
      have h4 : ρ * (δ ^ 2 * (2 * (Δ.card : ℝ) + 2)) ≤ 2 * (2 * (1 + T)) :=
        mul_le_mul hρ2 h1 (by positivity) (by norm_num)
      have hd2 : (1 : ℝ) ≤ (Γ.card : ℝ) ^ 2 := one_le_pow₀ hd1
      have h5 : (2 : ℝ) * (2 * (1 + T)) ≤
          1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by
        calc (2 : ℝ) * (2 * (1 + T)) = 4 * (1 + T) := by ring
          _ ≤ 1000000 * ((Γ.card : ℝ) ^ 2 * (1 + T)) := by
              have h6 : (4 : ℝ) ≤ 1000000 * (Γ.card : ℝ) ^ 2 := by
                have h7 := mul_le_mul_of_nonneg_left hd2
                  (show (0 : ℝ) ≤ 1000000 by norm_num)
                linarith [h7]
              have h8 := mul_le_mul_of_nonneg_right h6
                (show (0 : ℝ) ≤ 1 + T by linarith [hTnn])
              linarith [h8]
          _ = 1000000 * (Γ.card : ℝ) ^ 2 * (1 + T) := by ring
      linarith [h4, h5]
    have hmul := mul_le_mul_of_nonneg_left hρδ hν.le
    linarith [hmul]
  have hLbη : (ρ * ν * δ ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T)) ≤
      (ν / (800 * (Γ.card : ℝ))) * ρ' := by
    have hηρ'ge : ν * ρ / (320000 * (k0 : ℝ) * (Γ.card : ℝ) ^ 2) ≤
        (ν / (800 * (Γ.card : ℝ))) * ρ' := by
      have hρ'ge2 : ρ / (400 * (k0 : ℝ) * (Γ.card : ℝ)) ≤ ρ' := by
        have h1 := hρ'ge
        rw [hρ0def] at h1
        have heq : (ρ / (200 * (k0 : ℝ) * (Γ.card : ℝ))) / 2 =
            ρ / (400 * (k0 : ℝ) * (Γ.card : ℝ)) := by
          rw [div_div]
          congr 1
          ring
        rwa [heq] at h1
      have h3 : (ν / (800 * (Γ.card : ℝ))) *
            (ρ / (400 * (k0 : ℝ) * (Γ.card : ℝ))) ≤
          (ν / (800 * (Γ.card : ℝ))) * ρ' :=
        mul_le_mul_of_nonneg_left hρ'ge2 (by positivity)
      have heq2 : (ν / (800 * (Γ.card : ℝ))) *
            (ρ / (400 * (k0 : ℝ) * (Γ.card : ℝ))) =
          ν * ρ / (320000 * (k0 : ℝ) * (Γ.card : ℝ) ^ 2) := by
        field_simp [hk0pos.ne', hdpos.ne']
        ring
      rwa [heq2] at h3
    refine le_trans ?_ hηρ'ge
    rw [div_le_div_iff₀ hdenompos (by positivity)]
    have hρδk : δ ^ 2 * (320000 * (k0 : ℝ)) ≤ 1000000 * (1 + T) := by
      linarith [hk0δ, hTnn]
    have hfinal : ρ * ν * (δ ^ 2 * (320000 * (k0 : ℝ))) ≤
        ρ * ν * (1000000 * (1 + T)) :=
      mul_le_mul_of_nonneg_left hρδk (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hfinal
      (show (0 : ℝ) ≤ (Γ.card : ℝ) ^ 2 by positivity)
    linarith [hmul2]
  have hLb : (ρ * ν * δ ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 * (1 + T)) ≤ ρ'' := by
    rw [hρ''eq]
    exact le_min hLbρ (le_min hLbDd hLbη)
  refine ⟨Δ, hΔsub, ?_, ρ'', hρ''pos, hρ''leρ, hDρ'', hLb, hclose⟩
  linarith [hcard, hlogle]

/-- Closeness input for `a5_smoothed_lower_of_setup` at threshold
`δ = 1/2`, from the clean Chang–Sanders theorem: for
`X ⊆ Bohr(Γ,ρ')` regular, `0 < ρ' ≤ 2`, `Γ` nonempty, and
`0 < ν ≤ 1`, there are `Δ` and `ρ''` with closeness on
`Spec_{1/2}(μ_X)`, the card bound, and the radius budget. -/
theorem exists_closeness_of_setup {Γ : Finset (AddChar G ℂ)}
    {ρ' ν : ℝ} (hρ'0 : 0 < ρ') (hρ'2 : ρ' ≤ 2)
    (hreg : IsRegularBohr Γ ρ') (hdpos : 0 < (Γ.card : ℝ))
    {X : Finset G} (hX : X ⊆ bohrSet Γ ρ') (hXne : X.Nonempty)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ'' : ℝ),
      (∀ γ ∈ Finset.univ.filter
          (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
        ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν) ∧
      0 < ρ'' ∧ ρ'' ≤ ρ' ∧
      ((2 * Δ.card + 2 : ℕ) : ℝ) * ρ'' ≤ ν ∧
      (Δ.card : ℝ) * (1 / 2 : ℝ) ^ 2 ≤
        2 * Real.log ((2 * ((bohrSet Γ ρ').card : ℝ)) / (X.card : ℝ)) +
          2 * Real.log 2 ∧
      ((ρ' * ν * (1 / 2 : ℝ) ^ 2) /
        (1000000 * (Γ.card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet Γ ρ').card : ℝ)) / (X.card : ℝ)) +
            2 * Real.log 2)))) ≤ ρ'' := by
  obtain ⟨Δ, _hΔsub, hΔcard, ρ'', hρ''pos, hρ''le, hρ''ν, hρ''lb, hclose⟩ :=
    exists_dissociated_bohr_closeness_clean (δ := 1 / 2) hρ'0 hρ'2 hreg hdpos
      hX hXne (by norm_num) (by norm_num) hν hν1
  exact ⟨Δ, ρ'', hclose, hρ''pos, hρ''le, hρ''ν, hΔcard, hρ''lb⟩
end Erdos787Analytic
