import Erdos787Analytic.RelativeChang

/-!
# Annihilator closeness for the relative large spectrum

If `σ` is a maximal dissociated subset of the `δ`-large spectrum of a
subset `X` of a Bohr set, then every character in the spectrum has a
representation `χ + ∑_{S} = ∑_{T}` with `S, T ⊆ σ` (coefficients in
`{-1, 0, 1}`, possibly overlapping).  Evaluating at `t` in the Bohr set
`Bohr(Γ ∪ σ, ρ')` and telescoping the product bound then gives
`|χ(t) - 1| ≤ (|S| + |T|) ρ' ≤ 2|σ| ρ'`.  Choosing
`ρ' = min(ρ, ν / (2|σ| + 2))` therefore yields the `ν`-closeness
conclusion of Schoen--Sisask Proposition 5.3 on a sub-Bohr set of rank
`|Γ| + |σ|`.  The cardinality bound for `σ` here is the error-term
bound of `RelativeChang` (`d log (10/ρ)` error); removing that error
term via the relative-entropy Chernoff bound of `RelativeEntropy`
remains separate.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Telescoping bound for a product of unit complex numbers:
`|∏ zᵢ - 1| ≤ ∑ |zᵢ - 1|`. -/
theorem norm_prod_sub_one_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {z : ι → ℂ} (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖(∏ i ∈ s, z i) - 1‖ ≤ ∑ i ∈ s, ‖z i - 1‖ := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have hza : ‖z a‖ = 1 := hz a (Finset.mem_insert_self a s)
      have hzs : ∀ i ∈ s, ‖z i‖ = 1 :=
        fun i hi => hz i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      calc ‖z a * (∏ i ∈ s, z i) - 1‖
          = ‖z a * ((∏ i ∈ s, z i) - 1) + (z a - 1)‖ := by
            congr 1
            ring
        _ ≤ ‖z a * ((∏ i ∈ s, z i) - 1)‖ + ‖z a - 1‖ := norm_add_le _ _
        _ = ‖(∏ i ∈ s, z i) - 1‖ + ‖z a - 1‖ := by
            rw [norm_mul, hza, one_mul]
        _ ≤ (∑ i ∈ s, ‖z i - 1‖) + ‖z a - 1‖ := by linarith [ih hzs]
        _ = ‖z a - 1‖ + ∑ i ∈ s, ‖z i - 1‖ := by ring

/-- Every element of a finset `Spec` has a `{-1, 0, 1}`-representation
over a maximal dissociated subset `σ ⊆ Spec`: there are `S, T ⊆ σ`
with `χ + ∑_{a ∈ S} a = ∑_{a ∈ T} a`. -/
theorem exists_subset_add_eq_sum_of_maximal_dissociated
    {A : Type*} [AddCommGroup A] [DecidableEq A] {σ Spec : Finset A}
    (hdis : DissociatedSet σ)
    (hmax : ∀ D' : Finset A, D' ⊆ Spec → DissociatedSet D' → σ ⊆ D' → D' = σ)
    (hσsub : σ ⊆ Spec) {χ : A} (hχ : χ ∈ Spec) :
    ∃ S ⊆ σ, ∃ T ⊆ σ, χ + ∑ a ∈ S, a = ∑ a ∈ T, a := by
  classical
  by_cases hχσ : χ ∈ σ
  · exact ⟨∅, Finset.empty_subset σ, {χ},
      Finset.singleton_subset_iff.mpr hχσ, by simp⟩
  · have hnot : ¬ DissociatedSet (insert χ σ) := by
      intro hins
      have heq := hmax (insert χ σ) (Finset.insert_subset hχ hσsub) hins
        (Finset.subset_insert χ σ)
      have hχmem : χ ∈ σ := heq ▸ Finset.mem_insert_self χ σ
      exact hχσ hχmem
    obtain ⟨S, hS, T, hT, hsum, hne⟩ :
        ∃ S ∈ (insert χ σ).powerset, ∃ T ∈ (insert χ σ).powerset,
          (∑ a ∈ S, a) = (∑ a ∈ T, a) ∧ S ≠ T := by
      unfold DissociatedSet at hnot
      push_neg at hnot
      exact hnot
    have hSsub : S ⊆ insert χ σ := Finset.mem_powerset.mp hS
    have hTsub : T ⊆ insert χ σ := Finset.mem_powerset.mp hT
    have hsub_of : ∀ U : Finset A, U ⊆ insert χ σ → χ ∉ U → U ⊆ σ := by
      intro U hU hχU x hx
      rcases Finset.mem_insert.mp (hU hx) with rfl | hxσ
      · exact absurd hx hχU
      · exact hxσ
    by_cases hχS : χ ∈ S <;> by_cases hχT : χ ∈ T
    · exfalso
      apply hne
      have hS' : S.erase χ ⊆ σ :=
        hsub_of _ ((Finset.erase_subset χ S).trans hSsub)
          (Finset.notMem_erase χ S)
      have hT' : T.erase χ ⊆ σ :=
        hsub_of _ ((Finset.erase_subset χ T).trans hTsub)
          (Finset.notMem_erase χ T)
      have heq : (∑ a ∈ S.erase χ, a) = (∑ a ∈ T.erase χ, a) := by
        have hcancel : χ + (∑ a ∈ S.erase χ, a) = χ + (∑ a ∈ T.erase χ, a) := by
          rw [Finset.add_sum_erase S (fun a : A => a) hχS,
            Finset.add_sum_erase T (fun a : A => a) hχT]
          exact hsum
        exact add_left_cancel hcancel
      have hST : S.erase χ = T.erase χ :=
        hdis _ (Finset.mem_powerset.mpr hS') _ (Finset.mem_powerset.mpr hT') heq
      calc S = insert χ (S.erase χ) := (Finset.insert_erase hχS).symm
        _ = insert χ (T.erase χ) := by rw [hST]
        _ = T := Finset.insert_erase hχT
    · refine ⟨S.erase χ, ?_, T, hsub_of T hTsub hχT, ?_⟩
      · exact hsub_of _ ((Finset.erase_subset χ S).trans hSsub)
          (Finset.notMem_erase χ S)
      · rw [Finset.add_sum_erase S (fun a : A => a) hχS]
        exact hsum
    · refine ⟨T.erase χ, ?_, S, hsub_of S hSsub hχS, ?_⟩
      · exact hsub_of _ ((Finset.erase_subset χ T).trans hTsub)
          (Finset.notMem_erase χ T)
      · rw [Finset.add_sum_erase T (fun a : A => a) hχT]
        exact hsum.symm
    · exfalso
      exact hne (hdis S (Finset.mem_powerset.mpr (hsub_of S hSsub hχS)) T
        (Finset.mem_powerset.mpr (hsub_of T hTsub hχT)) hsum)

/-- Closeness of a character with a `σ`-representation on
`Bohr(Γ ∪ σ, ρ')`: `|χ(t) - 1| ≤ (|S| + |T|) ρ'`. -/
theorem norm_sub_one_le_of_rep {Γ σ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    {t : G} (ht : t ∈ bohrSet (Γ ∪ σ) ρ') {χ : AddChar G ℂ}
    {S T : Finset (AddChar G ℂ)} (hS : S ⊆ σ) (hT : T ⊆ σ)
    (hrep : χ + ∑ ψ ∈ S, ψ = ∑ ψ ∈ T, ψ) :
    ‖χ t - 1‖ ≤ ((S.card + T.card : ℕ) : ℝ) * ρ' := by
  have htσ : ∀ ψ ∈ σ, ‖ψ t - 1‖ ≤ ρ' := by
    intro ψ hψ
    exact (mem_bohrSet.mp ht) ψ (Finset.mem_union_right Γ hψ)
  have heval : χ t * (∏ ψ ∈ S, ψ t) = ∏ ψ ∈ T, ψ t := by
    have h2 := congrArg (fun ψ : AddChar G ℂ => ψ t) hrep
    simp only [AddChar.add_apply, AddChar.sum_apply] at h2
    exact h2
  have hnorm1 : ∀ ψ : AddChar G ℂ, ‖ψ t‖ = 1 := fun ψ => AddChar.norm_apply ψ t
  have hunitS : ‖∏ ψ ∈ S, ψ t‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun ψ _ => hnorm1 ψ
  calc ‖χ t - 1‖ = ‖χ t * (∏ ψ ∈ S, ψ t) - (∏ ψ ∈ S, ψ t)‖ := by
        calc ‖χ t - 1‖ = ‖(χ t - 1) * (∏ ψ ∈ S, ψ t)‖ := by
              rw [norm_mul, hunitS, mul_one]
          _ = ‖χ t * (∏ ψ ∈ S, ψ t) - (∏ ψ ∈ S, ψ t)‖ := by
              congr 1
              ring
    _ ≤ ‖(∏ ψ ∈ T, ψ t) - 1‖ + ‖(∏ ψ ∈ S, ψ t) - 1‖ := by
        rw [heval]
        calc ‖(∏ ψ ∈ T, ψ t) - (∏ ψ ∈ S, ψ t)‖
            = ‖((∏ ψ ∈ T, ψ t) - 1) - ((∏ ψ ∈ S, ψ t) - 1)‖ := by
              congr 1
              ring
          _ ≤ ‖(∏ ψ ∈ T, ψ t) - 1‖ + ‖(∏ ψ ∈ S, ψ t) - 1‖ :=
              norm_sub_le _ _
    _ ≤ (∑ ψ ∈ T, ‖ψ t - 1‖) + (∑ ψ ∈ S, ‖ψ t - 1‖) :=
        add_le_add
          (norm_prod_sub_one_le fun ψ _ => hnorm1 ψ)
          (norm_prod_sub_one_le fun ψ _ => hnorm1 ψ)
    _ ≤ (T.card : ℝ) * ρ' + (S.card : ℝ) * ρ' := by
        have hTle := Finset.sum_le_card_nsmul T (fun ψ => ‖ψ t - 1‖) ρ'
          (fun ψ hψ => htσ ψ (hT hψ))
        have hSle := Finset.sum_le_card_nsmul S (fun ψ => ‖ψ t - 1‖) ρ'
          (fun ψ hψ => htσ ψ (hS hψ))
        simp only [nsmul_eq_mul] at hTle hSle
        exact add_le_add hTle hSle
    _ = ((S.card + T.card : ℕ) : ℝ) * ρ' := by
        push_cast
        ring

/-- Relative Chang--Sanders closeness form (error-term cardinality
bound): for `X ⊆ Bohr(Γ, ρ)` nonempty, `0 < ρ ≤ 2`, `0 ≤ δ`, `ν > 0`,
there is a dissociated `σ` in the `δ`-large spectrum of `X` spanning
the spectrum, with
`|σ| δ² ≤ 2 (log (|Bohr| / |X|) + |Γ| log (10/ρ))`, and a radius
`ρ' = min(ρ, ν / (2|σ| + 2)) > 0` such that every character in the
`δ`-large spectrum satisfies `|γ(t) - 1| ≤ ν` for all
`t ∈ Bohr(Γ ∪ σ, ρ')`. -/
theorem exists_dissociated_bohr_closeness_relative
    {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {X : Finset G}
    (hX : X ⊆ bohrSet Γ ρ) (hXne : X.Nonempty) (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    {δ : ℝ} (hδ : 0 ≤ δ) {ν : ℝ} (hν : 0 < ν) :
    ∃ σ : Finset (AddChar G ℂ),
      σ ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖) ∧
      DissociatedSet σ ∧
      (∀ χ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
        χ ∈ AddSubgroup.closure (↑σ : Set (AddChar G ℂ))) ∧
      (σ.card : ℝ) * δ ^ 2 ≤
        2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
          (Γ.card : ℝ) * Real.log (10 / ρ)) ∧
      ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
        ((2 * σ.card + 2 : ℕ) : ℝ) * ρ' ≤ ν ∧
        ∀ γ ∈ Finset.univ.filter
            (fun ψ : AddChar G ℂ => δ ≤ ‖fourierCoeff (densityOfSubset X) ψ‖),
          ∀ t ∈ bohrSet (Γ ∪ σ) ρ', ‖γ t - 1‖ ≤ ν := by
  classical
  obtain ⟨σ, hσsub, hσdis, hmax, hspan⟩ :=
    largeSpectrum_subset_span_maximal_dissociated (densityOfSubset X) δ
  have hcard : (σ.card : ℝ) * δ ^ 2 ≤
      2 * (Real.log (((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) +
        (Γ.card : ℝ) * Real.log (10 / ρ)) :=
    card_mul_sq_le_relative hX hXne hρ0 hρ2 hσdis hδ
      (fun γ hγ => (Finset.mem_filter.mp (hσsub hγ)).2)
  set D : ℝ := ((2 * σ.card + 2 : ℕ) : ℝ) with hDdef
  have hDpos : (0 : ℝ) < D := by
    rw [hDdef]
    exact_mod_cast Nat.succ_pos _
  set ρ' : ℝ := min ρ (ν / D) with hρ'def
  have hρ'pos : 0 < ρ' :=
    lt_min hρ0 (div_pos hν hDpos)
  have hρ'le : ρ' ≤ ρ := min_le_left _ _
  have hDρ' : D * ρ' ≤ ν := by
    calc D * ρ' ≤ D * (ν / D) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hDpos.le
      _ = ν := mul_div_cancel₀ ν hDpos.ne'
  refine ⟨σ, hσsub, hσdis, hspan, hcard, ρ', hρ'pos, hρ'le, hDρ', ?_⟩
  intro γ hγ t ht
  obtain ⟨S, hS, T, hT, hrep⟩ :=
    exists_subset_add_eq_sum_of_maximal_dissociated hσdis hmax hσsub hγ
  have hclose := norm_sub_one_le_of_rep ht hS hT hrep
  have hcardle : ((S.card + T.card : ℕ) : ℝ) ≤ D := by
    rw [hDdef]
    have h1 : S.card + T.card ≤ 2 * σ.card + 2 := by
      have hSle := Finset.card_le_card hS
      have hTle := Finset.card_le_card hT
      omega
    exact_mod_cast h1
  calc ‖γ t - 1‖ ≤ ((S.card + T.card : ℕ) : ℝ) * ρ' := hclose
    _ ≤ D * ρ' := mul_le_mul_of_nonneg_right hcardle hρ'pos.le
    _ ≤ ν := hDρ'

end Erdos787Analytic
