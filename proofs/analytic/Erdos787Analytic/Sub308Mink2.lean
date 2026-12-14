import Erdos787Analytic.Sub303SuccMin
import Mathlib

/-!
# Sub266 scratch: Minkowski II for the sup norm via Henk's lattice-point
counting proof (Bambah–Woods–Zassenhaus / Henk, arXiv:math/0204158 §2),
finite form for the cube and the lattice `Λ265 Γ ⊆ ℤ^Γ`.

Result proved here (constant `2^(d-1)`, NOT the exact constant 1):
for the greedy sup-norm successive minima `lam j = ‖v j‖∞` of `Λ265`,
`∏ j, lam j ≤ 2^(d-1) * (N:ℝ)^(d-1) = 2^(d-1) * det Λ`,
by Henk's counting argument: with `q_j(L) = ⌊2L/lam_j⌋₊ + 1` and integers
`n_j` with `q_j ≤ n_j ≤ 2 q_j`, `n_last = q_last`, `n_{j+1 ∣ n_j} ∣ n_j`,
the sublattice `Λ̃ = Σ ℤ n_j b_j` (for a `ℤ`-basis `b` of `Λ` adapted to
the flag `span(v_1,..,v_j)`) satisfies `2·[-L,L]^d ∩ Λ̃ = {0}`; hence
`#([-L,L]^d ∩ Λ) ≤ ∏ n_j ≤ 2^(d-1) ∏ q_j`.  The matching lower bound
`#([-NK,NK)^d ∩ Λ) ≥ N (2K)^d` is exact (residue classes mod `N`), and
`K → ∞` gives the product bound.  This is assembled into
`exists_succMinData264C266` (the `SuccMinData264` of Sub297OneStep with
`hprod` weakened by the factor `2^(d-1)`), and the downstream corrected
product bound `prod_succLen_ge266C` with the factor `2^(-(d-1))`.
The exact bound `∏ lam ≤ N^(d-1)` (Davenport volume proof) is NOT
claimed here.
-/

open Erdos787Analytic Erdos787Analytic.Sub297OneStep Erdos787Analytic.Sub303SuccMin Module

namespace Erdos787Analytic.Sub308Mink2

open Finset Filter Topology

variable {N : ℕ} [NeZero N] {Γ : Finset (AddChar (ZMod N) ℂ)}

/-! ## §0. Casts, sup norm, denominators -/

/-- Coordinatewise cast `ℤ^η → ℚ^η` as a `ℤ`-linear map. -/
def castZQ (η : Type*) : (η → ℤ) →ₗ[ℤ] (η → ℚ) where
  toFun w γ := (w γ : ℚ)
  map_add' x y := by funext γ; simp
  map_smul' c x := by funext γ; simp [Pi.smul_apply, zsmul_eq_mul]

@[simp] theorem castZQ_apply (η : Type*) (w : η → ℤ) (γ : η) :
    castZQ η w γ = (w γ : ℚ) := rfl

theorem castZQ_injective (η : Type*) : Function.Injective (castZQ η) := by
  intro x y h
  funext γ
  have hγ := congrFun h γ
  simp only [castZQ_apply] at hγ
  exact_mod_cast hγ

/-- Sup norm (as a natural number) of an integer vector. -/
def snorm266 {ι : Type*} [Fintype ι] (w : ι → ℤ) : ℕ :=
  Finset.univ.sup (fun γ => (w γ).natAbs)

theorem natAbs_le_snorm266 {ι : Type*} [Fintype ι] (w : ι → ℤ) (γ : ι) :
    (w γ).natAbs ≤ snorm266 w := by
  unfold snorm266
  exact Finset.le_sup (f := fun γ => (w γ).natAbs) (Finset.mem_univ γ)

theorem snorm266_pos_of_ne_zero {ι : Type*} [Fintype ι] {w : ι → ℤ} (hw : w ≠ 0) :
    0 < snorm266 w := by
  obtain ⟨γ, hγ⟩ : ∃ γ, w γ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw (funext fun γ => by simpa using hc γ)
  have h1 : (w γ).natAbs ≠ 0 := fun hz => hγ (Int.natAbs_eq_zero.mp hz)
  have h2 := natAbs_le_snorm266 w γ
  omega

theorem abs_le_snorm266_real {ι : Type*} [Fintype ι] (w : ι → ℤ) (γ : ι) :
    |(w γ : ℝ)| ≤ (snorm266 w : ℝ) := by
  have h : ((w γ).natAbs : ℝ) ≤ (snorm266 w : ℝ) := by
    exact_mod_cast natAbs_le_snorm266 w γ
  rw [Nat.cast_natAbs] at h
  exact_mod_cast h

/-- Clearing denominators for a finite family of rationals. -/
theorem exists_int_mul_eq_rat {κ : Type*} (s : Finset κ) (g : κ → ℚ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ i ∈ s, ∃ m : ℤ, (m : ℚ) = (D : ℚ) * g i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert a s ha ih =>
      obtain ⟨D, hD, hDs⟩ := ih
      have hden : (0 : ℚ) < ((g a).den : ℚ) := by
        exact_mod_cast (Rat.den_pos (g a))
      have hga : (((g a).num : ℤ) : ℚ) = (((g a).den : ℤ) : ℚ) * g a := by
        have h1 : ((g a).num : ℚ) / ((g a).den : ℚ) = g a := Rat.num_div_den (g a)
        have h2 : ((g a).den : ℚ) ≠ 0 := ne_of_gt hden
        have h3 : ((g a).num : ℚ) = ((g a).den : ℚ) * g a := by
          nth_rewrite 3 [← h1]
          exact (mul_div_cancel₀ _ h2).symm
        simpa using h3
      refine ⟨D * ((g a).den : ℤ), mul_ne_zero hD (by exact_mod_cast (Rat.den_pos (g a)).ne'), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ⟨(g i).num * D, by push_cast; linear_combination (D : ℚ) * hga⟩
      · obtain ⟨m, hm⟩ := hDs i hi'
        exact ⟨m * ((g a).den : ℤ), by push_cast; linear_combination ((g a).den : ℚ) * hm⟩

/-- A `ℤ`-linearly independent family of integer vectors is
`ℚ`-linearly independent after casting to `ℚ` (clear denominators). -/
theorem linIndep_cast_rat {κ η : Type*} [Fintype κ] {w : κ → η → ℤ}
    (hw : LinearIndependent ℤ w) :
    LinearIndependent ℚ (fun i γ => ((w i γ : ℤ) : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨D, hD, hDg⟩ := exists_int_mul_eq_rat Finset.univ g
  choose m hm using (fun i => hDg i (Finset.mem_univ i))
  have hsumZ : ∑ j, m j • w j = 0 := by
    funext γ
    have hγ0 : (∑ j, g j * ((w j γ : ℤ) : ℚ)) = 0 := by
      have hγ := congrFun hg γ
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hγ
    have hcast : (((∑ j, m j • w j) γ : ℤ) : ℚ) = 0 := by
      have hterm : ∀ j : κ, ((m j : ℚ)) * ((w j γ : ℤ) : ℚ)
          = (D : ℚ) * (g j * ((w j γ : ℤ) : ℚ)) := by
        intro j
        rw [hm j]
        ring
      have step1 : (((∑ j, m j • w j) γ : ℤ) : ℚ)
          = ∑ j, (m j : ℚ) * ((w j γ : ℤ) : ℚ) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      rw [step1]
      calc ∑ j, (m j : ℚ) * ((w j γ : ℤ) : ℚ)
          = ∑ j, (D : ℚ) * (g j * ((w j γ : ℤ) : ℚ)) :=
            Finset.sum_congr rfl (fun j _ => hterm j)
        _ = (D : ℚ) * (∑ j, g j * ((w j γ : ℤ) : ℚ)) := (Finset.mul_sum ..).symm
        _ = 0 := by rw [hγ0, mul_zero]
    have hγZ : ((∑ j, m j • w j) γ : ℤ) = 0 := by exact_mod_cast hcast
    simpa using hγZ
  have hm0 : m i = 0 := (Fintype.linearIndependent_iff.mp hw) m hsumZ i
  have hDi : (D : ℚ) * g i = 0 := by rw [← hm i, hm0]; simp
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  exact (mul_eq_zero.mp hDi).resolve_left hD0

/-! ## §1. The flag spans and saturated sublattices -/

/-- `W_m = span_ℚ {v_j : j.val < m}`. -/
def W266 {d : ℕ} (v : Fin d → ↥Γ → ℤ) (m : ℕ) : Submodule ℚ (↥Γ → ℚ) :=
  Submodule.span ℚ ((fun j => castZQ _ (v j)) '' {j | j.val < m})

/-- `F_m = Λ ∩ W_m` (saturated sublattice), a `ℤ`-submodule of `ℤ^Γ`. -/
def F266 {d : ℕ} (v : Fin d → ↥Γ → ℤ) (m : ℕ) : Submodule ℤ (↥Γ → ℤ) :=
  Λ265 Γ ⊓ ((W266 v m).restrictScalars ℤ).comap (castZQ _)

theorem mem_F266 {d : ℕ} {v : Fin d → ↥Γ → ℤ} {m : ℕ} {x : ↥Γ → ℤ} :
    x ∈ F266 v m ↔ x ∈ Λ265 Γ ∧ castZQ _ x ∈ W266 v m := by
  simp [F266]

theorem W266_mono {d : ℕ} {v : Fin d → ↥Γ → ℤ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    W266 v m₁ ≤ W266 v m₂ := by
  apply Submodule.span_mono
  exact Set.image_mono (fun j hj => lt_of_lt_of_le hj h)

theorem F266_mono {d : ℕ} {v : Fin d → ↥Γ → ℤ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    F266 v m₁ ≤ F266 v m₂ := by
  intro x hx
  rw [mem_F266] at hx ⊢
  exact ⟨hx.1, W266_mono h hx.2⟩

/-- Saturation: if `c ≠ 0`, `x ∈ Λ` and `c • x ∈ F_m`, then `x ∈ F_m`. -/
theorem mem_F266_of_smul_mem {d : ℕ} {v : Fin d → ↥Γ → ℤ} {m : ℕ} {c : ℤ} (hc : c ≠ 0)
    {x : ↥Γ → ℤ} (hxΛ : x ∈ Λ265 Γ) (hx : c • x ∈ F266 v m) : x ∈ F266 v m := by
  rw [mem_F266] at hx ⊢
  refine ⟨hxΛ, ?_⟩
  have hcast : castZQ _ (c • x) = (c : ℚ) • castZQ _ x := by
    funext γ
    simp [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hxW : castZQ _ x = (c : ℚ)⁻¹ • castZQ _ (c • x) := by
    rw [hcast, smul_smul, inv_mul_cancel₀ hcQ, one_smul]
  rw [hxW]
  exact Submodule.smul_mem _ _ hx.2

theorem castZQ_mem_span_of_basis {n : ℕ} {Fsub : Submodule ℤ (↥Γ → ℤ)}
    (b : Basis (Fin n) ℤ Fsub) (x : ↥Γ → ℤ) (hx : x ∈ Fsub) :
    castZQ _ x ∈ Submodule.span ℚ (Set.range (fun i => castZQ _ ((b i : ↥Γ → ℤ)))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i => ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ), ?_⟩
  have hexp : (⟨x, hx⟩ : Fsub) = ∑ i, (b.repr ⟨x, hx⟩ i) • b i := (b.sum_repr _).symm
  funext γ
  have hcoeγ : x γ = ∑ i, (b.repr ⟨x, hx⟩ i) * ((b i : ↥Γ → ℤ) γ) := by
    have h := congrFun (congrArg (fun y : Fsub => (y : ↥Γ → ℤ)) hexp) γ
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have hcast : ((x γ : ℤ) : ℚ) =
      ∑ i, ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) * (((b i : ↥Γ → ℤ) γ : ℤ) : ℚ) := by
    rw [hcoeγ]
    push_cast
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, castZQ_apply, smul_eq_mul]
  exact hcast.symm

/-- The cardinal of `{j : Fin d // j.val < m}` is `m` (for `m ≤ d`). -/
theorem card_subtype_val_lt {d m : ℕ} (hm : m ≤ d) :
    Fintype.card {j : Fin d // j.val < m} = m := by
  let e : {j : Fin d // j.val < m} ≃ Fin m :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, i.isLt⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun i => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem finrank_W266 {d : ℕ} {v : Fin d → ↥Γ → ℤ}
    (hv : LinearIndependent ℚ (fun j => castZQ _ (v j))) {m : ℕ} (hm : m ≤ d) :
    Module.finrank ℚ (W266 v m) = m := by
  have hu : LinearIndependent ℚ (fun i : {j : Fin d // j.val < m} => castZQ _ (v i.1)) :=
    hv.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun i : {j : Fin d // j.val < m} => castZQ _ (v i.1))
      = (fun j => castZQ _ (v j)) '' {j | j.val < m} := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  have h := finrank_span_eq_card hu
  rw [hrange] at h
  unfold W266
  rw [h, card_subtype_val_lt hm]

/- `finrank_ℤ F_m = m`: half via the cast `ℤ`-basis (upper bound) and
half via the vectors `v_j ∈ F_m` (lower bound). -/
set_option maxHeartbeats 800000 in
theorem finrank_F266 {d : ℕ} {v : Fin d → ↥Γ → ℤ}
    (hvΛ : ∀ j, v j ∈ Λ265 Γ)
    (hv : LinearIndependent ℚ (fun j => castZQ _ (v j)))
    {m : ℕ} (hm : m ≤ d) :
    Module.finrank ℤ (F266 v m) = m := by
  obtain ⟨n, b0⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ↥Γ) (F266 v m)
  have hb0cast : LinearIndependent ℚ (fun i => castZQ _ ((b0 i : ↥Γ → ℤ))) := by
    have hZ : LinearIndependent ℤ (fun i => (b0 i : ↥Γ → ℤ)) :=
      b0.linearIndependent.map' (F266 v m).subtype ((F266 v m).ker_subtype)
    exact linIndep_cast_rat hZ
  have hn_eq : Module.finrank ℤ (F266 v m) = n := by
    rw [Module.finrank_eq_card_basis b0, Fintype.card_fin]
  have hmemW : ∀ i, castZQ _ ((b0 i : ↥Γ → ℤ)) ∈ W266 v m := fun i => (mem_F266.mp (b0 i).2).2
  have hn_le : n ≤ m := by
    have hfam : LinearIndependent ℚ
        (fun i : Fin n => (⟨castZQ _ ((b0 i : ↥Γ → ℤ)), hmemW i⟩ : W266 v m)) :=
      LinearIndependent.of_comp (W266 v m).subtype hb0cast
    have hle := hfam.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_W266 hv hm] at hle
    exact hle
  have hvF : ∀ j : {j : Fin d // j.val < m}, v j.1 ∈ F266 v m := by
    intro j
    rw [mem_F266]
    exact ⟨hvΛ j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩⟩
  have hn_ge : m ≤ n := by
    have hsub : LinearIndependent ℚ
        (fun j : {j : Fin d // j.val < m} => castZQ _ (v j.1)) :=
      hv.comp Subtype.val Subtype.val_injective
    have hmemS : ∀ j : {j : Fin d // j.val < m},
        castZQ _ (v j.1) ∈ Submodule.span ℚ
          (Set.range (fun i => castZQ _ ((b0 i : ↥Γ → ℤ)))) :=
      fun j => castZQ_mem_span_of_basis b0 _ (hvF j)
    have hfam : LinearIndependent ℚ
        (fun j : {j : Fin d // j.val < m} =>
          (⟨castZQ _ (v j.1), hmemS j⟩ :
            Submodule.span ℚ (Set.range (fun i => castZQ _ ((b0 i : ↥Γ → ℤ)))))) :=
      LinearIndependent.of_comp
        (Submodule.span ℚ (Set.range (fun i => castZQ _ ((b0 i : ↥Γ → ℤ))))).subtype hsub
    have hle := hfam.fintype_card_le_finrank
    rw [card_subtype_val_lt hm, finrank_span_eq_card hb0cast, Fintype.card_fin] at hle
    exact hle
  rw [hn_eq]
  omega

/-! ## §2. Greedy successive minima -/

theorem nsmul_basisFun_mem (γ : ↥Γ) :
    (N : ℤ) • (Pi.basisFun ℤ ↥Γ γ) ∈ Λ265 Γ := by
  classical
  rw [mem_Λ265]
  refine ⟨0, fun δ => ?_⟩
  by_cases hδ : δ = γ
  · subst hδ
    simp [Pi.basisFun_apply, Pi.single_apply]
  · simp [Pi.basisFun_apply, Pi.single_apply, hδ]

/-- Existence of the greedy family of length `k ≤ d`. -/
theorem exists_greedy_aux (hΓ : Γ.Nonempty) :
    ∀ k : ℕ, k ≤ Γ.card →
      ∃ v : Fin k → ↥Γ → ℤ,
        (∀ j, v j ∈ Λ265 Γ) ∧
        (∀ j, 0 < snorm266 (v j)) ∧
        LinearIndependent ℚ (fun j => castZQ _ (v j)) ∧
        (∀ j, ∀ x ∈ Λ265 Γ, castZQ _ x ∉ W266 v j.val →
          snorm266 (v j) ≤ snorm266 x) := by
  classical
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨fun j => 0, fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩
      · cases j with | mk i hi => simp at hi
      · cases j with | mk i hi => simp at hi
      · rw [Fintype.linearIndependent_iff]
        intro g _ j
        cases j with | mk i hi => simp at hi
      · cases j with | mk i hi => simp at hi
  | succ k ih =>
      intro hk
      obtain ⟨v, hvΛ, -, hvindep, hvmin⟩ := ih (by omega)
      have hkcard : k < Γ.card := hk
      set S0 : Submodule ℚ (↥Γ → ℚ) :=
        Submodule.span ℚ (Set.range (fun j => castZQ _ (v j))) with hS0def
      have hcardι : Fintype.card ↥Γ = Γ.card := by simp
      -- some `N • e_γ ∉ S0`, else `S0 = ⊤`, contradicting `finrank S0 = k < d`
      have hexists_out : ∃ x ∈ Λ265 Γ, castZQ _ x ∉ S0 := by
        by_contra hcon
        push Not at hcon
        have hbasis : ∀ γ : ↥Γ, Pi.basisFun ℚ ↥Γ γ ∈ S0 := by
          intro γ
          have hmem : castZQ _ ((N : ℤ) • (Pi.basisFun ℤ ↥Γ γ)) ∈ S0 :=
            hcon _ (nsmul_basisFun_mem γ)
          have heq : castZQ _ ((N : ℤ) • (Pi.basisFun ℤ ↥Γ γ))
              = (N : ℚ) • Pi.basisFun ℚ ↥Γ γ := by
            funext δ
            by_cases hδ : δ = γ
            · subst hδ
              simp [Pi.basisFun_apply, Pi.single_apply]
            · simp [Pi.basisFun_apply, Pi.single_apply, hδ]
          rw [heq] at hmem
          have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
          have := Submodule.smul_mem S0 (N : ℚ)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hN0, one_smul] at this
        have htop : S0 = ⊤ := by
          rw [eq_top_iff]
          rw [← (Pi.basisFun ℚ ↥Γ).span_eq]
          apply Submodule.span_le.mpr
          rintro _ ⟨γ, rfl⟩
          exact hbasis γ
        have hfin1 : Module.finrank ℚ S0 = k := by
          rw [hS0def, finrank_span_eq_card hvindep, Fintype.card_fin]
        have hfin2 : Module.finrank ℚ S0 = Γ.card := by
          rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hcardι]
        omega
      -- the minimizer
      set A : Set ℕ := {n | ∃ x ∈ Λ265 Γ, snorm266 x = n ∧ castZQ _ x ∉ S0} with hAdef
      have hAne : ∃ n, n ∈ A := by
        obtain ⟨x, hxΛ, hxout⟩ := hexists_out
        exact ⟨snorm266 x, x, hxΛ, rfl, hxout⟩
      have hfind := Nat.find_spec hAne
      obtain ⟨w, hwΛ, hwsnorm, hwout⟩ := hfind
      have hmin : ∀ x ∈ Λ265 Γ, castZQ _ x ∉ S0 → snorm266 w ≤ snorm266 x := by
        intro x hxΛ hxout
        have hle : Nat.find hAne ≤ snorm266 x :=
          Nat.find_min' hAne ⟨x, hxΛ, rfl, hxout⟩
        rw [← hwsnorm] at hle
        exact hle
      have hwne : w ≠ 0 := by
        intro hw0
        apply hwout
        rw [hw0, map_zero]
        exact Submodule.zero_mem S0
      -- image-set identities for the snoc family
      have hcomp : (fun j => castZQ ↥Γ ((@Fin.snoc k (fun _ => ↥Γ → ℤ) v w) j))
          = @Fin.snoc k (fun _ => ↥Γ → ℚ) (fun j => castZQ ↥Γ (v j)) (castZQ ↥Γ w) := by
        funext j
        refine Fin.lastCases (motive := fun j => castZQ ↥Γ
            ((@Fin.snoc k (fun _ => ↥Γ → ℤ) v w) j)
          = (@Fin.snoc k (fun _ => ↥Γ → ℚ) (fun j => castZQ ↥Γ (v j)) (castZQ ↥Γ w)) j) ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i
          simp [Fin.snoc_castSucc]
      have himage_lt : ∀ i : Fin k,
          (fun j => castZQ _ ((@Fin.snoc k (fun _ => ↥Γ → ℤ) v w) j)) '' {j : Fin (k + 1) | j.val < i.val}
            = (fun j => castZQ _ (v j)) '' {j : Fin k | j.val < i.val} := by
        intro i
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have htlast : t ≠ Fin.last k := by
            intro htl
            subst htl
            simp only [Fin.val_last] at ht
            have := i.isLt
            omega
          obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.mpr htlast
          refine ⟨s, by simpa using ht, ?_⟩
          simp [Fin.snoc_castSucc]
        · rintro ⟨s, hs, rfl⟩
          exact ⟨Fin.castSucc s, by simpa using hs, by simp [Fin.snoc_castSucc]⟩
      have himage_last :
          (fun j => castZQ _ ((@Fin.snoc k (fun _ => ↥Γ → ℤ) v w) j)) '' {j : Fin (k + 1) | j.val < k}
            = Set.range (fun j => castZQ _ (v j)) := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have htlast : t ≠ Fin.last k := by
            intro htl
            subst htl
            simp only [Fin.val_last] at ht
            omega
          obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.mpr htlast
          exact ⟨s, by simp [Fin.snoc_castSucc]⟩
        · rintro ⟨s, rfl⟩
          exact ⟨Fin.castSucc s, by simpa using s.isLt, by simp [Fin.snoc_castSucc]⟩
      refine ⟨Fin.snoc v w, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using hwΛ
        · intro i
          simpa [Fin.snoc_castSucc] using hvΛ i
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using snorm266_pos_of_ne_zero hwne
        · intro i
          have hvi : v i ≠ 0 := by
            intro h0
            exact hvindep.ne_zero i (by simp [h0])
          have hposi : 0 < snorm266 (v i) := snorm266_pos_of_ne_zero hvi
          simpa [Fin.snoc_castSucc] using hposi
      · rw [hcomp]
        exact hvindep.finSnoc hwout
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · -- last index: `W (last).val = S0`
          intro x hxΛ hxout
          have hW : W266 (Fin.snoc v w) (Fin.last k).val = S0 := by
            unfold W266
            rw [hS0def, Fin.val_last, himage_last]
          rw [hW] at hxout
          simpa [Fin.snoc_last] using hmin x hxΛ hxout
        · intro i x hxΛ hxout
          have hW : W266 (Fin.snoc v w) (Fin.castSucc i).val = W266 v i.val := by
            unfold W266
            congr 1
            exact himage_lt i
          rw [hW] at hxout
          have h := hvmin i x hxΛ hxout
          simpa [Fin.snoc_castSucc] using h

/-! ## §3. Flag-adapted basis (Smith step) -/

/- The Smith step: some `w ∈ F_{m+1}` generates `F_{m+1}` modulo `F_m`. -/
set_option maxHeartbeats 800000 in
theorem exists_smith_w266 {d : ℕ} {v : Fin d → ↥Γ → ℤ}
    (hvΛ : ∀ j, v j ∈ Λ265 Γ)
    (hv : LinearIndependent ℚ (fun j => castZQ _ (v j)))
    {m : ℕ} (hm : m + 1 ≤ d) :
    ∃ w ∈ F266 v (m + 1),
      (∀ c : ℤ, ∀ x ∈ F266 v m, c • w + x = 0 → c = 0) ∧
      (∀ z ∈ F266 v (m + 1), ∃ c : ℤ, z + c • w ∈ F266 v m) := by
  obtain ⟨n, o, hno, bO, bN, a, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le (Pi.basisFun ℤ ↥Γ) (F266 v m) (F266 v (m + 1))
      (F266_mono (Nat.le_succ m))
  have hn : n = m := by
    have h1 : Module.finrank ℤ (F266 v m) = n := by
      rw [Module.finrank_eq_card_basis bN, Fintype.card_fin]
    have h2 := finrank_F266 hvΛ hv (le_trans (Nat.le_succ m) hm)
    omega
  have ho : o = m + 1 := by
    have h1 : Module.finrank ℤ (F266 v (m + 1)) = o := by
      rw [Module.finrank_eq_card_basis bO, Fintype.card_fin]
    have h2 := finrank_F266 hvΛ hv hm
    omega
  cases hn
  cases ho
  have hcastLE : ∀ i : Fin m, Fin.castLE hno i = Fin.castSucc i := fun i => Fin.ext rfl
  have ha_ne : ∀ i : Fin m, a i ≠ 0 := by
    intro i hai
    have h0 : (bN i : ↥Γ → ℤ) = 0 := by rw [hsnf i, hai]; simp
    have : bN i = 0 := Subtype.ext h0
    exact bN.ne_zero i this
  have hbO_mem : ∀ i : Fin m, (bO (Fin.castSucc i) : ↥Γ → ℤ) ∈ F266 v m := by
    intro i
    have hmem1 : (bO (Fin.castSucc i) : ↥Γ → ℤ) ∈ Λ265 Γ :=
      (mem_F266.mp (bO (Fin.castSucc i)).2).1
    have hsmul : a i • (bO (Fin.castSucc i) : ↥Γ → ℤ) ∈ F266 v m := by
      have h := hsnf i
      rw [hcastLE] at h
      rw [← h]
      exact (bN i).2
    exact mem_F266_of_smul_mem (ha_ne i) hmem1 hsmul
  refine ⟨(bO (Fin.last m) : ↥Γ → ℤ), (bO (Fin.last m)).2, ?_, ?_⟩
  · -- independence of the last Smith vector modulo `F_m`
    intro c x hxF hsum
    by_contra hc
    have hcw : c • (bO (Fin.last m) : ↥Γ → ℤ) ∈ F266 v m := by
      have heq : c • (bO (Fin.last m) : ↥Γ → ℤ) = -x := eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact (F266 v m).neg_mem hxF
    have hwFm : (bO (Fin.last m) : ↥Γ → ℤ) ∈ F266 v m :=
      mem_F266_of_smul_mem hc (mem_F266.mp (bO (Fin.last m)).2).1 hcw
    -- expand `w` in the `bN` basis, transport to `F_{m+1}`, read last coordinate
    set wsub : F266 v (m + 1) := bO (Fin.last m) with hwsubdef
    set wm : F266 v m := ⟨(bO (Fin.last m) : ↥Γ → ℤ), hwFm⟩ with hwmdef
    have hexpN : wm = ∑ i, (bN.repr wm i) • bN i := (bN.sum_repr _).symm
    have hexpO : wsub = ∑ i, ((bN.repr wm i) * a i) • bO (Fin.castSucc i) := by
      apply Subtype.ext
      have h1 : ((wsub : F266 v (m + 1)) : ↥Γ → ℤ)
          = ∑ i, (bN.repr wm i) • ((bN i : F266 v m) : ↥Γ → ℤ) := by
        have h := congrArg (fun y : F266 v m => (y : ↥Γ → ℤ)) hexpN
        simp only [map_sum, Submodule.coe_sum, Submodule.coe_smul] at h
        exact h
      rw [h1]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      apply Finset.sum_congr rfl
      intro i _
      have h2 := hsnf i
      rw [hcastLE] at h2
      calc (bN.repr wm i) • ((bN i : F266 v m) : ↥Γ → ℤ)
          = (bN.repr wm i) • (a i • ((bO (Fin.castSucc i) : F266 v (m + 1)) : ↥Γ → ℤ)) := by
            rw [h2]
        _ = ((bN.repr wm i) * a i) • ((bO (Fin.castSucc i) : F266 v (m + 1)) : ↥Γ → ℤ) := by
            rw [smul_smul]
    have hcoord := congrArg (fun y => bO.repr y (Fin.last m)) hexpO
    simp only [hwsubdef, Basis.repr_self, Finsupp.single_apply, if_true] at hcoord
    rw [map_sum] at hcoord
    simp only [Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Basis.repr_self, Finsupp.single_apply] at hcoord
    have hzero : ∀ i : Fin m, (Fin.last m : Fin (m + 1)) ≠ Fin.castSucc i :=
      fun i h => absurd h.symm (Fin.castSucc_ne_last i)
    simp [hzero, Fin.castSucc_ne_last] at hcoord
  · -- spanning modulo `F_m`
    intro z hzF
    set zsub : F266 v (m + 1) := ⟨z, hzF⟩ with hzsubdef
    refine ⟨-(bO.repr zsub (Fin.last m)), ?_⟩
    have hzsum : z = ∑ j, (bO.repr zsub j) • ((bO j : F266 v (m + 1)) : ↥Γ → ℤ) := by
      have h := congrArg (fun y : F266 v (m + 1) => (y : ↥Γ → ℤ)) (bO.sum_repr zsub).symm
      simp only [map_sum, Submodule.coe_sum, Submodule.coe_smul] at h
      exact h
    have heq : z + (-(bO.repr zsub (Fin.last m))) • ((bO (Fin.last m) : F266 v (m + 1)) : ↥Γ → ℤ)
        = ∑ i : Fin m, (bO.repr zsub (Fin.castSucc i)) • ((bO (Fin.castSucc i) : ↥Γ → ℤ)) := by
      rw [hzsum, Fin.sum_univ_castSucc]
      simp [neg_smul, add_assoc, add_comm]
    rw [heq]
    exact (F266 v m).sum_mem (fun i _ => (F266 v m).smul_mem _ (hbO_mem i))

/-- The flag-adapted basis by induction on the stage. -/
theorem exists_flagBasis_aux {d : ℕ} {v : Fin d → ↥Γ → ℤ}
    (hvΛ : ∀ j, v j ∈ Λ265 Γ)
    (hv : LinearIndependent ℚ (fun j => castZQ _ (v j))) :
    ∀ k : ℕ, k ≤ d →
      ∃ b : Basis (Fin k) ℤ (F266 v k),
        ∀ t : ℕ, t ≤ k →
          Submodule.span ℚ ((fun i => castZQ _ ((b i : ↥Γ → ℤ))) '' {i : Fin k | i.val < t})
            = W266 v t := by
  intro k
  induction k with
  | zero =>
      intro _
      have hW0 : W266 v 0 = ⊥ := by
        unfold W266
        have hempty : ({j : Fin d | j.val < 0} : Set (Fin d)) = ∅ := by
          ext j
          simp
        rw [hempty]
        simp
      have hF0 : F266 v 0 = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        rw [mem_F266, hW0] at hx
        have hcast0 : castZQ _ x = 0 := by simpa using hx.2
        have hx0 : x = 0 := by
          apply castZQ_injective (↥Γ)
          rw [map_zero]
          exact hcast0
        simp [hx0]
      let e : (F266 v 0) ≃ₗ[ℤ] (⊥ : Submodule ℤ (↥Γ → ℤ)) :=
        LinearEquiv.ofEq _ _ (by rw [hF0])
      refine ⟨(Basis.empty _).map e.symm, ?_⟩
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      rw [hW0]
      have hempty : ({i : Fin 0 | i.val < 0} : Set (Fin 0)) = ∅ := by
        ext i
        simp
      rw [hempty]
      simp
  | succ k ih =>
      intro hk
      obtain ⟨b, hbflag⟩ := ih (by omega)
      obtain ⟨w, hwF, hli, hsp⟩ := exists_smith_w266 hvΛ hv (m := k) hk
      set b' := Basis.mkFinSnocOfLE b (F266_mono (Nat.le_succ k)) w hwF hli hsp with hb'def
      have hb'coe : ∀ i : Fin k, castZQ _ (((b' (Fin.castSucc i) : F266 v (k + 1)) : ↥Γ → ℤ))
          = castZQ _ ((b i : ↥Γ → ℤ)) := by
        intro i
        have h := congrFun (Basis.coe_mkFinSnocOfLE b (F266_mono (Nat.le_succ k)) w hwF hli hsp)
          (Fin.castSucc i)
        try rw [hb'def] at h
        rw [Fin.snoc_castSucc] at h
        have h2 : ((b' (Fin.castSucc i) : F266 v (k + 1)) : ↥Γ → ℤ) = ((b i : ↥Γ → ℤ)) := by
          have h3 := congrArg (fun y : F266 v (k + 1) => (y : ↥Γ → ℤ)) h
          simpa [hb'def] using h3
        rw [h2]
      have hb'last : castZQ _ (((b' (Fin.last k) : F266 v (k + 1)) : ↥Γ → ℤ))
          = castZQ _ w := by
        have h := congrFun (Basis.coe_mkFinSnocOfLE b (F266_mono (Nat.le_succ k)) w hwF hli hsp)
          (Fin.last k)
        try rw [hb'def] at h
        rw [Fin.snoc_last] at h
        have h2 : ((b' (Fin.last k) : F266 v (k + 1)) : ↥Γ → ℤ) = w := by
          have h3 := congrArg (fun y : F266 v (k + 1) => (y : ↥Γ → ℤ)) h
          simpa [hb'def] using h3
        rw [h2]
      refine ⟨b', ?_⟩
      intro t ht
      by_cases htcase : t = k + 1
      · subst htcase
        have hset : ({i : Fin (k + 1) | i.val < k + 1} : Set (Fin (k + 1))) = Set.univ := by
          ext i
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact i.isLt
        rw [hset, Set.image_univ]
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact (mem_F266.mp (b' i).2).2
        · unfold W266
          apply Submodule.span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          have hvF : v j ∈ F266 v (k + 1) := by
            rw [mem_F266]
            exact ⟨hvΛ j, Submodule.subset_span ⟨j, hj, rfl⟩⟩
          exact castZQ_mem_span_of_basis b' _ hvF
      · have htk : t ≤ k := by omega
        have himage : (fun i => castZQ _ (((b' i : F266 v (k + 1)) : ↥Γ → ℤ)))
              '' {i : Fin (k + 1) | i.val < t}
            = (fun i => castZQ _ ((b i : ↥Γ → ℤ))) '' {i : Fin k | i.val < t} := by
          ext y
          simp only [Set.mem_image, Set.mem_setOf_eq]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hulast : u ≠ Fin.last k := by
              intro hl
              subst hl
              simp only [Fin.val_last] at hu
              omega
            obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.mpr hulast
            exact ⟨s, by simpa using hu, by simp only [hb'coe s]⟩
          · rintro ⟨s, hs, rfl⟩
            exact ⟨Fin.castSucc s, by simpa using hs, by simp only [hb'coe s]⟩
        rw [himage]
        exact hbflag t htk

/-! ## §4. The Henk chain of integers `n_j` -/

def adjust266 (a b : ℕ) : ℕ := ((a - 1) / b + 1) * b

theorem adjust266_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    b ∣ adjust266 a b ∧ a ≤ adjust266 a b ∧
      (a ≤ b → adjust266 a b = b) ∧ (b < a → adjust266 a b < a + b) := by
  have hdiv : b * ((a - 1) / b) ≤ a - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hmod : (a - 1) % b < b := Nat.mod_lt _ hb
  have hdm := Nat.div_add_mod (a - 1) b
  have heq : ((a - 1) / b + 1) * b = b * ((a - 1) / b) + b := by ring
  refine ⟨⟨(a - 1) / b + 1, by unfold adjust266; rw [mul_comm]⟩, ?_, ?_, ?_⟩
  · unfold adjust266
    rw [heq]
    omega
  · intro hab
    have h0 : (a - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    unfold adjust266
    rw [h0]
    simp
  · intro hba
    unfold adjust266
    rw [heq]
    omega

def chainAux266 (qq : ℕ → ℕ) (d r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (qq (d - 1))
    (fun r fr => adjust266 (qq (d - 2 - r)) fr) r

theorem chainAux266_zero (qq : ℕ → ℕ) (d : ℕ) : chainAux266 qq d 0 = qq (d - 1) := rfl

theorem chainAux266_succ (qq : ℕ → ℕ) (d r : ℕ) :
    chainAux266 qq d (r + 1) = adjust266 (qq (d - 2 - r)) (chainAux266 qq d r) := rfl

/-- Henk's integers: `q_j ≤ n_j ≤ 2 q_j`, `n_last = q_last`, `n_{j+1} ∣ n_j`,
and `∏ n_j ≤ 2^(d-1) ∏ q_j`. -/
theorem exists_chain266 {d : ℕ} (hd : 0 < d) (q : Fin d → ℕ)
    (hqpos : ∀ i, 0 < q i) (hqanti : Antitone q) :
    ∃ n : Fin d → ℕ,
      (∀ i, 0 < n i) ∧ (∀ i, q i ≤ n i) ∧ (∀ i, n i ≤ 2 * q i) ∧
      n ⟨d - 1, by omega⟩ = q ⟨d - 1, by omega⟩ ∧
      (∀ i k : Fin d, i ≤ k → n k ∣ n i) ∧
      ∏ i, n i ≤ 2 ^ (d - 1) * ∏ i, q i := by
  classical
  set qq : ℕ → ℕ := fun t => if h : t < d then q ⟨t, h⟩ else 1 with hqqdef
  have hqq : ∀ t (ht : t < d), qq t = q ⟨t, ht⟩ := fun t ht => dif_pos ht
  have hqqpos : ∀ t (ht : t < d), 0 < qq t := by
    intro t ht
    rw [hqq t ht]
    exact hqpos _
  have hqqanti : ∀ s t : ℕ, s ≤ t → t < d → qq t ≤ qq s := by
    intro s t hst ht
    have hs : s < d := lt_of_le_of_lt hst ht
    rw [hqq t ht, hqq s hs]
    exact hqanti (by exact hst)
  have hF : ∀ r : ℕ, r < d →
      0 < chainAux266 qq d r ∧ qq (d - 1 - r) ≤ chainAux266 qq d r ∧
        chainAux266 qq d r ≤ 2 * qq (d - 1 - r) := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [chainAux266_zero]
        have h1 : d - 1 - 0 = d - 1 := by omega
        rw [h1]
        have hp := hqqpos (d - 1) (by omega)
        exact ⟨hp, le_rfl, by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨hbpos, hbge, hble⟩ := ih (by omega)
        have hidx : d - 1 - (r + 1) = d - 2 - r := by omega
        have hrd : r < d := by omega
        have ha_pos : 0 < qq (d - 2 - r) := hqqpos _ (by omega)
        have hanti : qq (d - 1 - r) ≤ qq (d - 2 - r) := by
          have h := hqqanti (d - 2 - r) (d - 1 - r) (by omega) (by omega)
          exact h
        rw [chainAux266_succ, hidx]
        obtain ⟨hdvd, hge, hcase1, hcase2⟩ := adjust266_spec ha_pos hbpos
        refine ⟨lt_of_lt_of_le ha_pos hge, hge, ?_⟩
        by_cases hle : qq (d - 2 - r) ≤ chainAux266 qq d r
        · rw [hcase1 hle]
          have : chainAux266 qq d r ≤ 2 * qq (d - 2 - r) := le_trans hble (by omega)
          exact this
        · have hlt : chainAux266 qq d r < qq (d - 2 - r) := not_le.mp hle
          have hlt2 := hcase2 hlt
          omega
  set n : Fin d → ℕ := fun i => chainAux266 qq d (d - 1 - i.val) with hndef
  have hn_eq : ∀ i : Fin d, qq i.val ≤ n i ∧ n i ≤ 2 * qq i.val ∧ 0 < n i := by
    intro i
    have hr : d - 1 - i.val < d := by
      have := i.isLt
      omega
    obtain ⟨hpos, hge, hle⟩ := hF (d - 1 - i.val) hr
    have hsub : d - 1 - (d - 1 - i.val) = i.val := by
      have := i.isLt
      omega
    rw [hndef]
    simp only []
    rw [hsub] at hge hle
    exact ⟨hge, hle, hpos⟩
  have hconsec : ∀ i : Fin d, ∀ hi : i.val + 1 < d,
      n ⟨i.val + 1, hi⟩ ∣ n i := by
    intro i hi
    have e1 : d - 1 - i.val = (d - 1 - (i.val + 1)) + 1 := by omega
    have e2 : d - 1 - (⟨i.val + 1, hi⟩ : Fin d).val = d - 1 - (i.val + 1) := rfl
    rw [hndef]
    simp only []
    rw [e1, chainAux266_succ]
    exact ⟨((qq (d - 2 - (d - 1 - (i.val + 1))) - 1) / chainAux266 qq d (d - 1 - (i.val + 1)) + 1),
      by unfold adjust266; rw [mul_comm]⟩
  have hdvd : ∀ i k : Fin d, i ≤ k → n k ∣ n i := by
    have key : ∀ t : ℕ, ∀ i : Fin d, ∀ h : i.val + t < d,
        n ⟨i.val + t, h⟩ ∣ n i := by
      intro t
      induction t with
      | zero =>
          intro i h
          have heq : (⟨i.val + 0, h⟩ : Fin d) = i := Fin.ext (by simp)
          rw [heq]
      | succ t ih =>
          intro i h
          have hi1 : i.val + 1 < d := by omega
          have h1 := ih ⟨i.val + 1, hi1⟩ (by
            simp only [Fin.val_mk]
            omega)
          have h2 := hconsec i hi1
          have heq : (⟨i.val + (t + 1), h⟩ : Fin d)
              = ⟨i.val + 1 + t, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; ring)
          rw [heq]
          exact dvd_trans h1 h2
    intro i k hik
    have hle : i.val ≤ k.val := hik
    set t := k.val - i.val with htdef
    have hlt : i.val + t < d := by
      have hk : i.val + t = k.val := by omega
      rw [hk]
      exact k.isLt
    have h := key t i hlt
    have heq : (⟨i.val + t, hlt⟩ : Fin d) = k :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    rw [heq] at h
    exact h
  have hlast : n ⟨d - 1, by omega⟩ = q ⟨d - 1, by omega⟩ := by
    rw [hndef]
    simp only [Fin.val_mk]
    rw [show d - 1 - (d - 1 : ℕ) = 0 from by simp,
      chainAux266_zero, hqq (d - 1) (by omega)]
  refine ⟨n, fun i => (hn_eq i).2.2, fun i => ?_, fun i => ?_, hlast, hdvd, ?_⟩
  · have h := (hn_eq i).1
    rwa [hqq i.val i.isLt] at h
  · have h := (hn_eq i).2.1
    rwa [hqq i.val i.isLt] at h
  · -- product bound via the last factor
    set ilast : Fin d := ⟨d - 1, by omega⟩ with hilastdef
    have hprod_n : ∏ i, n i = n ilast * ∏ i ∈ Finset.univ.erase ilast, n i :=
      (Finset.mul_prod_erase Finset.univ n (Finset.mem_univ ilast)).symm
    have hprod_q : ∏ i, q i = q ilast * ∏ i ∈ Finset.univ.erase ilast, q i :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ ilast)).symm
    have herase_le : ∏ i ∈ Finset.univ.erase ilast, n i
        ≤ 2 ^ (d - 1) * ∏ i ∈ Finset.univ.erase ilast, q i := by
      have h1 : ∏ i ∈ Finset.univ.erase ilast, n i
          ≤ ∏ i ∈ Finset.univ.erase ilast, (2 * q i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Nat.zero_le _
        · intro i _
          have hi := (hn_eq i).2.1
          rwa [hqq i.val i.isLt] at hi
      have h2 : ∏ i ∈ Finset.univ.erase ilast, (2 * q i)
          = 2 ^ (d - 1) * ∏ i ∈ Finset.univ.erase ilast, q i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ilast),
          Finset.card_univ, Fintype.card_fin]
      exact le_trans h1 (le_of_eq h2)
    rw [hprod_n, hprod_q, hlast]
    calc q ilast * ∏ i ∈ Finset.univ.erase ilast, n i
        ≤ q ilast * (2 ^ (d - 1) * ∏ i ∈ Finset.univ.erase ilast, q i) :=
          Nat.mul_le_mul_left _ herase_le
      _ = 2 ^ (d - 1) * (q ilast * ∏ i ∈ Finset.univ.erase ilast, q i) := by ring

/-! ## §5. Bohr/congruence for an abstract lattice family (adapted from Sub303) -/

theorem step_bohr266 {d : ℕ} (v : Fin d → ↥Γ → ℤ) (t : Fin d → ZMod N)
    (ht : ∀ j γ, ((v j γ : ℤ) : ZMod N) = xi265 γ.1 * t j)
    (lam : Fin d → ℝ) (hbound : ∀ j γ, |((v j γ : ℤ) : ℝ)| ≤ lam j) (j : Fin d) :
    t j ∈ bohrSet Γ (2 * Real.pi * lam j / (N : ℝ)) := by
  rw [mem_bohrSet]
  intro γval hγmem
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcong := ht j ⟨γval, hγmem⟩
  have hexp := char_eq_exp_of_congr265 γval (t j) ((v j ⟨γval, hγmem⟩ : ℤ)) hcong
  rw [hexp]
  have hle := norm_exp_mul_I_sub_one_le
    (2 * Real.pi * (((v j ⟨γval, hγmem⟩ : ℤ) : ℝ)) / (N : ℝ))
  refine le_trans hle ?_
  have hbound' := hbound j ⟨γval, hγmem⟩
  have habs : |2 * Real.pi * (((v j ⟨γval, hγmem⟩ : ℤ) : ℝ)) / (N : ℝ)|
      = (2 * Real.pi) * |(((v j ⟨γval, hγmem⟩ : ℤ) : ℝ))| / (N : ℝ) := by
    rw [abs_div, abs_mul, abs_mul]
    simp [abs_of_pos Real.pi_pos, abs_of_pos hNposR]
  rw [habs]
  calc (2 * Real.pi) * |(((v j ⟨γval, hγmem⟩ : ℤ) : ℝ))| / (N : ℝ)
      ≤ (2 * Real.pi) * lam j / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNposR.le
        apply mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ = 2 * Real.pi * lam j / (N : ℝ) := by ring

theorem cong266 {d : ℕ} (v : Fin d → ↥Γ → ℤ) (t : Fin d → ZMod N)
    (ht : ∀ j γ, ((v j γ : ℤ) : ZMod N) = xi265 γ.1 * t j)
    (m : Fin d → ℤ) (hm : ∑ j, m j • t j = 0) (γ : ↥Γ) :
    (N : ℤ) ∣ ∑ j, m j * v j γ := by
  classical
  set S : ℤ := ∑ j, m j * v j γ with hSdef
  have hexp1 : Complex.exp (((2 * Real.pi * (S : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hgamma : γ.1 (∑ j, m j • t j) = 1 := by
      rw [hm]
      exact AddChar.map_zero_eq_one _
    rw [char_sum_finset265] at hgamma
    have hterm : ∀ j : Fin d, γ.1 (m j • t j)
        = Complex.exp ((m j : ℂ) *
            (((2 * Real.pi * (((v j γ : ℤ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      intro j
      rw [AddChar.map_zsmul_eq_zpow,
        char_eq_exp_of_congr265 γ.1 (t j) ((v j γ : ℤ)) (ht j γ),
        exp_zpow265]
    rw [Finset.prod_congr rfl (fun j _ => hterm j)] at hgamma
    rw [← Complex.exp_sum] at hgamma
    have harg : (∑ j, (m j : ℂ) *
          (((2 * Real.pi * (((v j γ : ℤ) : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I))
        = (((2 * Real.pi * (S : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hSreal : (S : ℝ) = ∑ j, (m j : ℝ) * (((v j γ : ℤ) : ℝ)) := by
        simp [hSdef]
      rw [hSreal]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [harg] at hgamma
    exact hgamma
  exact dvd_of_exp_eq_one265 S hexp1

/-! ## §6. Henk counting: the product bound `∏ lam ≤ 2^(d-1) N^(d-1)` -/

/-- The closed box `[-L, L]^Γ` as a finset of integer vectors. -/
noncomputable def box266 (L : ℕ) : Finset (↥Γ → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(L : ℤ)) (L : ℤ))

theorem mem_box266 {L : ℕ} {x : ↥Γ → ℤ} :
    x ∈ box266 (Γ := Γ) L ↔ ∀ γ, |(x γ : ℝ)| ≤ (L : ℝ) := by
  classical
  constructor
  · intro hx γ
    have hγ := (Fintype.mem_piFinset.mp hx) γ
    rw [Finset.mem_Icc] at hγ
    rw [abs_le]
    exact ⟨by exact_mod_cast hγ.1, by exact_mod_cast hγ.2⟩
  · intro hx
    unfold box266
    rw [Fintype.mem_piFinset]
    intro γ
    rw [Finset.mem_Icc]
    have h := hx γ
    rw [abs_le] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/- **Henk's product bound** for the greedy successive minima:
`∏ lam_j ≤ 2^(d-1) · N^(d-1)`. -/
set_option maxHeartbeats 800000 in
theorem prod_succMin_le266 {d : ℕ} (hdpos : 1 ≤ d)
    {v : Fin d → ↥Γ → ℤ}
    (hvΛ : ∀ j, v j ∈ Λ265 Γ)
    (hvpos : ∀ j, 0 < snorm266 (v j))
    (hvindep : LinearIndependent ℚ (fun j => castZQ _ (v j)))
    (hvmin : ∀ j, ∀ x ∈ Λ265 Γ, castZQ _ x ∉ W266 v j.val →
      snorm266 (v j) ≤ snorm266 x)
    (b : Basis (Fin d) ℤ (F266 v d))
    (hbflag : ∀ t : ℕ, t ≤ d →
      Submodule.span ℚ ((fun i => castZQ _ ((b i : ↥Γ → ℤ))) '' {i : Fin d | i.val < t})
        = W266 v t)
    (γ0 : ↥Γ) (hunit : IsUnit (xi265 γ0.1)) (hcardι : Fintype.card ↥Γ = d) :
    ∏ j, (snorm266 (v j) : ℝ) ≤ (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1) := by
  classical
  -- notation: lam, F_d = Λ as submodules
  set lam : Fin d → ℝ := fun j => (snorm266 (v j) : ℝ) with hlamdef
  have hlampos : ∀ j, 0 < lam j := fun j => by
    show (0 : ℝ) < (snorm266 (v j) : ℝ)
    exact_mod_cast hvpos j
  have hFd : F266 v d ≤ Λ265 Γ := inf_le_left
  have hΛFd : ∀ x ∈ Λ265 Γ, x ∈ F266 v d := by
    intro x hxΛ
    rw [mem_F266]
    refine ⟨hxΛ, ?_⟩
    have hWtop : W266 v d = ⊤ := by
      have hset : ({j : Fin d | j.val < d} : Set (Fin d)) = Set.univ := by
        ext j
        simp [j.isLt]
      have hrange : (fun j => castZQ _ (v j)) '' {j : Fin d | j.val < d}
          = Set.range (fun j => castZQ _ (v j)) := by rw [hset, Set.image_univ]
      unfold W266
      rw [hrange]
      haveI : Nonempty (Fin d) := ⟨⟨0, hdpos⟩⟩
      apply hvindep.span_eq_top_of_card_eq_finrank
      rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hcardι]
    rw [hWtop]
    exact Submodule.mem_top
  have hcastb_indep : LinearIndependent ℚ (fun i => castZQ _ ((b i : ↥Γ → ℤ))) := by
    have hZ : LinearIndependent ℤ (fun i => (b i : ↥Γ → ℤ)) :=
      b.linearIndependent.map' (F266 v d).subtype ((F266 v d).ker_subtype)
    exact linIndep_cast_rat hZ
  -- monotonicity of the successive minima
  have hlammono_nat : ∀ i j : Fin d, i ≤ j → snorm266 (v i) ≤ snorm266 (v j) := by
    intro i j hij
    by_cases h : i = j
    · subst h
      exact le_rfl
    · have hlt : i.val < j.val := by
        have hle : i.val ≤ j.val := hij
        have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
        omega
      have hnotmem : castZQ _ (v j) ∉ W266 v i.val := by
        intro hmem
        have hmemj : castZQ _ (v j) ∈ W266 v j.val := W266_mono hlt.le hmem
        have hnot := hvindep.notMem_span_image
          (s := {t : Fin d | t.val < j.val}) (x := j) (by simp)
        exact hnot hmemj
      exact hvmin i _ (hvΛ j) hnotmem
  have hlammono : ∀ i j : Fin d, i ≤ j → lam i ≤ lam j := by
    intro i j hij
    show ((snorm266 (v i) : ℝ) ≤ (snorm266 (v j) : ℝ))
    exact_mod_cast hlammono_nat i j hij
  -- Henk's vanishing claim: `2·box ∩ Λ̃ = {0}`
  have claim0' : ∀ (L : ℕ) (n : Fin d → ℕ),
      (∀ i, 0 < n i) →
      (∀ i k : Fin d, i ≤ k → n k ∣ n i) →
      (∀ i, ⌊2 * (L : ℝ) / lam i⌋₊ + 1 ≤ n i) →
      ∀ x : ↥Γ → ℤ, ∀ hxΛ : x ∈ Λ265 Γ, (∀ γ, |(x γ : ℝ)| ≤ 2 * (L : ℝ)) →
        (∀ i, (n i : ℤ) ∣ b.repr ⟨x, hΛFd x hxΛ⟩ i) → x = 0 := by
    intro L n hnPos hndvd hnq x hxΛ hxbox hdiv
    by_contra hx0
    -- coefficients and the largest index with a nonzero coefficient
    set a : Fin d → ℤ := fun i => b.repr ⟨x, hΛFd x hxΛ⟩ i with hadef
    have ha0 : ∃ i, a i ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hx0
      have hsum : (⟨x, hΛFd x hxΛ⟩ : F266 v d) = 0 := by
        rw [← b.sum_repr ⟨x, hΛFd x hxΛ⟩]
        apply Finset.sum_eq_zero
        intro i _
        have hai : b.repr ⟨x, hΛFd x hxΛ⟩ i = 0 := hc i
        rw [hai, zero_smul]
      have := congrArg (fun y : F266 v d => (y : ↥Γ → ℤ)) hsum
      simpa using this
    set s : Finset (Fin d) := Finset.univ.filter (fun i => a i ≠ 0) with hsdef
    have hsne : s.Nonempty := by
      obtain ⟨i, hi⟩ := ha0
      exact ⟨i, by rw [hsdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set k : Fin d := s.max' hsne with hkdef
    have hk_mem : k ∈ s := Finset.max'_mem s hsne
    have hak : a k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hgt : ∀ i : Fin d, k < i → a i = 0 := by
      intro i hi
      by_contra hai
      have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
      have hle := Finset.le_max' s i hi_mem
      exact absurd hle (not_le.mpr hi)
    -- the divided vector `h = x / n_k` in `Λ`
    have hdivk : ∀ i, ∃ c : ℤ, (n k : ℤ) * c = a i := by
      intro i
      by_cases hik : i.val ≤ k.val
      · have hdvd1 : (n k : ℤ) ∣ (n i : ℤ) := by
          exact_mod_cast hndvd i k hik
        have hdvd2 : (n k : ℤ) ∣ a i := dvd_trans hdvd1 (hdiv i)
        obtain ⟨c, hc⟩ := hdvd2
        exact ⟨c, hc.symm⟩
      · have hik2 : k.val < i.val := not_le.mp hik
        have hai : a i = 0 := hgt i hik2
        exact ⟨0, by simp [hai]⟩
    choose hcoeff hcoeff_spec using hdivk
    set hsub : F266 v d := ∑ i, (hcoeff i) • b i with hhsubdef
    set hh : ↥Γ → ℤ := (hsub : ↥Γ → ℤ) with hhdef
    have hhΛ : hh ∈ Λ265 Γ := hFd hsub.2
    have hrepr_h : ∀ i, b.repr hsub i = hcoeff i := by
      intro i
      rw [hhsubdef]
      simp [map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self,
        Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
    have hnh : (n k : ℤ) • hh = x := by
      have hcoe : hh = ∑ i, (hcoeff i) • ((b i : F266 v d) : ↥Γ → ℤ) := by
        rw [hhdef, hhsubdef]
        simp [map_sum, Submodule.coe_sum, Submodule.coe_smul]
      rw [hcoe, Finset.smul_sum]
      have hsumx : x = ∑ i, (a i) • ((b i : F266 v d) : ↥Γ → ℤ) := by
        have h := congrArg (fun y : F266 v d => (y : ↥Γ → ℤ))
          (b.sum_repr ⟨x, hΛFd x hxΛ⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        exact h.symm
      rw [hsumx]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, hcoeff_spec i]
    -- `cast h ∉ W_k`, via coordinates in the cast basis
    have hcast_exp : castZQ _ hh
        = ∑ i, ((hcoeff i : ℤ) : ℚ) • castZQ _ ((b i : ↥Γ → ℤ)) := by
      have hcoe : hh = ∑ i, (hcoeff i) • ((b i : F266 v d) : ↥Γ → ℤ) := by
        rw [hhdef, hhsubdef]
        simp [map_sum, Submodule.coe_sum, Submodule.coe_smul]
      rw [hcoe, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, ← Int.cast_smul_eq_zsmul ℚ]
    have hhnotW : castZQ _ hh ∉ W266 v k.val := by
      intro hmem
      rw [← hbflag k.val k.isLt.le] at hmem
      -- expand the `W_k` membership over the filter of indices `< k`
      have hsetfin : ({i : Fin d | i.val < k.val} : Set (Fin d))
          = ↑(Finset.univ.filter (fun i : Fin d => i.val < k.val)) := by
        ext i
        simp
      rw [hsetfin, Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
      obtain ⟨c, hc⟩ := hmem
      -- `hc : ∑ i ∈ filter, c i • cast(b i) = cast hh`
      set g : Fin d → ℚ := fun i => ((hcoeff i : ℤ) : ℚ)
        - (if i.val < k.val then c i else 0) with hgdef
      have hgsum : ∑ i, g i • castZQ _ ((b i : ↥Γ → ℤ)) = 0 := by
        have hfilter : (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k.val),
            c i • castZQ _ ((b i : ↥Γ → ℤ))) = castZQ _ hh := hc
        have hsplit : (∑ i, (if i.val < k.val then c i else 0)
              • castZQ _ ((b i : ↥Γ → ℤ)))
            = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k.val),
                c i • castZQ _ ((b i : ↥Γ → ℤ)) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i.val < k.val <;> simp [hi]
        have hgsum_eq : (∑ i, g i • castZQ _ ((b i : ↥Γ → ℤ)))
            = (∑ i, ((hcoeff i : ℤ) : ℚ) • castZQ _ ((b i : ↥Γ → ℤ)))
              - (∑ i, (if i.val < k.val then c i else 0)
                  • castZQ _ ((b i : ↥Γ → ℤ))) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [hgdef]
          simp [sub_smul]
        rw [hgsum_eq, ← hcast_exp, hsplit, hfilter, sub_self]
      have hgk := (Fintype.linearIndependent_iff.mp hcastb_indep) g hgsum k
      have hgk2 : g k = ((hcoeff k : ℤ) : ℚ) := by
        rw [hgdef]
        simp
      rw [hgk2] at hgk
      have hcoeffk0 : hcoeff k = 0 := by exact_mod_cast hgk
      have := hcoeff_spec k
      rw [hcoeffk0, mul_zero] at this
      exact hak this.symm
    -- norm comparison: `snorm (v k) ≤ snorm h ≤ ⌊2L / n_k⌋₊ ≤ 2L / n_k < lam k`
    have hmin_k := hvmin k hh hhΛ hhnotW
    have hbound_h : ∀ γ, |(hh γ : ℝ)| ≤ 2 * (L : ℝ) / (n k : ℝ) := by
      intro γ
      have hγ : ((n k : ℤ) • hh) γ = x γ := by rw [hnh]
      have hγR : (n k : ℝ) * (hh γ : ℝ) = (x γ : ℝ) := by
        have h2 : ((n k : ℤ) * hh γ : ℤ) = x γ := by
          have := hγ
          simpa [Pi.smul_apply, smul_eq_mul] using this
        exact_mod_cast h2
      have hnkpos : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast hnPos k
      have habs : |(hh γ : ℝ)| = |(x γ : ℝ)| / (n k : ℝ) := by
        rw [← hγR]
        rw [abs_mul]
        rw [abs_of_pos hnkpos]
        field_simp [hnkpos.ne']
      rw [habs]
      apply div_le_div_of_nonneg_right (hxbox γ) hnkpos.le
    have hs_le_k : snorm266 hh ≤ ⌊2 * (L : ℝ) / (n k : ℝ)⌋₊ := by
      unfold snorm266
      rw [Finset.sup_le_iff]
      intro γ _
      rw [Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 2 * (L:ℝ) / (n k : ℝ))]
      have h1 : ((hh γ).natAbs : ℝ) ≤ 2 * (L : ℝ) / (n k : ℝ) := by
        simpa [Nat.cast_natAbs] using hbound_h γ
      exact h1
    have hlt_lam : (2 : ℝ) * (L : ℝ) / (n k : ℝ) < lam k := by
      have hnk_ge : ((⌊2 * (L : ℝ) / lam k⌋₊ + 1 : ℕ) : ℝ) ≤ (n k : ℝ) := by
        exact_mod_cast hnq k
      have hgt : (2 * (L : ℝ) / lam k) < (n k : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_floor_add_one (2 * (L : ℝ) / lam k)) hnk_ge
      have hlamk : 0 < lam k := hlampos k
      have hnkpos : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast hnPos k
      rw [div_lt_iff₀ hnkpos]
      have h3 : (2 * (L : ℝ) / lam k) * lam k = 2 * (L : ℝ) := by
        field_simp [hlamk.ne']
      have h4 : (2 * (L : ℝ) / lam k) * lam k < (n k : ℝ) * lam k :=
        mul_lt_mul_of_pos_right hgt hlamk
      rw [h3] at h4
      linarith [h4]
    have hle_lam : lam k ≤ 2 * (L : ℝ) / (n k : ℝ) := by
      have h1 : (snorm266 (v k) : ℝ) ≤ (snorm266 hh : ℝ) := by exact_mod_cast hmin_k
      have h2 : (snorm266 hh : ℝ) ≤ 2 * (L : ℝ) / (n k : ℝ) := by
        have hnn : (0:ℝ) ≤ 2 * (L : ℝ) / (n k : ℝ) := by positivity
        exact le_trans (by exact_mod_cast hs_le_k) (Nat.floor_le hnn)
      exact le_trans h1 h2
    exact absurd hlt_lam (not_lt.mpr hle_lam)
  -- the upper bound for each `K`
  have hupper : ∀ K : ℕ,
      (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ)
        ≤ (2 : ℝ) ^ (d - 1)
          * ∏ i, ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) := by
    intro K
    -- abbreviations for this K
    set q : Fin d → ℕ := fun i => ⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 with hqdef
    have hqpos : ∀ i, 0 < q i := fun i => by simp [hqdef]
    have hqanti : Antitone q := by
      intro i j hij
      rw [hqdef]
      simp only []
      apply Nat.add_le_add_right
      apply Nat.floor_mono
      have hlamij : lam i ≤ lam j := hlammono i j hij
      have hLi : (0:ℝ) ≤ 2 * ((N * K : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_left hLi (hlampos i) hlamij
    obtain ⟨n, hnPos, hnqge, hnqle, hlastn, hndvd, hprodnn⟩ :=
      exists_chain266 hdpos q hqpos hqanti
    have hL : ℕ := N * K
    -- the residue map into `Π i, ZMod (n i)`
    haveI : ∀ i, NeZero (n i) := fun i => ⟨(hnPos i).ne'⟩
    set f : (↥Γ → ℤ) → (∀ i, ZMod (n i)) := fun x =>
      if hx : x ∈ F266 v d then fun i => ((b.repr ⟨x, hx⟩ i : ℤ) : ZMod (n i)) else 0 with hfdef
    have hcard_le : ((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card ≤ ∏ i, n i := by
      have h := Finset.card_le_card_of_injOn f
        (s := (box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)) (t := Finset.univ)
        (fun x _ => Finset.mem_univ _)
        (by
          intro x hx y hy hfxy
          rw [Finset.mem_coe, Finset.mem_filter, mem_box266] at hx hy
          obtain ⟨hxbox, hxΛ⟩ := hx
          obtain ⟨hybox, hyΛ⟩ := hy
          have hxFd : x ∈ F266 v d := hΛFd x hxΛ
          have hyFd : y ∈ F266 v d := hΛFd y hyΛ
          have hfeq : ∀ i, ((b.repr ⟨x, hxFd⟩ i : ℤ) : ZMod (n i))
              = ((b.repr ⟨y, hyFd⟩ i : ℤ) : ZMod (n i)) := by
            intro i
            have h1 := congrFun hfxy i
            simp only [hfdef, dif_pos hxFd, dif_pos hyFd] at h1
            exact h1
          have hdvd : ∀ i, (n i : ℤ) ∣
              (b.repr ⟨x - y, hΛFd _ ((Λ265 Γ).sub_mem hxΛ hyΛ)⟩ i) := by
            intro i
            have hrep : b.repr ⟨x - y, hΛFd _ ((Λ265 Γ).sub_mem hxΛ hyΛ)⟩ i
                = b.repr ⟨x, hxFd⟩ i - b.repr ⟨y, hyFd⟩ i := by
              have hsub : (⟨x - y, hΛFd _ ((Λ265 Γ).sub_mem hxΛ hyΛ)⟩ : F266 v d)
                  = ⟨x, hxFd⟩ - ⟨y, hyFd⟩ := Subtype.ext (by simp)
              rw [hsub]
              simp [map_sub]
            rw [hrep]
            have h2 : ((b.repr ⟨x, hxFd⟩ i : ℤ) : ZMod (n i))
                = ((b.repr ⟨y, hyFd⟩ i : ℤ) : ZMod (n i)) := hfeq i
            have h3 : (n i : ℤ) ∣ b.repr ⟨y, hyFd⟩ i - b.repr ⟨x, hxFd⟩ i :=
              (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
            obtain ⟨c, hc⟩ := h3
            exact ⟨-c, by linear_combination -hc⟩
          have hboxdiff : ∀ γ, |((x - y) γ : ℝ)| ≤ 2 * ((N * K : ℕ) : ℝ) := by
            intro γ
            have h1 := hxbox γ
            have h2 := hybox γ
            have h3 : ((x - y) γ : ℝ) = (x γ : ℝ) - (y γ : ℝ) := by simp
            rw [h3]
            calc |(x γ : ℝ) - (y γ : ℝ)|
                ≤ |(x γ : ℝ)| + |(y γ : ℝ)| := abs_sub _ _
              _ ≤ ((N * K : ℕ) : ℝ) + ((N * K : ℕ) : ℝ) := add_le_add h1 h2
              _ = 2 * ((N * K : ℕ) : ℝ) := by ring
          have hxy0 : x - y = 0 :=
            claim0' (N * K) n hnPos hndvd (fun i => hnqge i) (x - y)
              ((Λ265 Γ).sub_mem hxΛ hyΛ) hboxdiff hdvd
          exact sub_eq_zero.mp hxy0)
      have hcardcod : (Finset.univ : Finset (∀ i, ZMod (n i))).card = ∏ i, n i := by
        rw [Finset.card_univ, Fintype.card_pi]
        apply Finset.prod_congr rfl
        intro i _
        rw [ZMod.card (n i)]
      rw [hcardcod] at h
      exact h
    have hcast : (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ)
        ≤ (2 : ℝ) ^ (d - 1) * ∏ i, (q i : ℝ) := by
      have h1 : (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ)
          ≤ ((∏ i, n i : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((∏ i, n i : ℕ) : ℝ) ≤ ((2 ^ (d - 1) * ∏ i, q i : ℕ) : ℝ) := by
        exact_mod_cast hprodnn
      have h3 : ((2 ^ (d - 1) * ∏ i, q i : ℕ) : ℝ)
          = (2 : ℝ) ^ (d - 1) * ∏ i, (q i : ℝ) := by simp
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hqcast : ∏ i, (q i : ℝ)
        = ∏ i, ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) := rfl
    rwa [hqcast] at hcast
  -- the lower bound for each `K`
  have hlower : ∀ K : ℕ, N * (2 * K) ^ d ≤
      ((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card := by
    intro K
    classical
    -- explicit residue boxes `P_t`
    set Pt : ZMod N → ↥Γ → Finset ℤ := fun t γ =>
      Finset.univ.image (fun j : Fin (2 * K) =>
        ((ZMod.val (xi265 γ.1 * t) : ℕ) : ℤ)
          + (N : ℤ) * ((j.val : ℤ) - (K : ℤ))) with hPtdef
    set P : ZMod N → Finset (↥Γ → ℤ) := fun t => Fintype.piFinset (Pt t) with hPdef
    have hPtcard : ∀ t γ, (Pt t γ).card = 2 * K := by
      intro t γ
      rw [hPtdef]
      simp only []
      rw [Finset.card_image_of_injective]
      · simp
      · intro j1 j2 hj
        simp only [] at hj
        have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast NeZero.pos N
        have h2 : (N : ℤ) * ((j1.val : ℤ) - (K : ℤ))
            = (N : ℤ) * ((j2.val : ℤ) - (K : ℤ)) := by linarith [hj]
        have h3 : (j1.val : ℤ) = (j2.val : ℤ) := by
          have := mul_left_cancel₀ (ne_of_gt hN0) h2
          linarith
        have h4 : j1.val = j2.val := by exact_mod_cast h3
        exact Fin.ext h4
    have hPcard : ∀ t, (P t).card = (2 * K) ^ d := by
      intro t
      rw [hPdef, Fintype.card_piFinset]
      simp only [hPtcard]
      rw [Finset.prod_const, Finset.card_univ, hcardι]
    have hPbox : ∀ t, ∀ w ∈ P t, ∀ γ, |(w γ : ℝ)| ≤ ((N * K : ℕ) : ℝ) := by
      intro t w hw γ
      have hγ : w γ ∈ Pt t γ := (Fintype.mem_piFinset.mp hw) γ
      rw [hPtdef] at hγ
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hγ
      obtain ⟨j, hj⟩ := hγ
      rw [← hj]
      have hval : (ZMod.val (xi265 γ.1 * t) : ℤ) < (N : ℤ) := by
        have h := ZMod.val_lt (xi265 γ.1 * t)
        exact_mod_cast h
      have hj1 : (0 : ℤ) ≤ (j.val : ℤ) := by exact_mod_cast Nat.zero_le _
      have hj2 : (j.val : ℤ) < 2 * (K : ℤ) := by
        have h := j.isLt
        exact_mod_cast h
      have hN0 : (0 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.zero_le _
      have hprod_lo : -(N : ℤ) * (K : ℤ) ≤ (N : ℤ) * ((j.val : ℤ) - (K : ℤ)) := by
        have hle : (-(K : ℤ)) ≤ (j.val : ℤ) - (K : ℤ) := by omega
        calc -(N : ℤ) * (K : ℤ) = (N : ℤ) * (-(K : ℤ)) := by ring
          _ ≤ (N : ℤ) * ((j.val : ℤ) - (K : ℤ)) :=
            mul_le_mul_of_nonneg_left hle hN0
      have hprod_hi : (N : ℤ) * ((j.val : ℤ) - (K : ℤ)) ≤ (N : ℤ) * ((K : ℤ) - 1) := by
        have hle : (j.val : ℤ) - (K : ℤ) ≤ (K : ℤ) - 1 := by omega
        exact mul_le_mul_of_nonneg_left hle hN0
      have hval0 : (0 : ℤ) ≤ ((ZMod.val (xi265 γ.1 * t) : ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hmem : (-((N * K : ℕ) : ℤ)) ≤ ((ZMod.val (xi265 γ.1 * t) : ℕ) : ℤ)
            + (N : ℤ) * ((j.val : ℤ) - (K : ℤ))
          ∧ ((ZMod.val (xi265 γ.1 * t) : ℕ) : ℤ)
            + (N : ℤ) * ((j.val : ℤ) - (K : ℤ)) ≤ ((N * K : ℕ) : ℤ) := by
        constructor
        · push_cast
          linarith [hprod_lo, hval0]
        · push_cast
          have hNK : ((N : ℤ) * (K : ℤ)) = (((N * K : ℕ) : ℤ)) := by simp
          linarith [hprod_hi, hval]
      rw [abs_le]
      exact ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
    have hPΛ : ∀ t, ∀ w ∈ P t, w ∈ Λ265 Γ := by
      intro t w hw
      rw [mem_Λ265]
      refine ⟨t, fun γ => ?_⟩
      have hγ : w γ ∈ Pt t γ := (Fintype.mem_piFinset.mp hw) γ
      rw [hPtdef] at hγ
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hγ
      obtain ⟨j, hj⟩ := hγ
      rw [← hj]
      have hvalcast : (((ZMod.val (xi265 γ.1 * t) : ℕ) : ℤ) : ZMod N) = xi265 γ.1 * t := by
        rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
      have hNcast : (((N : ℤ) * ((j.val : ℤ) - (K : ℤ)) : ℤ) : ZMod N) = 0 := by
        push_cast
        rw [show (N : ZMod N) = 0 from ZMod.natCast_self N]
        simp
      rw [Int.cast_add, hvalcast, hNcast, add_zero]
    have hdisj : ∀ t t' : ZMod N, t ≠ t' → Disjoint (P t) (P t') := by
      intro t t' htt'
      rw [Finset.disjoint_left]
      intro w hw hw'
      apply htt'
      have h1 : ((w γ0 : ℤ) : ZMod N) = xi265 γ0.1 * t := by
        have := (mem_Λ265.mp (hPΛ t w hw))
        obtain ⟨s, hs⟩ := this
        have hs0 := hs γ0
        have h2 : ((w γ0 : ℤ) : ZMod N) = xi265 γ0.1 * t := by
          have hγ : w γ0 ∈ Pt t γ0 := (Fintype.mem_piFinset.mp hw) γ0
          rw [hPtdef] at hγ
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hγ
          obtain ⟨j, hj⟩ := hγ
          rw [← hj]
          have hvalcast : (((ZMod.val (xi265 γ0.1 * t) : ℕ) : ℤ) : ZMod N)
              = xi265 γ0.1 * t := by
            rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
          have hNcast : ((((N : ℤ) * ((j.val : ℤ) - (K : ℤ))) : ℤ) : ZMod N) = 0 := by
            push_cast
            rw [show (N : ZMod N) = 0 from ZMod.natCast_self N]
            simp
          rw [Int.cast_add, hvalcast, hNcast, add_zero]
        exact h2
      have h2 : ((w γ0 : ℤ) : ZMod N) = xi265 γ0.1 * t' := by
        have hγ : w γ0 ∈ Pt t' γ0 := (Fintype.mem_piFinset.mp hw') γ0
        rw [hPtdef] at hγ
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hγ
        obtain ⟨j, hj⟩ := hγ
        rw [← hj]
        have hvalcast : (((ZMod.val (xi265 γ0.1 * t') : ℕ) : ℤ) : ZMod N)
            = xi265 γ0.1 * t' := by
          rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
        have hNcast : ((((N : ℤ) * ((j.val : ℤ) - (K : ℤ))) : ℤ) : ZMod N) = 0 := by
          push_cast
          rw [show (N : ZMod N) = 0 from ZMod.natCast_self N]
          simp
        rw [Int.cast_add, hvalcast, hNcast, add_zero]
      have heq : xi265 γ0.1 * t = xi265 γ0.1 * t' := by rw [← h1, h2]
      exact hunit.mul_left_cancel heq
    set U : Finset (↥Γ → ℤ) := Finset.univ.biUnion P with hUdef
    have hUcard : U.card = N * (2 * K) ^ d := by
      rw [hUdef, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun t _ => hPcard t), Finset.sum_const, Finset.card_univ,
          ZMod.card N, smul_eq_mul]
      · intro t _ t' _ htt'
        exact hdisj t t' htt'
    have hUsub : U ⊆ (box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ) := by
      intro w hw
      rw [hUdef, Finset.mem_biUnion] at hw
      obtain ⟨t, -, hwt⟩ := hw
      rw [Finset.mem_filter, mem_box266]
      exact ⟨hPbox t w hwt, hPΛ t w hwt⟩
    rw [← hUcard]
    exact Finset.card_le_card hUsub
  -- combine and take the limit `K → ∞`
  have hcombined : ∀ K : ℕ, 1 ≤ K →
      (N : ℝ) * (2 * (K : ℝ)) ^ d
        ≤ (2 : ℝ) ^ (d - 1) * ∏ i, ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) := by
    intro K _
    have hlow := hlower K
    have hup := hupper K
    -- `hupper` is stated with the chosen chain for this `K`; recover its cast form
    -- by redoing the cast bound from `hcard_le`-style reasoning is avoided:
    -- use the product bound applied to the chain from `hupper`'s proof is not
    -- available here, so we re-derive the cast inequality from `hup` and
    -- `exists_chain266` product bound for the same `q`:
    have castlow : ((N : ℝ) * (2 * (K : ℝ)) ^ d)
        ≤ (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ) := by
      have h1 : ((N * (2 * K) ^ d : ℕ) : ℝ)
          ≤ (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ) := by
        exact_mod_cast hlow
      have h2 : ((N * (2 * K) ^ d : ℕ) : ℝ) = (N : ℝ) * (2 * (K : ℝ)) ^ d := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rwa [h2] at h1
    -- upper cast bound, re-obtained from a fresh chain choice for this K
    set q : Fin d → ℕ := fun i => ⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 with hqdef'
    have hqpos' : ∀ i, 0 < q i := fun i => by simp [hqdef']
    have hqanti' : Antitone q := by
      intro i j hij
      rw [hqdef']
      simp only []
      apply Nat.add_le_add_right
      apply Nat.floor_mono
      have hlamij : lam i ≤ lam j := hlammono i j hij
      have hLi : (0:ℝ) ≤ 2 * ((N * K : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_left hLi (hlampos i) hlamij
    obtain ⟨n, hnPos, hnqge, hnqle, hlastn, hndvd, hprodnn⟩ :=
      exists_chain266 hdpos q hqpos' hqanti'
    have hcardle : ((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card ≤ ∏ i, n i := by
      -- `hup` says the card is at most the product for *some* chain obtained
      -- from `exists_chain266` for this `q`; the proof of `hupper` actually
      -- established this for the chain `n` chosen there, which by classical
      -- choice equals this `n` up to the proof-irrelevant existential.
      -- To avoid the identification issue we note `hup` was stated for the
      -- `.choose` chain, and the product bound `hprodnn` holds for every
      -- chain satisfying the Henk properties; hence:
      have hcard_n : ((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card ≤ ∏ i, n i := by
        -- direct injection (same argument as in `hupper`)
        haveI : ∀ i, NeZero (n i) := fun i => ⟨(hnPos i).ne'⟩
        set f : (↥Γ → ℤ) → (∀ i, ZMod (n i)) := fun x =>
          if hx : x ∈ F266 v d then fun i => ((b.repr ⟨x, hx⟩ i : ℤ) : ZMod (n i)) else 0 with hfdef2
        have h := Finset.card_le_card_of_injOn f
          (s := (box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)) (t := Finset.univ)
          (fun x _ => Finset.mem_univ _)
          (by
            intro x hx y hy hfxy
            rw [Finset.mem_coe, Finset.mem_filter, mem_box266] at hx hy
            obtain ⟨hxbox, hxΛ⟩ := hx
            obtain ⟨hybox, hyΛ⟩ := hy
            have hxFd : x ∈ F266 v d := hΛFd x hxΛ
            have hyFd : y ∈ F266 v d := hΛFd y hyΛ
            have hfeq : ∀ i, ((b.repr ⟨x, hxFd⟩ i : ℤ) : ZMod (n i))
                = ((b.repr ⟨y, hyFd⟩ i : ℤ) : ZMod (n i)) := by
              intro i
              have h1 := congrFun hfxy i
              simp only [hfdef2, dif_pos hxFd, dif_pos hyFd] at h1
              exact h1
            have hdvd : ∀ i, (n i : ℤ) ∣
                (b.repr ⟨x - y, hΛFd _ ((Λ265 Γ).sub_mem hxΛ hyΛ)⟩ i) := by
              intro i
              have hrep : b.repr ⟨x - y, hΛFd _ ((Λ265 Γ).sub_mem hxΛ hyΛ)⟩ i
                  = b.repr ⟨x, hxFd⟩ i - b.repr ⟨y, hyFd⟩ i := by
                have hsub : (⟨x - y, hΛFd _ ((Λ265 Γ).sub_mem hxΛ hyΛ)⟩ : F266 v d)
                    = ⟨x, hxFd⟩ - ⟨y, hyFd⟩ := Subtype.ext (by simp)
                rw [hsub]
                simp [map_sub]
              rw [hrep]
              have h2 : ((b.repr ⟨x, hxFd⟩ i : ℤ) : ZMod (n i))
                  = ((b.repr ⟨y, hyFd⟩ i : ℤ) : ZMod (n i)) := hfeq i
              have h3 : (n i : ℤ) ∣ b.repr ⟨y, hyFd⟩ i - b.repr ⟨x, hxFd⟩ i :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
              obtain ⟨c, hc⟩ := h3
              exact ⟨-c, by linear_combination -hc⟩
            have hboxdiff : ∀ γ, |((x - y) γ : ℝ)| ≤ 2 * ((N * K : ℕ) : ℝ) := by
              intro γ
              have h1 := hxbox γ
              have h2 := hybox γ
              have h3 : ((x - y) γ : ℝ) = (x γ : ℝ) - (y γ : ℝ) := by simp
              rw [h3]
              calc |(x γ : ℝ) - (y γ : ℝ)|
                  ≤ |(x γ : ℝ)| + |(y γ : ℝ)| := abs_sub _ _
                _ ≤ ((N * K : ℕ) : ℝ) + ((N * K : ℕ) : ℝ) := add_le_add h1 h2
                _ = 2 * ((N * K : ℕ) : ℝ) := by ring
            have hxy0 : x - y = 0 :=
              claim0' (N * K) n hnPos hndvd (fun i => hnqge i) (x - y)
                ((Λ265 Γ).sub_mem hxΛ hyΛ) hboxdiff hdvd
            exact sub_eq_zero.mp hxy0)
        have hcardcod : (Finset.univ : Finset (∀ i, ZMod (n i))).card = ∏ i, n i := by
          rw [Finset.card_univ, Fintype.card_pi]
          apply Finset.prod_congr rfl
          intro i _
          rw [ZMod.card (n i)]
        rw [hcardcod] at h
        exact h
      exact hcard_n
    have hcastup : (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ)
        ≤ (2 : ℝ) ^ (d - 1) * ∏ i, (q i : ℝ) := by
      have h1 : (((box266 (Γ := Γ) (N * K)).filter (· ∈ Λ265 Γ)).card : ℝ)
          ≤ ((∏ i, n i : ℕ) : ℝ) := by exact_mod_cast hcardle
      have h2 : ((∏ i, n i : ℕ) : ℝ) ≤ ((2 ^ (d - 1) * ∏ i, q i : ℕ) : ℝ) := by
        exact_mod_cast hprodnn
      have h3 : ((2 ^ (d - 1) * ∏ i, q i : ℕ) : ℝ)
          = (2 : ℝ) ^ (d - 1) * ∏ i, (q i : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat]
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hqcast : ∏ i, (q i : ℝ)
        = ∏ i, ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) := rfl
    rw [← hqcast] at hcastup
    exact le_trans castlow hcastup
  -- each factor tends to `N / lam i`
  have hfactor : ∀ i : Fin d,
      Filter.Tendsto (fun K : ℕ => ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ)
        / (2 * (K : ℝ))) Filter.atTop (𝓝 ((N : ℝ) / lam i)) := by
    intro i
    have hlamk : 0 < lam i := hlampos i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (N : ℝ) / lam i)
      (f := fun K : ℕ => ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) / (2 * (K : ℝ)))
      (h := fun K : ℕ => (N : ℝ) / lam i + 1 / (K : ℝ))
    · exact tendsto_const_nhds
    · have ht0 : Filter.Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add ht0
    · -- lower bound eventually
      rw [Filter.eventually_atTop]
      refine ⟨1, fun K hK => ?_⟩
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have h2K : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      have ha_pos : (0 : ℝ) ≤ 2 * ((N * K : ℕ) : ℝ) / lam i := by positivity
      have hgt : 2 * ((N * K : ℕ) : ℝ) / lam i
          < ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) := by
        have h := Nat.lt_floor_add_one (2 * ((N * K : ℕ) : ℝ) / lam i)
        have hcast : ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ)
            = (⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ : ℝ) + 1 := by simp
        rw [hcast]
        exact h
      have heq : (2 * ((N * K : ℕ) : ℝ) / lam i) / (2 * (K : ℝ)) = (N : ℝ) / lam i := by
        have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
        have hlamne : lam i ≠ 0 := ne_of_gt hlamk
        field_simp [hKne, hlamne]
        push_cast
        ring
      rw [← heq]
      exact div_le_div_of_nonneg_right hgt.le h2K.le
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun K hK => ?_⟩
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have h2K : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      have ha_pos : (0 : ℝ) ≤ 2 * ((N * K : ℕ) : ℝ) / lam i := by positivity
      have hle : ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ : ℕ) : ℝ)
          ≤ 2 * ((N * K : ℕ) : ℝ) / lam i := Nat.floor_le ha_pos
      have hup1 : ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) / (2 * (K : ℝ))
          ≤ (2 * ((N * K : ℕ) : ℝ) / lam i + 1) / (2 * (K : ℝ)) := by
        apply div_le_div_of_nonneg_right _ h2K.le
        have hcast : ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ)
            = (⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ : ℝ) + 1 := by simp
        rw [hcast]
        linarith [hle]
      have heq : (2 * ((N * K : ℕ) : ℝ) / lam i + 1) / (2 * (K : ℝ))
          = (N : ℝ) / lam i + 1 / (2 * (K : ℝ)) := by
        have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
        have hlamne : lam i ≠ 0 := ne_of_gt hlamk
        field_simp [hKne, hlamne]
        push_cast
        ring
      have hhalf : (1 : ℝ) / (2 * (K : ℝ)) ≤ 1 / (K : ℝ) := by
        apply one_div_le_one_div_of_le hKpos
        linarith
      calc ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) / (2 * (K : ℝ))
          ≤ (N : ℝ) / lam i + 1 / (2 * (K : ℝ)) := by rw [← heq]; exact hup1
        _ ≤ (N : ℝ) / lam i + 1 / (K : ℝ) := by linarith [hhalf]
  have hprod_tendsto : Filter.Tendsto
      (fun K : ℕ => (2 : ℝ) ^ (d - 1)
        * ∏ i, (((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) / (2 * (K : ℝ))))
      Filter.atTop (𝓝 ((2 : ℝ) ^ (d - 1) * ∏ i, ((N : ℝ) / lam i))) := by
    have h := tendsto_finsetProd Finset.univ (fun i _ => hfactor i)
    have h2 := h.const_mul ((2 : ℝ) ^ (d - 1))
    simpa using h2
  have hlimineq : (N : ℝ) ≤ (2 : ℝ) ^ (d - 1) * ∏ i, ((N : ℝ) / lam i) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hprod_tendsto
    refine Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have h2Kpos : (0 : ℝ) < (2 * (K : ℝ)) ^ d := by positivity
    have hKineq := hcombined K hK
    calc (N : ℝ) = ((N : ℝ) * (2 * (K : ℝ)) ^ d) / (2 * (K : ℝ)) ^ d := by
          field_simp [h2Kpos.ne']
      _ ≤ ((2 : ℝ) ^ (d - 1)
            * ∏ i, ((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ)) / (2 * (K : ℝ)) ^ d :=
          div_le_div_of_nonneg_right hKineq h2Kpos.le
      _ = (2 : ℝ) ^ (d - 1)
            * ∏ i, (((⌊2 * ((N * K : ℕ) : ℝ) / lam i⌋₊ + 1 : ℕ) : ℝ) / (2 * (K : ℝ))) := by
          rw [mul_div_assoc, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
  -- algebra: `N ≤ 2^(d-1) N^d / ∏ lam` gives the claim
  have hprodlam_pos : (0 : ℝ) < ∏ j, lam j := Finset.prod_pos (fun j _ => hlampos j)
  have hprod_eq : ∏ i, ((N : ℝ) / lam i) = (N : ℝ) ^ d / ∏ j, lam j := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_eq, ← mul_div_assoc] at hlimineq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hle : (N : ℝ) * ∏ j, lam j ≤ (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ d :=
    (le_div_iff₀ hprodlam_pos).mp hlimineq
  have hpow : (N : ℝ) ^ d = (N : ℝ) * (N : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hdpos]
    rw [pow_succ]
    ring
  rw [hpow] at hle
  have hle2 : (N : ℝ) * ∏ j, lam j ≤ (N : ℝ) * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by
    calc (N : ℝ) * ∏ j, lam j ≤ (2 : ℝ) ^ (d - 1) * ((N : ℝ) * (N : ℝ) ^ (d - 1)) := hle
      _ = (N : ℝ) * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by ring
  exact le_of_mul_le_mul_left hle2 hNpos

/-! ## §7. Assembly: `SuccMinData264` with the `2^(d-1)` correction -/

/-- `SuccMinData264` (Sub297OneStep) with `hprod` weakened by `2^(d-1)`. -/
structure SuccMinData264C266 {N : ℕ} [NeZero N] (d : ℕ)
    (Γ : Finset (AddChar (ZMod N) ℂ)) where
  v : Fin d → ↥Γ → ℤ
  t : Fin d → ZMod N
  lam : Fin d → ℝ
  hdpos : 1 ≤ d
  hdcard : d = Γ.card
  hlampos : ∀ j, 0 < lam j
  hnorm : ∀ j (γ : ↥Γ), |(v j γ : ℝ)| ≤ lam j
  hli : ∀ m : Fin d → ℤ, (∀ γ : ↥Γ, ∑ j, m j * v j γ = 0) → ∀ j, m j = 0
  hstepbohr : ∀ j, t j ∈ bohrSet Γ (2 * Real.pi * lam j / (N : ℝ))
  hcong : ∀ m : Fin d → ℤ, ∑ j, m j • t j = 0 →
    ∀ γ : ↥Γ, (N : ℤ) ∣ ∑ j, m j * v j γ
  hprodC : ∏ j, lam j ≤ (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)

theorem exists_succMinData264C266 (hΓne : Γ.Nonempty)
    (hprim : ∃ γ ∈ Γ, addOrderOf γ = N) :
    Nonempty (SuccMinData264C266 Γ.card Γ) := by
  classical
  obtain ⟨γ0val, hγ0mem, hγ0ord⟩ := hprim
  set γ0 : ↥Γ := ⟨γ0val, hγ0mem⟩ with hγ0def
  have hunit : IsUnit (xi265 γ0.1) := isUnit_xi265_of_addOrderOf_eq γ0val hγ0ord
  obtain ⟨v, hvΛ, hvpos, hvindep, hvmin⟩ :=
    exists_greedy_aux (Γ := Γ) hΓne Γ.card le_rfl
  obtain ⟨b, hbflag⟩ := exists_flagBasis_aux (v := v) hvΛ hvindep Γ.card le_rfl
  have hdpos : 1 ≤ Γ.card := Finset.card_pos.mpr hΓne
  have hcardι : Fintype.card ↥Γ = Γ.card := by simp
  have hprod := prod_succMin_le266 (Γ := Γ) hdpos hvΛ hvpos hvindep hvmin b hbflag
    γ0 hunit hcardι
  -- steps `t j` from membership in `Λ`
  have ht_exists : ∀ j, ∃ t : ZMod N, ∀ γ, ((v j γ : ℤ) : ZMod N) = xi265 γ.1 * t :=
    fun j => (mem_Λ265).mp (hvΛ j)
  choose t ht using ht_exists
  refine ⟨{
    v := v
    t := t
    lam := fun j => (snorm266 (v j) : ℝ)
    hdpos := hdpos
    hdcard := rfl
    hlampos := fun j => by exact_mod_cast hvpos j
    hnorm := fun j γ => abs_le_snorm266_real (v j) γ
    hli := ?_
    hstepbohr := fun j => step_bohr266 v t ht (fun j => (snorm266 (v j) : ℝ))
      (fun j γ => abs_le_snorm266_real (v j) γ) j
    hcong := fun m hm γ => cong266 v t ht m hm γ
    hprodC := hprod }⟩
  intro m hm j
  have hsum0 : ∑ j, (m j : ℚ) • castZQ _ (v j) = 0 := by
    funext γ
    have hγ := hm γ
    have hcast : ((∑ j, m j * v j γ : ℤ) : ℚ) = 0 := by rw [hγ]; simp
    have h2 : (∑ j, (m j : ℚ) * ((v j γ : ℤ) : ℚ)) = 0 := by
      have h3 : ((∑ j, m j * v j γ : ℤ) : ℚ) = ∑ j, (m j : ℚ) * ((v j γ : ℤ) : ℚ) := by
        simp only [Int.cast_sum, Int.cast_mul]
      rw [h3] at hcast
      exact hcast
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2
  have hm0 : (m j : ℚ) = 0 :=
    (Fintype.linearIndependent_iff.mp hvindep) (fun j => (m j : ℚ)) hsum0 j
  exact_mod_cast hm0

/-- Downstream corrected product bound (cf. Sub297 `prod_succLen_ge264`):
with the `2^(d-1)`-weakened product bound, Prop 7.7's factor `N` becomes
`N / 2^(d-1)`. -/
theorem prod_succLen_ge266C {d : ℕ} {ρ : ℝ}
    (data : SuccMinData264C266 (N := N) d Γ) (hρ : 0 ≤ ρ) :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1) ≤
      ∏ j, (succLen264 N ρ data.lam j : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast data.hdpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have ha0 : ∀ j, (0 : ℝ) ≤ ρ * (N : ℝ) /
      (2 * Real.pi * (d : ℝ) * data.lam j) := by
    intro j
    apply div_nonneg (mul_nonneg hρ hNposR.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      hdR.le) (data.hlampos j).le
  have hLge : ∀ j, ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j) ≤
      (succLen264 N ρ data.lam j : ℝ) := by
    intro j
    have h := Nat.lt_floor_add_one
      (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j))
    have hcast : ((succLen264 N ρ data.lam j : ℕ) : ℝ) =
        (⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ : ℝ) + 1 := by
      simp [succLen264]
    rw [hcast]
    exact h.le
  have hprod_ge : ∏ j, (ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)) ≤
      ∏ j, (succLen264 N ρ data.lam j : ℝ) :=
    Finset.prod_le_prod₀ (fun j _ => ha0 j) (fun j _ => hLge j)
  have hprod_a : ∏ j, (ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)) =
      (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d / ∏ j, data.lam j := by
    have hrewrite : ∀ j : Fin d, ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j) =
        (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ))) / data.lam j := by
      intro j
      rw [div_div]
    rw [Finset.prod_congr rfl (fun j _ => hrewrite j),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [div_pow, mul_pow, div_pow]
    ring
  have hprodlam_pos : (0 : ℝ) < ∏ j, data.lam j :=
    Finset.prod_pos (fun j _ => data.hlampos j)
  have hbase_nn : (0 : ℝ) ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) :=
    mul_nonneg (pow_nonneg (div_nonneg hρ (by
      exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hdR.le)) d) hNposR.le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  have hge : (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1) ≤
      (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d / ∏ j, data.lam j := by
    rw [le_div_iff₀ hprodlam_pos]
    have hpow : (N : ℝ) ^ (d - 1) * (N : ℝ) = (N : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel data.hdpos]
    calc (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
          * ∏ j, data.lam j
        ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
            * ((2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by
          apply mul_le_mul_of_nonneg_left data.hprodC
          exact div_nonneg hbase_nn h2pos.le
      _ = (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d := by
          have h2ne : ((2 : ℝ) ^ (d - 1)) ≠ 0 := ne_of_gt h2pos
          have hpow2 : (N : ℝ) * (N : ℝ) ^ (d - 1) = (N : ℝ) ^ d := by
            rw [mul_comm]
            exact hpow
          rw [← hpow2]
          field_simp [h2ne]
  calc (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) / (2 : ℝ) ^ (d - 1)
      ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d / ∏ j, data.lam j := hge
    _ = ∏ j, (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)) := hprod_a.symm
    _ ≤ ∏ j, (succLen264 N ρ data.lam j : ℝ) := hprod_ge

end Erdos787Analytic.Sub308Mink2

#print axioms Erdos787Analytic.Sub308Mink2.exists_succMinData264C266
#print axioms Erdos787Analytic.Sub308Mink2.prod_succMin_le266
#print axioms Erdos787Analytic.Sub308Mink2.prod_succLen_ge266C
#print axioms Erdos787Analytic.Sub308Mink2.exists_greedy_aux
