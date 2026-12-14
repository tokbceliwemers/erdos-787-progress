import Erdos787Analytic.Sub274BogolyubovGap

/-!
# Sub262 (KM §7 assignment): Bohr sets, safe sets, KM-form (scratch)

Scratch only: `C:\Temp\opencode\sub262_km7.lean` (+ report
`C:\Temp\opencode\sub262_km7.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub262_km7.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §7 "Preliminaries for
3-progressions in the integers" (verbatim statements in the report).

What is formalised here:

* **KM Def 7.11 / Def 7.16** (`IsFreimanHom262`, `IsTSafe262`): Freiman
  `t`-homomorphisms (sums over `Fin t`) and `t`-safe sets, with the
  restriction lemmas used in §8.
* **KM Prop 7.17 (unconditional)**: the product box
  `B = ∏ᵢ ([mᵢ] mod Nᵢ)` is `t`-safe w.r.t. the natural embedding
  `φ : U → ∏ᵢ ℤ_{Nᵢ}`, `U = ∏ᵢ [δNᵢ, Nᵢ]`, whenever `mᵢ ≤ δNᵢ` and
  `t·δ ≤ 1` (`prop717_safe262`), and hence so is every `A ⊆ U`
  (`prop717_safe_subset262`, the form consumed by Prop 8.9 where
  `A ⊆ U`).  The proof is the paper's: each coordinate of
  `φ⁻¹(B+θ) ∩ U` lies in a genuine integer interval of diameter
  `mᵢ - 1` (`coord_mem_interval262`, the coordinate content of
  Prop 7.15 / Obs 7.14), and a `t`-fold sum in such a product of
  intervals cannot wrap mod `Nᵢ`, since `t(mᵢ-1) < Nᵢ`
  (`isFreimanHom_modMap_of_interval262`).  **No regularity / random
  dilate is used** — contrary to the assignment hint, the paper's
  Prop 7.17 is purely this coordinatewise interval argument.
* **KM Cor 7.10 (smoothing a regular Bohr set), counting form**
  (`cor710_counting262`): under the KM-form upper-regularity size
  bound `|B_{1+η}| ≤ (1+ε)|B|`, `(1-ε)⟨B, f⟩ ≤ ⟨B_{1+η} * B_η, f⟩`
  for `f ≥ 0`, via Prop 7.8's pointwise identity on `B`
  (`convAvg_ge_of_subset262`).  The in-tree-constant corollary
  (`cor710_of_isRegular262`) instantiates `ε = 100·η·#Γ` from
  `IsRegularBohr` (`BohrSets.lean`, in-tree regular-dilate existence
  `exists_isRegularBohr_dilate`).  The KM constant `12r` is *not*
  implied by the in-tree `100d` definition; the exact `12r`-form
  size bound is isolated as the hypothesis `hsize` of
  `cor710_counting262`.
* **KM Prop 7.7 (large progression in a Bohr set)**: GAPs/properness
  (`gapSet262`, `IsProperGap262`, `card_gapSet262`), the implication
  from the exact simultaneous-Dirichlet input `DirichletSteps77`
  (`prop77_of_dirichlet262`: proper `P ⊆ Bohr(Γ,ρ)` of rank `r` and
  `#P ≥ (ρ/(2πr))ʳ·N`), and an **unconditional rank-1 shadow**
  (`exists_properAP_in_bohr262`): from the in-tree Dirichlet box
  lemma `exists_nsmul_mem_bohrSet_zmod_rpow` (TuranConflict:22360)
  a proper 1-dim progression `progFinset x ell ⊆ Bohr(Γ,ρ)` with
  `ell` = the Dirichlet length truncated at `addOrderOf x - 1` and
  the in-tree real bound `ρ·N^(1/#Γ)/(4π) - 1 ≤ ell0`.  Full
  Prop 7.7 (rank `r > 1`, size `(ρ/(2πr))ʳN`) is **not** proved;
  what is missing is precisely `DirichletSteps77` (see report).

Nothing here proves or discharges `KMInput230` (Sub230).
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub285Km7

/-! ## §0. Freiman homomorphisms (KM Def 7.11) and safe sets (KM Def 7.16) -/

/-- **Freiman homomorphism of order `t`** (KM Def 7.11): `φ` is a
`t`-homomorphism on `A` if for all `X Y : Fin t → G` with values in `A`,
`∑ⱼ φ (X j) = ∑ⱼ φ (Y j)` implies `∑ⱼ X j = ∑ⱼ Y j`. -/
def IsFreimanHom262 {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (t : ℕ) (A : Finset G) (φ : G → G') : Prop :=
  ∀ X Y : Fin t → G, (∀ j, X j ∈ A) → (∀ j, Y j ∈ A) →
    ∑ j, φ (X j) = ∑ j, φ (Y j) → ∑ j, X j = ∑ j, Y j

/-- **Restriction** (paper after Def 7.11): a `t`-homomorphism on `A`
restricts to any `A' ⊆ A`. -/
theorem IsFreimanHom262.restrict262 {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    {t : ℕ} {A A' : Finset G} {φ : G → G'}
    (hφ : IsFreimanHom262 t A φ) (hA' : A' ⊆ A) :
    IsFreimanHom262 t A' φ :=
  fun X Y hX hY h => hφ X Y (fun j => hA' (hX j)) (fun j => hA' (hY j)) h

/-- **`t`-safe set** (KM Def 7.16): `B ⊆ G'` is `t`-safe w.r.t. `φ`
(on `A`) if for every translation `θ`, `φ` is a Freiman `t`-homomorphism
on `A ∩ φ⁻¹(B + θ)`, written here as the finset filter
`A.filter (fun a => φ a - θ ∈ B)`. -/
def IsTSafe262 {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    [DecidableEq G] [DecidableEq G']
    (t : ℕ) (A : Finset G) (φ : G → G') (B : Finset G') : Prop :=
  ∀ θ : G', IsFreimanHom262 t (A.filter (fun a => φ a - θ ∈ B)) φ

/-- Safety restricts to subsets of the domain (used in Prop 8.9:
`A ⊆ U` and `B` safe w.r.t. `U` implies safe w.r.t. `A`). -/
theorem IsTSafe262.of_subset262 {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    [DecidableEq G] [DecidableEq G']
    {t : ℕ} {A A' : Finset G} {φ : G → G'} {B : Finset G'}
    (h : IsTSafe262 t A φ B) (hA' : A' ⊆ A) :
    IsTSafe262 t A' φ B :=
  fun θ => (h θ).restrict262
    (Finset.filter_subset_filter (fun a => φ a - θ ∈ B) hA')

/-! ## §1. The coordinate interval trick (Prop 7.15) and Prop 7.17 -/

/-- Integers congruent mod `Ni` with difference `< Ni` in absolute
value are equal. -/
theorem eq_of_modEq_of_abs_lt262 {Ni : ℕ} {a b : ℤ} (hNi : 0 < Ni)
    (hmod : a ≡ b [ZMOD (Ni : ℤ)]) (habs : |a - b| < (Ni : ℤ)) : a = b := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).mp hmod
  have hk0 : k = 0 := by
    by_contra hkne
    have hNiR : (0 : ℤ) < (Ni : ℤ) := by exact_mod_cast hNi
    have hge : (Ni : ℤ) ≤ (Ni : ℤ) * |k| := by
      calc (Ni : ℤ) = (Ni : ℤ) * 1 := (mul_one _).symm
        _ ≤ (Ni : ℤ) * |k| := mul_le_mul_of_nonneg_left (Int.one_le_abs hkne) hNiR.le
    have habs2 : |b - a| < (Ni : ℤ) := by rwa [abs_sub_comm] at habs
    rw [hk, abs_mul] at habs2
    have hNiabs : |(Ni : ℤ)| = (Ni : ℤ) := abs_of_pos hNiR
    rw [hNiabs] at habs2
    linarith
  rw [hk0, mul_zero] at hk
  linarith

/-- The natural embedding `ℤʳ → ∏ᵢ ℤ_{Nᵢ}`, `x ↦ x mod (N₁,…,Nᵣ)`
(KM Prop 7.17). -/
def modMap262 {r : ℕ} (N : Fin r → ℕ) : (Fin r → ℤ) → (∀ i, ZMod (N i)) :=
  fun x i => (x i : ZMod (N i))

/-- **Interval criterion for the product embedding**: if every point of
`A ⊆ ℤʳ` lies in the box `∏ᵢ [lo i, hi i]` and `t·(hi i - lo i) < Nᵢ`
for all `i`, then `modMap` is a Freiman `t`-homomorphism on `A`.
Proof: coordinate `t`-fold sums lie in an interval of length
`t(hi i - lo i) < Nᵢ`, so congruence mod `Nᵢ` forces equality in `ℤ`
(the argument of KM Ex 7.13, coordinatewise as in Prop 7.17). -/
theorem isFreimanHom_modMap_of_interval262 {r : ℕ} {N : Fin r → ℕ}
    (hN : ∀ i, 0 < N i) {t : ℕ} {A : Finset (Fin r → ℤ)} {lo hi : Fin r → ℤ}
    (hA : ∀ x ∈ A, ∀ i, lo i ≤ x i ∧ x i ≤ hi i)
    (hdiam : ∀ i, (t : ℤ) * (hi i - lo i) < (N i : ℤ)) :
    IsFreimanHom262 t A (modMap262 N) := by
  intro X Y hX hY hsum
  funext i
  have hXi : ∀ j, lo i ≤ X j i ∧ X j i ≤ hi i := fun j => hA _ (hX j) i
  have hYi : ∀ j, lo i ≤ Y j i ∧ Y j i ≤ hi i := fun j => hA _ (hY j) i
  have hsum_const_hi : (∑ _j : Fin t, hi i) = (t : ℤ) * hi i := by
    simp [Finset.sum_const, Finset.card_univ]
  have hsum_const_lo : (∑ _j : Fin t, lo i) = (t : ℤ) * lo i := by
    simp [Finset.sum_const, Finset.card_univ]
  have hXle : ∑ j, X j i ≤ (t : ℤ) * hi i := by
    rw [← hsum_const_hi]
    exact Finset.sum_le_sum fun j _ => (hXi j).2
  have hXge : (t : ℤ) * lo i ≤ ∑ j, X j i := by
    rw [← hsum_const_lo]
    exact Finset.sum_le_sum fun j _ => (hXi j).1
  have hYle : ∑ j, Y j i ≤ (t : ℤ) * hi i := by
    rw [← hsum_const_hi]
    exact Finset.sum_le_sum fun j _ => (hYi j).2
  have hYge : (t : ℤ) * lo i ≤ ∑ j, Y j i := by
    rw [← hsum_const_lo]
    exact Finset.sum_le_sum fun j _ => (hYi j).1
  have hmod : (∑ j, X j i) ≡ (∑ j, Y j i) [ZMOD (N i : ℤ)] := by
    have h := congrFun hsum i
    simp only [Finset.sum_apply, modMap262] at h
    have h2 : ((∑ j, X j i : ℤ) : ZMod (N i)) = ((∑ j, Y j i : ℤ) : ZMod (N i)) := by
      rw [Int.cast_sum, Int.cast_sum]
      exact h
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h2
  have habs : |∑ j, X j i - ∑ j, Y j i| < (N i : ℤ) := by
    rw [abs_lt]
    constructor
    · have hd := hdiam i
      have hNiR : (0 : ℤ) < (N i : ℤ) := by exact_mod_cast hN i
      linarith [hXle, hYge, hd, hNiR]
    · have hd := hdiam i
      linarith [hYle, hXge, hd]
  have heq := eq_of_modEq_of_abs_lt262 (hN i) hmod habs
  simpa [Finset.sum_apply] using heq

/-- **Coordinate step of Prop 7.15** (also the content of Obs 7.14 for
the upper portion): if `y ∈ [δN, N]` (in `ℤ`) and `y mod N` lies in the
translate by `θ` of `[m] mod N`, with `m ≤ δN`, then
`y = z + θ.val` for some `z ∈ [1, m]` — i.e. `y` lies in the genuine
interval `[θ.val + 1, θ.val + m]`.  The wrap-around alternative
`y = z + θ.val - N` is excluded because it is `< m ≤ δN ≤ y`. -/
theorem coord_mem_interval262 {Ni : ℕ} (hNi : 0 < Ni) {δ : ℝ} (hδ1 : δ ≤ 1)
    {mi : ℕ} {θ : ZMod Ni} {y : ℤ}
    (hm : (mi : ℝ) ≤ δ * (Ni : ℝ)) (hy1 : 1 ≤ y) (hy2 : y ≤ (Ni : ℤ))
    (hyδ : δ * (Ni : ℝ) ≤ (y : ℝ))
    (hy : (y : ZMod Ni) - θ ∈
      (Finset.Icc (1 : ℤ) (mi : ℤ)).image (fun z : ℤ => (z : ZMod Ni))) :
    ∃ z : ℤ, 1 ≤ z ∧ z ≤ (mi : ℤ) ∧ y = z + (θ.val : ℤ) := by
  haveI : NeZero Ni := ⟨by omega⟩
  obtain ⟨z, hz, hzEq⟩ := Finset.mem_image.mp hy
  obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz
  have hval : θ.val < Ni := ZMod.val_lt θ
  have hcast : (y : ZMod Ni) = ((z + (θ.val : ℤ) : ℤ) : ZMod Ni) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hzEq]
    simp
  have hmod : y ≡ z + (θ.val : ℤ) [ZMOD (Ni : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd).mp hmod
  -- `hk : (z + θ.val) - y = Ni * k`.
  have hmi_le_y : (mi : ℤ) ≤ y := by
    have hR : (mi : ℝ) ≤ (y : ℝ) := le_trans hm hyδ
    exact_mod_cast hR
  have hmi_le_Ni : (mi : ℝ) ≤ (Ni : ℝ) := by
    refine le_trans hm ?_
    have hNiR : (0 : ℝ) ≤ (Ni : ℝ) := Nat.cast_nonneg _
    calc δ * (Ni : ℝ) ≤ 1 * (Ni : ℝ) :=
          mul_le_mul_of_nonneg_right hδ1 hNiR
      _ = (Ni : ℝ) := one_mul _
  have hs1 : (1 : ℤ) ≤ z + (θ.val : ℤ) := by omega
  have hs2 : z + (θ.val : ℤ) ≤ (mi : ℤ) + (Ni : ℤ) - 1 := by
    have hvalZ : (θ.val : ℤ) < (Ni : ℤ) := by exact_mod_cast hval
    omega
  have hk_lo : -1 ≤ k := by
    by_contra hcon
    push Not at hcon
    have hk2 : k ≤ -2 := by omega
    have hNiZ : (0 : ℤ) ≤ (Ni : ℤ) := by exact_mod_cast hNi.le
    have hmul : (Ni : ℤ) * k ≤ (Ni : ℤ) * (-2) :=
      mul_le_mul_of_nonneg_left hk2 hNiZ
    have hNi1 : (1 : ℤ) ≤ (Ni : ℤ) := by exact_mod_cast hNi
    linarith [hk, hmul, hs1, hy2, hNi1]
  have hk_hi : k ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hk1 : 1 ≤ k := by omega
    have hNiZ : (0 : ℤ) ≤ (Ni : ℤ) := by exact_mod_cast hNi.le
    have hmul : (Ni : ℤ) ≤ (Ni : ℤ) * k := by
      calc (Ni : ℤ) = (Ni : ℤ) * 1 := (mul_one _).symm
        _ ≤ (Ni : ℤ) * k := mul_le_mul_of_nonneg_left hk1 hNiZ
    linarith [hk, hmul, hs2, hmi_le_y]
  rcases (by omega : k = 0 ∨ k = -1) with hk0 | hk1
  · refine ⟨z, hz1, hz2, ?_⟩
    rw [hk0, mul_zero] at hk
    linarith
  · exfalso
    rw [hk1, mul_neg, mul_one] at hk
    linarith [hk, hs1, hy2]

/-- The upper portion `U = ∏ᵢ [δNᵢ, Nᵢ]` inside `∏ᵢ [Nᵢ] ⊆ ℤʳ`
(KM Prop 7.17). -/
noncomputable def upperBox262 {r : ℕ} (δ : ℝ) (N : Fin r → ℕ) :
    Finset (Fin r → ℤ) :=
  (Fintype.piFinset (fun i => Finset.Icc (1 : ℤ) (N i : ℤ))).filter
    (fun x => ∀ i, δ * (N i : ℝ) ≤ (x i : ℝ))

theorem mem_upperBox262 {r : ℕ} {δ : ℝ} {N : Fin r → ℕ} {x : Fin r → ℤ} :
    x ∈ upperBox262 δ N ↔
      (∀ i, 1 ≤ x i ∧ x i ≤ (N i : ℤ)) ∧ ∀ i, δ * (N i : ℝ) ≤ (x i : ℝ) := by
  simp only [upperBox262, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The product box `B = ∏ᵢ ([mᵢ] mod Nᵢ)` of KM Prop 7.17. -/
noncomputable def coordBox262 {r : ℕ} (m : Fin r → ℕ) (N : Fin r → ℕ) :
    Finset (∀ i, ZMod (N i)) :=
  Fintype.piFinset (fun i =>
    (Finset.Icc (1 : ℤ) (m i : ℤ)).image (fun z : ℤ => (z : ZMod (N i))))

theorem mem_coordBox262 {r : ℕ} {m : Fin r → ℕ} {N : Fin r → ℕ}
    {b : ∀ i, ZMod (N i)} :
    b ∈ coordBox262 m N ↔ ∀ i, b i ∈
      (Finset.Icc (1 : ℤ) (m i : ℤ)).image (fun z : ℤ => (z : ZMod (N i))) := by
  simp [coordBox262, Fintype.mem_piFinset]

/-- **KM Proposition 7.17 (a safe set in `∏ᵢ ℤ_{Nᵢ}`), unconditional.**
For `δ ∈ (0, 1/2]`, `mᵢ ≤ δNᵢ` and `t·δ ≤ 1` (paper: `t ≤ 1/δ`), the
box `B = ∏ᵢ ([mᵢ] mod Nᵢ)` is `t`-safe w.r.t. the natural embedding
`φ : U → ∏ᵢ ℤ_{Nᵢ}`, `U = ∏ᵢ [δNᵢ, Nᵢ]`. -/
theorem prop717_safe262 {r : ℕ} {N : Fin r → ℕ} (hN : ∀ i, 0 < N i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) {t : ℕ} (ht : (t : ℝ) * δ ≤ 1)
    {m : Fin r → ℕ} (hm : ∀ i, (m i : ℝ) ≤ δ * (N i : ℝ)) :
    IsTSafe262 t (upperBox262 δ N) (modMap262 N) (coordBox262 m N) := by
  intro θ
  apply isFreimanHom_modMap_of_interval262 hN
    (lo := fun i => (θ i).val + 1) (hi := fun i => (θ i).val + (m i : ℤ))
  · intro x hx i
    obtain ⟨hxU, hxθ⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxbox, hxδ⟩ := mem_upperBox262.mp hxU
    have hxθi : (modMap262 N x - θ) i ∈
        (Finset.Icc (1 : ℤ) (m i : ℤ)).image (fun z : ℤ => (z : ZMod (N i))) := by
      have h := (mem_coordBox262.mp hxθ) i
      simpa [Pi.sub_apply, modMap262] using h
    obtain ⟨z, hz1, hz2, hzy⟩ :=
      coord_mem_interval262 (hN i) (le_trans hδle (by norm_num)) (hm i)
        (hxbox i).1 (hxbox i).2 (hxδ i) (by simpa [Pi.sub_apply, modMap262] using hxθi)
    constructor <;> omega
  · intro i
    have hdiff : ((θ i).val + (m i : ℤ)) - ((θ i).val + 1) = (m i : ℤ) - 1 := by ring
    rw [hdiff]
    by_cases ht0 : t = 0
    · simp [ht0, hN i]
    · have htposZ : (0 : ℤ) < (t : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have htposR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have hltR : (t : ℝ) * ((m i : ℝ) - 1) < (N i : ℝ) := by
        calc (t : ℝ) * ((m i : ℝ) - 1) < (t : ℝ) * (m i : ℝ) := by
              apply mul_lt_mul_of_pos_left _ htposR
              linarith
          _ ≤ (t : ℝ) * (δ * (N i : ℝ)) :=
              mul_le_mul_of_nonneg_left (hm i) htposR.le
          _ = ((t : ℝ) * δ) * (N i : ℝ) := by ring
          _ ≤ 1 * (N i : ℝ) :=
              mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
          _ = (N i : ℝ) := one_mul _
      have hcast : ((t : ℤ) * ((m i : ℤ) - 1) : ℝ) = (t : ℝ) * ((m i : ℝ) - 1) := by
        push_cast
        ring
      have hltZ : (t : ℤ) * ((m i : ℤ) - 1) < (N i : ℤ) := by
        have h := hltR
        rw [← hcast] at h
        exact_mod_cast h
      exact hltZ

/-- **Prop 7.17, form consumed by Prop 8.9**: if `A ⊆ U` (e.g. a nice
configuration, Def 8.8(2)), then `B` is `t`-safe w.r.t. `φ|_A`. -/
theorem prop717_safe_subset262 {r : ℕ} {N : Fin r → ℕ} (hN : ∀ i, 0 < N i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 1 / 2) {t : ℕ} (ht : (t : ℝ) * δ ≤ 1)
    {m : Fin r → ℕ} (hm : ∀ i, (m i : ℝ) ≤ δ * (N i : ℝ))
    {A : Finset (Fin r → ℤ)} (hA : A ⊆ upperBox262 δ N) :
    IsTSafe262 t A (modMap262 N) (coordBox262 m N) :=
  (prop717_safe262 hN hδ0 hδle ht hm).of_subset262 hA

/-! ## §2. Smoothing (Prop 7.8) and smoothing a regular Bohr set (Cor 7.10), counting form -/

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Average of `f` on a finset (counting-measure form of `⟨π_A, f⟩`). -/
noncomputable def avgOn262 (A : Finset G) (f : G → ℝ) : ℝ :=
  (∑ x ∈ A, f x) / (A.card : ℝ)

/-- Counting convolution average `⟨π_S * π_B, f⟩`:
`(Σ_{s∈S} Σ_{b∈B} f(s+b)) / (|S||B|)`. -/
noncomputable def convAvg262 (S B : Finset G) (f : G → ℝ) : ℝ :=
  (∑ p ∈ S ×ˢ B, f (p.1 + p.2)) / ((S.card : ℝ) * (B.card : ℝ))

/-- **KM Prop 7.8 / Cor 7.9, counting form**: if `A - B ⊆ S` then
`(Σ_{a∈A} f a)/|S| ≤ ⟨π_S * π_B, f⟩` for `f ≥ 0`.  Proof: the map
`(a,b) ↦ (a-b, b)` injects `A × B` into `S × B` and preserves the
value `f`. -/
theorem convAvg_ge_of_subset262 {A B S : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hS : S.Nonempty)
    (hsub : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ S) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ A, f x) / (S.card : ℝ) ≤ convAvg262 S B f := by
  classical
  have hprod_eq : ∑ p ∈ A ×ˢ B, f p.1 = (B.card : ℝ) * ∑ a ∈ A, f a := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hprod_le : ∑ p ∈ A ×ˢ B, f p.1 ≤ ∑ p ∈ S ×ˢ B, f (p.1 + p.2) := by
    have himg : (A ×ˢ B).image (fun p : G × G => (p.1 - p.2, p.2)) ⊆ S ×ˢ B := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hsub p.1 hpA p.2 hpB, hpB⟩
    have hsum_img : ∑ q ∈ (A ×ˢ B).image (fun p : G × G => (p.1 - p.2, p.2)),
        f (q.1 + q.2) = ∑ p ∈ A ×ˢ B, f p.1 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [sub_add_cancel]
      · intro p _ q _ hpq
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp hpq
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        simp only [Prod.mk.injEq] at h1 h2 ⊢
        refine ⟨?_, h2⟩
        have : p1 - p2 = q1 - q2 := h1
        have h2' : p2 = q2 := h2
        rw [h2'] at this
        exact sub_left_injective this
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun q _ _ => hf _)
  rw [hprod_eq] at hprod_le
  have hScard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hBcard : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  unfold convAvg262
  rw [div_le_iff₀ hScard]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hScard hBcard)]
  have heq : (∑ x ∈ A, f x) * ((S.card : ℝ) * (B.card : ℝ))
      = (S.card : ℝ) * ((B.card : ℝ) * ∑ a ∈ A, f a) := by ring
  rw [heq]
  calc (S.card : ℝ) * ((B.card : ℝ) * ∑ a ∈ A, f a)
      ≤ (S.card : ℝ) * ∑ p ∈ S ×ˢ B, f (p.1 + p.2) :=
        mul_le_mul_of_nonneg_left hprod_le hScard.le
    _ = (∑ p ∈ S ×ˢ B, f (p.1 + p.2)) * (S.card : ℝ) := mul_comm _ _

/-- **KM Corollary 7.10 (smoothing a regular Bohr set), counting form
with the KM-form size hypothesis**: if `|Bohr(Γ,(1+η)ρ)| ≤ (1+ε)|Bohr(Γ,ρ)|`
(`η, ε ≥ 0`), then `(1-ε)·avg_B f ≤ convAvg_{B_{1+η}, B_η} f` for
`f ≥ 0`.  KM Def 7.5 regularity supplies `ε = 12ηr` for
`η ≤ 1/(12r)` (and the bound is trivial for larger `η`, as in the
paper's proof); that `12r`-form regularity is the isolated
hypothesis `hsize` — in-tree `IsRegularBohr` has constant `100·#Γ`. -/
theorem cor710_counting262 {Γ : Finset (AddChar G ℂ)} {ρ η ε : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hsize : ((bohrSet Γ ((1 + η) * ρ)).card : ℝ) ≤
      (1 + ε) * ((bohrSet Γ ρ).card : ℝ))
    {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (1 - ε) * avgOn262 (bohrSet Γ ρ) f ≤
      convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := by
  classical
  have hBne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hBηne : (bohrSet Γ (η * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg hη hρ)⟩
  have hB1ne : (bohrSet Γ ((1 + η) * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg (by linarith) hρ)⟩
  have hsub : ∀ a ∈ bohrSet Γ ρ, ∀ b ∈ bohrSet Γ (η * ρ),
      a - b ∈ bohrSet Γ ((1 + η) * ρ) := by
    intro a ha b hb
    have h := add_mem_bohrSet ha (neg_mem_bohrSet hb)
    have heq : ρ + η * ρ = (1 + η) * ρ := by ring
    rw [heq] at h
    simpa [sub_eq_add_neg] using h
  have hconv := convAvg_ge_of_subset262 hBne hBηne hB1ne hsub hf
  have hBcard : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast hBne.card_pos
  have hB1card : (0 : ℝ) < ((bohrSet Γ ((1 + η) * ρ)).card : ℝ) := by
    exact_mod_cast hB1ne.card_pos
  have hconv_nn : 0 ≤ convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := by
    unfold convAvg262
    apply div_nonneg
    · exact Finset.sum_nonneg fun p _ => hf _
    · positivity
  have havg_nn : 0 ≤ avgOn262 (bohrSet Γ ρ) f := by
    unfold avgOn262
    apply div_nonneg
    · exact Finset.sum_nonneg fun x _ => hf x
    · positivity
  have havg_le : avgOn262 (bohrSet Γ ρ) f ≤
      (1 + ε) * convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := by
    have h1 : (∑ x ∈ bohrSet Γ ρ, f x) ≤
        ((bohrSet Γ ((1 + η) * ρ)).card : ℝ) *
          convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := by
      rw [div_le_iff₀ hB1card] at hconv
      linarith [hconv]
    have h2 : ((bohrSet Γ ((1 + η) * ρ)).card : ℝ) *
          convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f ≤
        ((1 + ε) * ((bohrSet Γ ρ).card : ℝ)) *
          convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f :=
      mul_le_mul_of_nonneg_right hsize hconv_nn
    unfold avgOn262
    rw [div_le_iff₀ hBcard]
    calc ∑ x ∈ bohrSet Γ ρ, f x
        ≤ ((bohrSet Γ ((1 + η) * ρ)).card : ℝ) *
            convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := h1
      _ ≤ ((1 + ε) * ((bohrSet Γ ρ).card : ℝ)) *
            convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := h2
      _ = ((1 + ε) *
            convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f) *
            ((bohrSet Γ ρ).card : ℝ) := by ring
  by_cases hε1 : ε ≤ 1
  · have h11 : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith [sq_nonneg ε]
    calc (1 - ε) * avgOn262 (bohrSet Γ ρ) f
        ≤ (1 - ε) * ((1 + ε) *
            convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f) :=
          mul_le_mul_of_nonneg_left havg_le (by linarith)
      _ = ((1 - ε) * (1 + ε)) *
            convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := by ring
      _ ≤ 1 * convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f :=
          mul_le_mul_of_nonneg_right h11 hconv_nn
      _ = convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f := one_mul _
  · have hle0 : (1 - ε) * avgOn262 (bohrSet Γ ρ) f ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) havg_nn
    linarith [hle0, hconv_nn]

/-- **Cor 7.10 from in-tree regularity** (`IsRegularBohr`, in-tree
constant `100·#Γ` in place of KM's `12r`): for `0 < η ≤ 1/(100#Γ)`,
`(1 - 100η#Γ)·avg_B f ≤ convAvg_{B_{1+η}, B_η} f`. -/
theorem cor710_of_isRegular262 {Γ : Finset (AddChar G ℂ)} {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hηle : η ≤ 1 / (100 * (Γ.card : ℝ)))
    (hreg : IsRegularBohr Γ ρ) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (1 - 100 * η * (Γ.card : ℝ)) * avgOn262 (bohrSet Γ ρ) f ≤
      convAvg262 (bohrSet Γ ((1 + η) * ρ)) (bohrSet Γ (η * ρ)) f :=
  cor710_counting262 hρ hη.le (by positivity) (hreg η hη hηle).2 hf

/-! ## §3. Generalized progressions (KM Def 7.1) and Prop 7.7 -/

/-- Evaluation of GAP coefficients (KM Def 7.1, with `0`-based ranges
`[0, Lᵢ)` in place of `[Lᵢ]`; the shift is absorbed by `a`). -/
def gapEval262 {r : ℕ} (c : Fin r → G) (x : Fin r → ℕ) : G :=
  ∑ i, (x i) • (c i)

/-- The coefficient box `∏ᵢ [0, Lᵢ)`. -/
def gapBox262 {r : ℕ} (L : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (L i))

/-- **Generalized arithmetic progression** (KM Def 7.1). -/
noncomputable def gapSet262 {r : ℕ} (a : G) (c : Fin r → G) (L : Fin r → ℕ) :
    Finset G :=
  (gapBox262 L).image (fun x => a + gapEval262 c x)

theorem mem_gapBox262 {r : ℕ} {L : Fin r → ℕ} {x : Fin r → ℕ} :
    x ∈ gapBox262 L ↔ ∀ i, x i < L i := by
  simp [gapBox262, Fintype.mem_piFinset]

theorem mem_gapSet262 {r : ℕ} {a : G} {c : Fin r → G} {L : Fin r → ℕ} {y : G} :
    y ∈ gapSet262 a c L ↔
      ∃ x : Fin r → ℕ, (∀ i, x i < L i) ∧ a + gapEval262 c x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    exact ⟨x, mem_gapBox262.mp hx, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact Finset.mem_image.mpr ⟨x, mem_gapBox262.mpr hx, hxy⟩

/-- **Properness** (KM Def 7.1): every point has a unique representation. -/
def IsProperGap262 {r : ℕ} (a : G) (c : Fin r → G) (L : Fin r → ℕ) : Prop :=
  Set.InjOn (fun x => a + gapEval262 c x) ↑(gapBox262 L)

theorem card_gapSet262 {r : ℕ} {a : G} {c : Fin r → G} {L : Fin r → ℕ}
    (h : IsProperGap262 a c L) :
    (gapSet262 a c L).card = ∏ i, L i := by
  unfold gapSet262
  rw [Finset.card_image_of_injOn h]
  simp [gapBox262, Fintype.card_piFinset]

/-- **The exact missing simultaneous-Dirichlet input for KM Prop 7.7**
(TV06 Prop 4.23 proof core): steps and lengths giving a proper
rank-`r` progression inside `Bohr(Γ,ρ)` with each length
`≥ (ρ/(2πr))·N^(1/r)`.  In-tree Dirichlet is only the rank-1
`exists_nsmul_mem_bohrSet_zmod_rpow`; no rank-`r` simultaneous
version is in-tree. -/
def DirichletSteps77 {N r : ℕ} [NeZero N] (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ : ℝ) : Prop :=
  ∃ (c : Fin r → ZMod N) (L : Fin r → ℕ),
    (∀ i, 0 < L i)
      ∧ Set.InjOn (gapEval262 c) ↑(gapBox262 L)
      ∧ (∀ x ∈ gapBox262 L, gapEval262 c x ∈ bohrSet Γ ρ)
      ∧ (∀ i, ρ / (2 * Real.pi * (r : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)))
          ≤ (L i : ℝ))

/-- **KM Proposition 7.7 from `DirichletSteps77`** (the arithmetic
content: length bounds multiply to `(ρ/(2πr))ʳ·N` via properness):
`Bohr(Γ,ρ)` in `ℤ_N` contains a proper progression of rank `r` and
size `≥ (ρ/(2πr))ʳ·N`. -/
theorem prop77_of_dirichlet262 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : 1 ≤ r)
    (hDir : DirichletSteps77 (N := N) (r := r) Γ ρ) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin r → ZMod N) (L : Fin r → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧ (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) ≤ (P.card : ℝ) := by
  classical
  obtain ⟨c, L, hLpos, hInj, hcont, hlen⟩ := hDir
  have hproper : IsProperGap262 (0 : ZMod N) c L := by
    simpa [IsProperGap262] using hInj
  have hsubset : gapSet262 (0 : ZMod N) c L ⊆ bohrSet Γ ρ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_gapSet262.mp hy
    have hxbox : x ∈ gapBox262 L := mem_gapBox262.mpr hx
    rw [← hxy]
    simpa using hcont x hxbox
  have hcardR : ((gapSet262 (0 : ZMod N) c L).card : ℝ) = ∏ i, (L i : ℝ) := by
    rw [card_gapSet262 hproper]
    push_cast
    rfl
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hbase_nn : 0 ≤ ρ / (2 * Real.pi * (r : ℝ)) := by
    apply div_nonneg hρ
    positivity
  have hq_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hprod : ∏ _i : Fin r, (ρ / (2 * Real.pi * (r : ℝ)) *
        ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ)))) ≤ ∏ i, (L i : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg hbase_nn hq_nn) (fun i _ => hlen i)
  have hconst : ∏ _i : Fin r,
        (ρ / (2 * Real.pi * (r : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ))))
      = (ρ / (2 * Real.pi * (r : ℝ))) ^ r * (N : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    congr 1
    calc ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r
        = (N : ℝ) ^ (((1 : ℝ) / (r : ℝ)) * (r : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      _ = (N : ℝ) ^ (1 : ℝ) := by
          congr 1
          field_simp
      _ = (N : ℝ) := Real.rpow_one _
  rw [hconst] at hprod
  exact ⟨gapSet262 0 c L, 0, c, L, rfl, hproper, hsubset, hLpos,
    hcardR ▸ hprod⟩

/-- **Rank-1 Dirichlet shadow of Prop 7.7 (unconditional)** from the
in-tree Dirichlet box lemma `exists_nsmul_mem_bohrSet_zmod_rpow`:
a proper 1-dimensional progression `progFinset x ell ⊆ Bohr(Γ,ρ)`
(`ell` = Dirichlet length `ell0` truncated at `addOrderOf x - 1`)
with `#P = ell + 1` and the in-tree real bound
`ρ·N^(1/#Γ)/(4π) - 1 ≤ ell0`.  This is the `progdiff` 1-dim shadow
in GAP form; it does not give the rank-`r` bound of Prop 7.7. -/
theorem exists_properAP_in_bohr262 {N : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hN : 2 ≤ N) (hr : 1 ≤ Γ.card) :
    ∃ (x : ZMod N) (ell ell0 : ℕ),
      x ≠ 0 ∧ ell ≤ ell0 ∧ ell < addOrderOf x ∧
      (∀ j : ℕ, j ≤ ell0 → j • x ∈ bohrSet Γ ρ) ∧
      ρ * (N : ℝ) ^ ((1 : ℝ) / (Γ.card : ℝ)) / (4 * Real.pi) - 1 ≤ (ell0 : ℝ) ∧
      Sub98BogolyubovDischarge.progFinset x ell ⊆ bohrSet Γ ρ ∧
      (Sub98BogolyubovDischarge.progFinset x ell).card = ell + 1 ∧
      Sub98BogolyubovDischarge.progFinset x ell =
        gapSet262 (0 : ZMod N) (fun _ : Fin 1 => x) (fun _ => ell + 1) ∧
      IsProperGap262 (0 : ZMod N) (fun _ : Fin 1 => x) (fun _ => ell + 1) := by
  classical
  obtain ⟨K, _hK1, _hKlt, _hKupper, hbound, x, hxne, hprog⟩ :=
    exists_nsmul_mem_bohrSet_zmod_rpow hρ hN hr
  set ell0 : ℕ := ⌊ρ * (K : ℝ) / (2 * Real.pi)⌋₊ with hell0def
  set ell : ℕ := min ell0 (addOrderOf x - 1) with helldef
  have hord_pos : 0 < addOrderOf x := addOrderOf_pos x
  have hell_le : ell ≤ ell0 := min_le_left _ _
  have hell_lt : ell < addOrderOf x :=
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hord_pos (by norm_num))
  have hsubset : Sub98BogolyubovDischarge.progFinset x ell ⊆ bohrSet Γ ρ := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hj' : j ≤ ell := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact hprog j (le_trans hj' hell_le)
  have hcard := Sub98BogolyubovDischarge.card_progFinset_of_lt_addOrderOf hell_lt
  have hgap_eq : Sub98BogolyubovDischarge.progFinset x ell =
      gapSet262 (0 : ZMod N) (fun _ : Fin 1 => x) (fun _ => ell + 1) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' : j ≤ ell := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine mem_gapSet262.mpr ⟨fun _ => j, fun _ => by dsimp only; omega, ?_⟩
      simp [gapEval262]
    · intro hy
      obtain ⟨u, hu, huEq⟩ := mem_gapSet262.mp hy
      have hu0 : u 0 ≤ ell := by
        have h := hu 0
        omega
      have hev : gapEval262 (fun _ : Fin 1 => x) u = (u 0) • x := by
        simp [gapEval262]
      rw [hev] at huEq
      simp only [zero_add] at huEq
      exact Finset.mem_image.mpr
        ⟨u 0, Finset.mem_range.mpr (by omega), huEq⟩
  have hproper : IsProperGap262 (0 : ZMod N) (fun _ : Fin 1 => x)
      (fun _ => ell + 1) := by
    intro u hu v hv huv
    have hu0 : u 0 ∈ Finset.range (ell + 1) :=
      (Fintype.mem_piFinset.mp hu) 0
    have hv0 : v 0 ∈ Finset.range (ell + 1) :=
      (Fintype.mem_piFinset.mp hv) 0
    have hev : ∀ w : Fin 1 → ℕ, gapEval262 (fun _ : Fin 1 => x) w = (w 0) • x := by
      intro w
      simp [gapEval262]
    have heq : (0 : ZMod N) + gapEval262 (fun _ : Fin 1 => x) u =
        (0 : ZMod N) + gapEval262 (fun _ : Fin 1 => x) v := huv
    rw [hev u, hev v] at heq
    simp only [zero_add] at heq
    have h0eq : u 0 = v 0 :=
      Sub98BogolyubovDischarge.nsmul_injOn_range_of_lt_addOrderOf hell_lt
        (u 0) hu0 (v 0) hv0 heq
    funext i
    have hi0 : i = 0 := Fin.eq_zero i
    rw [hi0, h0eq]
  exact ⟨x, ell, ell0, hxne, hell_le, hell_lt, hprog, hbound, hsubset, hcard,
    hgap_eq, hproper⟩

end Erdos787Analytic.Sub285Km7

#print axioms Erdos787Analytic.Sub285Km7.eq_of_modEq_of_abs_lt262
#print axioms Erdos787Analytic.Sub285Km7.isFreimanHom_modMap_of_interval262
#print axioms Erdos787Analytic.Sub285Km7.coord_mem_interval262
#print axioms Erdos787Analytic.Sub285Km7.prop717_safe262
#print axioms Erdos787Analytic.Sub285Km7.prop717_safe_subset262
#print axioms Erdos787Analytic.Sub285Km7.convAvg_ge_of_subset262
#print axioms Erdos787Analytic.Sub285Km7.cor710_counting262
#print axioms Erdos787Analytic.Sub285Km7.cor710_of_isRegular262
#print axioms Erdos787Analytic.Sub285Km7.card_gapSet262
#print axioms Erdos787Analytic.Sub285Km7.prop77_of_dirichlet262
#print axioms Erdos787Analytic.Sub285Km7.exists_properAP_in_bohr262
