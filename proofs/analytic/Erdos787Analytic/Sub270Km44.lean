import Erdos787Analytic.Sub266KmSpectral

/-!
# Sub259: KM Lemma 4.4 (density form) and Proposition 4.1(iv)

Scratch only: `C:\Temp\opencode\sub259_km44.lean` (+ report
`C:\Temp\opencode\sub259_km44.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub259_km44.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Paper: Kelley--Meka, arXiv:2302.05537v6, §4.1 (see report for verbatim
statements). This file formalizes, over a general finite abelian group:

* **KM Lemma 4.4 (density form)** `lemma44_density_gen259` (at
  `k = m+1`, from Sub266's general-`k` Lemma 4.2
  `exists_sift_median_gen258`) and its `k ≥ 2` form
  `lemma44_density259`. The density normalizations not in tree as
  real-valued objects are introduced here (§3.1/§3.2 of the paper):
  expectation, `⟨·,·⟩`, `‖·‖_k`, `D^{∧k}`, the density of a subset
  (real form of tree `densityOfSubset`), and cross-correlation `⋆`.
  Key conversions: `starDens_eq259` (`(A⋆A)(x) = |G|/|A|² · R_A⁻(x)`),
  `innerExp_starDens259`, `innerExp_wedgePow_starDens259`,
  the translation identity `sum_pow_div_card259` quoted in the paper
  just before Lemma 4.4, and `one_le_knormPow_starDens259`
  (`‖A⋆A‖_k ≥ 1`, by Cauchy--Schwarz over the shift tuples).
* **KM Proposition 4.1(iv)** — stated in the paper as
  **Proposition 4.8 (Continuation of Proposition 4.1), part (iv)** —
  `weighted_pigeonhole_subset259` (cross-multiplied form, with the
  bonus `0 < h j`) and `weighted_pigeonhole_subset_div259`
  (the literal ratio form `g j / h j ≤ η / τ`).

Nothing here proves or discharges `KMInput230` (Sub230); Lemma 4.4 and
Prop 4.1(iv) are proof-side ingredients of KM Thm 1.2/6.1
(chain: Lem 4.2 (Sub266) → Lem 4.4 (here) → Cor 4.5 → Thm 4.6/4.10
and, via the local variants, Lem 8.4 → Lem 6.6 → Thm 6.1/1.2).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal
open Erdos787Analytic.Sub266KmSpectral

namespace Erdos787Analytic.Sub270Km44

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §0. Cardinal positivity helpers -/

theorem cardG_pos259 : 0 < Fintype.card G := Fintype.card_pos

theorem cardG_posR259 : (0 : ℝ) < (Fintype.card G : ℝ) := by
  exact_mod_cast cardG_pos259 (G := G)

theorem cardG_ne259 : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt cardG_posR259

theorem cardA_posR259 {A : Finset G} (hA : A.Nonempty) :
    (0 : ℝ) < (A.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr hA

theorem cardA_ne259 {A : Finset G} (hA : A.Nonempty) :
    (A.card : ℝ) ≠ 0 := ne_of_gt (cardA_posR259 hA)

/-! ## §1. KM Proposition 4.1(iv) (paper: Proposition 4.8, continuation)

Paper statement (Prop 4.8(iv)): under the hypotheses of Prop 4.1
(nonnegative `gᵢ, hᵢ`, `∑ hᵢ > 0`, `η = (∑ g)/(∑ h)`), if `I ⊆ [m]` and
`τ > 0` satisfy `∑_{i∈I} hᵢ ≥ τ·∑ᵢ hᵢ`, then there is a choice of `j`
with both `gⱼ/hⱼ ≤ η/τ` and `j ∈ I`. Proof in the paper: apply (i) to
the modified sequence `hᵢ' := hᵢ·𝟙(i∈I)`. Here (i) is tree-proved as
`weighted_pigeonhole241` (cross-multiplied), applied to the finset
`I.filter (h · ≠ 0)` (the modified sequence's support; restricting to
`h ≠ 0` also yields the bonus `0 < h j`, hence the literal ratio form). -/

/-- **KM Proposition 4.1(iv) / Proposition 4.8(iv) (subset weighted
pigeonhole)**, cross-multiplied form with the bonus `0 < h j`:
if `I ⊆ s`, `τ > 0` and `τ·∑_{s} h ≤ ∑_{I} h`, some `j ∈ I` has
`0 < h j` and `g j ≤ (η/τ)·h j`, where `η = (∑_{s} g)/(∑_{s} h)`. -/
theorem weighted_pigeonhole_subset259 {ι : Type*} (s I : Finset ι)
    (g h : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hsum : 0 < ∑ i ∈ s, h i) (hIsub : I ⊆ s)
    {τ : ℝ} (hτ : 0 < τ)
    (hlarge : τ * (∑ i ∈ s, h i) ≤ ∑ i ∈ I, h i) :
    ∃ j ∈ I, 0 < h j
      ∧ g j ≤ (((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ) * h j := by
  classical
  -- The support of the modified sequence `hᵢ·𝟙(i∈I)`.
  set Ipos := I.filter (fun i => h i ≠ 0) with hIposdef
  have hIpos_sub_s : Ipos ⊆ s :=
    fun i hi => hIsub (Finset.mem_filter.mp hi).1
  have hsumIpos_eq : (∑ i ∈ Ipos, h i) = ∑ i ∈ I, h i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiI hiNot
    by_contra hne
    exact hiNot (Finset.mem_filter.mpr ⟨hiI, hne⟩)
  have hsumIpos : 0 < ∑ i ∈ Ipos, h i := by
    rw [hsumIpos_eq]
    exact lt_of_lt_of_le (mul_pos hτ hsum) hlarge
  have hgIpos : ∀ i ∈ Ipos, 0 ≤ g i := fun i hi => hg i (hIpos_sub_s hi)
  have hhIpos : ∀ i ∈ Ipos, 0 ≤ h i := fun i hi => hh i (hIpos_sub_s hi)
  obtain ⟨j, hjIpos, hjle⟩ :=
    weighted_pigeonhole241 Ipos g h hgIpos hhIpos hsumIpos
  have hjI : j ∈ I := (Finset.mem_filter.mp hjIpos).1
  have hjne : h j ≠ 0 := (Finset.mem_filter.mp hjIpos).2
  have hjpos : 0 < h j :=
    lt_of_le_of_ne (hh j (hIsub hjI)) (Ne.symm hjne)
  refine ⟨j, hjI, hjpos, ?_⟩
  -- Ratio comparison, as in Sub241 `weighted_pigeonhole_ge241`.
  have hgle : (∑ i ∈ Ipos, g i) ≤ ∑ i ∈ s, g i :=
    Finset.sum_le_sum_of_subset_of_nonneg hIpos_sub_s
      (fun i hi _ => hg i hi)
  have hlarge' : τ * (∑ i ∈ s, h i) ≤ ∑ i ∈ Ipos, h i := by
    rw [hsumIpos_eq]; exact hlarge
  have hratio : (∑ i ∈ Ipos, g i) / (∑ i ∈ Ipos, h i)
      ≤ ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ := by
    have h1 : (∑ i ∈ Ipos, g i) / (∑ i ∈ Ipos, h i)
        ≤ (∑ i ∈ s, g i) / (∑ i ∈ Ipos, h i) := by
      rw [div_le_div_iff₀ hsumIpos hsumIpos]
      exact mul_le_mul_of_nonneg_right hgle hsumIpos.le
    have h2 : (∑ i ∈ s, g i) / (∑ i ∈ Ipos, h i)
        ≤ (∑ i ∈ s, g i) / (τ * (∑ i ∈ s, h i)) :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg hg) (mul_pos hτ hsum) hlarge'
    have heq : (∑ i ∈ s, g i) / (τ * (∑ i ∈ s, h i))
        = ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ := by
      rw [div_div, mul_comm τ]
    exact le_trans h1 (le_trans h2 (le_of_eq heq))
  exact le_trans hjle (mul_le_mul_of_nonneg_right hratio (hh j (hIsub hjI)))

/-- **KM Proposition 4.1(iv) in the paper's literal ratio form**:
some `j ∈ I` has `g j / h j ≤ η/τ` (with `η = (∑ g)/(∑ h)`; the
division is legitimate since the stronger statement gives `0 < h j`,
so the `0/0` case excluded in Prop 4.1(i) does not arise). -/
theorem weighted_pigeonhole_subset_div259 {ι : Type*} (s I : Finset ι)
    (g h : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hsum : 0 < ∑ i ∈ s, h i) (hIsub : I ⊆ s)
    {τ : ℝ} (hτ : 0 < τ)
    (hlarge : τ * (∑ i ∈ s, h i) ≤ ∑ i ∈ I, h i) :
    ∃ j ∈ I, g j / h j ≤ ((∑ i ∈ s, g i) / (∑ i ∈ s, h i)) / τ := by
  obtain ⟨j, hjI, hjpos, hjle⟩ :=
    weighted_pigeonhole_subset259 s I g h hg hh hsum hIsub hτ hlarge
  exact ⟨j, hjI, (div_le_iff₀ hjpos).mpr hjle⟩

/-! ## §2. Density normalizations (KM §3.1--§3.2, real-valued)

Paper §3.1: a density function on a finite set `Ω` is `D ≥ 0` with
`𝔼_{x∈Ω} D(x) = 1`; for `A ⊆ Ω` of size `|A| = δ|Ω|`,
`A(x) := 𝟙_A(x)/δ`; `⟨f,g⟩ := 𝔼_x f(x)g(x)`;
`‖f‖_k := (𝔼_x |f(x)|^k)^{1/k}`. Paper §3.2: convolution
`(f*g)(x) := 𝔼_y f(y) g(x-y)` and cross-correlation
`(f⋆g)(x) := 𝔼_y f(-y) g(x-y)`. The real density `densR259` below is
the real form of the tree's complex `densityOfSubset`
(`densR259_cast_densityOfSubset259`). `knormPow259 f k` is
`‖f‖_k^k`; `knorm259` is `‖f‖_k` itself, and
`wedgePow259 D k x = (D x / ‖D‖_k)^k` is the paper's `D^{∧k}` from
just before Lemma 4.4. -/

/-- Uniform expectation on `G` (KM `𝔼_{x∈G}`). -/
noncomputable def expectReal259 (f : G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x, f x

/-- KM inner product `⟨f,g⟩ = 𝔼_x f(x) g(x)` (§3.1). -/
noncomputable def innerExp259 (f g : G → ℝ) : ℝ :=
  expectReal259 (fun x => f x * g x)

/-- `‖f‖_k^k = 𝔼_x |f(x)|^k` (§3.1). -/
noncomputable def knormPow259 (f : G → ℝ) (k : ℕ) : ℝ :=
  expectReal259 (fun x => |f x| ^ k)

/-- KM `k`-norm `‖f‖_k = (𝔼_x |f(x)|^k)^{1/k}` (§3.1). -/
noncomputable def knorm259 (f : G → ℝ) (k : ℕ) : ℝ :=
  (knormPow259 f k) ^ ((k : ℝ)⁻¹)

/-- KM wedge power `D^{∧k}(x) := (D(x)/‖D‖_k)^k` (notation introduced
just before Lemma 4.4). -/
noncomputable def wedgePow259 (D : G → ℝ) (k : ℕ) (x : G) : ℝ :=
  (D x / knorm259 D k) ^ k

/-- Real density of a subset `A`: `A(x) = 𝟙_A(x)/δ` with
`δ = |A|/|G|`, i.e. `|G|/|A|` on `A` and `0` off `A` (§3.1). -/
noncomputable def densR259 (A : Finset G) : G → ℝ :=
  fun x => if x ∈ A then (Fintype.card G : ℝ) / (A.card : ℝ) else 0

/-- KM cross-correlation `(f⋆g)(x) = 𝔼_y f(-y) g(x-y)` (§3.2). -/
noncomputable def crossCorrR259 (f g : G → ℝ) (x : G) : ℝ :=
  expectReal259 (fun y => f (-y) * g (x - y))

/-- The self-cross-correlation density `A⋆A` of the density of `A`. -/
noncomputable def starDens259 (A : Finset G) : G → ℝ :=
  crossCorrR259 (densR259 A) (densR259 A)

/-- `densR259` cast to `ℂ` is the tree's `densityOfSubset`. -/
theorem densR259_cast_densityOfSubset259 (A : Finset G) (x : G) :
    ((densR259 A x : ℝ) : ℂ) = densityOfSubset A x := by
  unfold densR259 densityOfSubset
  split_ifs <;> simp

theorem knormPow259_nonneg (f : G → ℝ) (k : ℕ) :
    0 ≤ knormPow259 f k := by
  unfold knormPow259 expectReal259
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun x _ => pow_nonneg (abs_nonneg _) _

/-- `(‖f‖_k)^k = ‖f‖_k^k = 𝔼_x|f(x)|^k` for `k ≠ 0`. -/
theorem knorm259_pow (f : G → ℝ) (k : ℕ) (hk : k ≠ 0) :
    (knorm259 f k) ^ k = knormPow259 f k := by
  unfold knorm259
  exact Real.rpow_inv_natCast_pow (knormPow259_nonneg f k) hk

/-! ## §3. The density `A⋆A` in counting terms -/

/-- Symmetry of difference counts: `R_A⁻(-x) = R_A⁻(x)` (swap the pair). -/
theorem rMinus241_neg259 (A : Finset G) (x : G) :
    rMinus241 A (-x) = rMinus241 A x := by
  classical
  unfold rMinus241
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hmem := Finset.mem_product.mp hp'.1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, ?_⟩
    have hne : p.2 - p.1 = -(p.1 - p.2) := by abel
    rw [hne, hp'.2, neg_neg]
  · intro p _ q _ hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    exact Prod.ext h2 h1
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hmem := Finset.mem_product.mp hq'.1
    refine ⟨(q.2, q.1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, ?_⟩
      have hne : q.2 - q.1 = -(q.1 - q.2) := by abel
      rw [hne, hq'.2]
    · simp

/-- **Self-correlation in counting terms**:
`(A⋆A)(x) = (|G|/|A|²)·R_A⁻(x)` for nonempty `A`. Proof: expand the
expectation; the `y`-count is `count_sift241` at `(0, x)`
(Sub241), i.e. `R_A⁻(-x)`, and `R_A⁻(-x) = R_A⁻(x)` by symmetry. -/
theorem starDens_eq259 {A : Finset G} (hA : A.Nonempty) (x : G) :
    starDens259 A x
      = (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * (rMinus241 A x : ℝ) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hc := count_sift241 A 0 x
  simp only [zero_sub] at hc
  rw [rMinus241_neg259] at hc
  have hcR : (∑ y : G, (if -y ∈ A ∧ x - y ∈ A then (1 : ℝ) else 0))
      = (rMinus241 A x : ℝ) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc
    simpa using hcast
  have hterm : ∀ y : G, densR259 A (-y) * densR259 A (x - y)
      = (if -y ∈ A ∧ x - y ∈ A then ((1 : ℝ)) else 0)
        * (((Fintype.card G : ℝ) / (A.card : ℝ)) ^ 2) := by
    intro y
    by_cases h1 : -y ∈ A <;> by_cases h2 : x - y ∈ A
    · have hy : -y ∈ A ∧ x - y ∈ A := ⟨h1, h2⟩
      rw [if_pos hy, pow_two]
      simp [densR259, h1, h2]
    · have hy : ¬ (-y ∈ A ∧ x - y ∈ A) := fun h => h2 h.2
      rw [if_neg hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (-y ∈ A ∧ x - y ∈ A) := fun h => h1 h.1
      rw [if_neg hy]
      simp [densR259, h1, h2]
    · have hy : ¬ (-y ∈ A ∧ x - y ∈ A) := fun h => h1 h.1
      rw [if_neg hy]
      simp [densR259, h1, h2]
  unfold starDens259 crossCorrR259 expectReal259
  rw [Finset.sum_congr rfl (fun y _ => hterm y), ← Finset.sum_mul, hcR]
  field_simp

theorem starDens259_nonneg {A : Finset G} (hA : A.Nonempty) (x : G) :
    0 ≤ starDens259 A x := by
  rw [starDens_eq259 hA x]
  positivity

/-- Grouping pairs by difference: `∑_x R_B⁻(x)·f(x) = ∑_{a,b∈B} f(a−b)`. -/
theorem sum_rMinus_mul259 (B : Finset G) (f : G → ℝ) :
    (∑ x : G, (rMinus241 B x : ℝ) * f x)
      = ∑ a ∈ B, ∑ b ∈ B, f (a - b) := by
  classical
  calc (∑ x : G, (rMinus241 B x : ℝ) * f x)
      = ∑ x : G, ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 - p.2 = x), f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hfib : ((B ×ˢ B).filter (fun p => p.1 - p.2 = x)).card
            = rMinus241 B x := rfl
        rw [hfib]
    _ = ∑ x : G, ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 - p.2 = x),
          f (p.1 - p.2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ B ×ˢ B, f (p.1 - p.2) :=
        Finset.sum_fiberwise_of_maps_to
          (g := fun p : G × G => p.1 - p.2) (s := B ×ˢ B) (t := Finset.univ)
          (fun p _ => Finset.mem_univ _) (fun p => f (p.1 - p.2))
    _ = ∑ a ∈ B, ∑ b ∈ B, f (a - b) :=
        Finset.sum_product' B B (fun a b => f (a - b))

/-- **Inner product with a self-correlation density**:
`⟨B⋆B, f⟩ = (∑_{a,b∈B} f(a−b))/|B|²` — the counting weight of
Lemma 4.2, in density language. -/
theorem innerExp_starDens259 {B : Finset G} (hB : B.Nonempty) (f : G → ℝ) :
    innerExp259 (starDens259 B) f
      = (∑ a ∈ B, ∑ b ∈ B, f (a - b)) / ((B.card : ℝ) ^ 2) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hBne := cardA_ne259 hB
  have hterm : ∀ x : G, starDens259 B x * f x
      = ((Fintype.card G : ℝ) / (B.card : ℝ) ^ 2)
        * ((rMinus241 B x : ℝ) * f x) := by
    intro x
    rw [starDens_eq259 hB x]
    ring
  unfold innerExp259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum,
    sum_rMinus_mul259]
  field_simp

/-- `B⋆B` is a density function: `𝔼_x (B⋆B)(x) = 1`. -/
theorem expectReal_starDens259 {B : Finset G} (hB : B.Nonempty) :
    expectReal259 (starDens259 B) = 1 := by
  have h := innerExp_starDens259 hB (fun _ => (1 : ℝ))
  have hBne := cardA_ne259 hB
  unfold innerExp259 at h
  simp only [mul_one] at h
  have heq : expectReal259 (starDens259 B)
      = (∑ a ∈ B, ∑ b ∈ B, (1 : ℝ)) / ((B.card : ℝ) ^ 2) := h
  rw [heq]
  have hsum : (∑ a ∈ B, ∑ b ∈ B, (1 : ℝ)) = (B.card : ℝ) ^ 2 := by
    simp [pow_two, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  exact div_self (pow_ne_zero 2 hBne)

/-! ## §4. The `(A⋆A)^{∧k}` inner product and the `k`-norm

Paper (just before Lemma 4.4): "`We use the notation
D^{∧k}(x) := (D(x)/‖D‖_k)^k` … We also point out the translation
`∑_{x∈G} R_A⁻(x)^k / |A|^k = |A|^k/|G|^k · ∑_{x∈G} (A⋆A)(x)^k
= |A|^k/|G|^{k-1} · 𝔼_x (A⋆A)(x)^k = δ^k·|G|·‖A⋆A‖_k^k`."
The last equality is `sum_pow_div_card259` below (with
`‖A⋆A‖_k^k` written as `knormPow259`); `one_le_knormPow_starDens259`
is `‖A⋆A‖_k ≥ 1`, i.e. the §3.1 Jensen bullet `‖f‖_k ≥ ‖f‖_1`
specialized to the density `A⋆A` (proved here by Cauchy--Schwarz
over shift tuples via Sub266 identities I/II). -/

/-- `‖A⋆A‖_k^k = |G|^{k-1}·(∑_x R_A⁻(x)^k)/|A|^{2k}` at `k = m+1`. -/
theorem knormPow_starDens259 {A : Finset G} (hA : A.Nonempty) (m : ℕ) :
    knormPow259 (starDens259 A) (m + 1)
      = ((Fintype.card G : ℝ) ^ m
          * (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)))
        / ((A.card : ℝ) ^ (2 * (m + 1))) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hpowN : ((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ (m + 1)
        / (A.card : ℝ) ^ (2 * (m + 1)) := by
    rw [div_pow, ← pow_mul]
  have hterm : ∀ x : G, |starDens259 A x| ^ (m + 1)
      = (((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2) ^ (m + 1))
        * (((rMinus241 A x : ℝ)) ^ (m + 1)) := by
    intro x
    rw [abs_of_nonneg (starDens259_nonneg hA x), starDens_eq259 hA x, mul_pow]
  unfold knormPow259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, hpowN,
    pow_succ]
  have hAne2 : (A.card : ℝ) ^ (2 * (m + 1)) ≠ 0 :=
    pow_ne_zero _ hAne
  field_simp

/-- **Translation identity** (paper, just before Lemma 4.4):
`(∑_x R_A⁻(x)^k)/|A|^k = δ^k·|G|·‖A⋆A‖_k^k` at `k = m+1`,
`δ = |A|/|G|` (with `‖A⋆A‖_k^k = knormPow259 (A⋆A) k`). -/
theorem sum_pow_div_card259 {A : Finset G} (hA : A.Nonempty) (m : ℕ) :
    (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)) / (A.card : ℝ) ^ (m + 1)
      = (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * (Fintype.card G : ℝ) * knormPow259 (starDens259 A) (m + 1) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hNk : (Fintype.card G : ℝ) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ m * (Fintype.card G : ℝ) := pow_succ _ _
  have hak : (A.card : ℝ) ^ (2 * (m + 1))
      = ((A.card : ℝ) ^ (m + 1)) * ((A.card : ℝ) ^ (m + 1)) := by
    rw [← pow_add]
    congr 1
    ring
  rw [knormPow_starDens259 hA m, div_pow, hNk, hak]
  have h1 : ((A.card : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hAne
  have h2 : (Fintype.card G : ℝ) ^ m ≠ 0 := pow_ne_zero _ hNne
  field_simp

/-- **Cauchy--Schwarz over shift tuples**: `(|A|^k)² ≤ |G|^{k-1}·∑_x R_A⁻(x)^k`
at `k = m+1`, from Sub266 identities I (`∑_s|A'(s)| = |A|^k`) and II
(`∑_s|A'(s)|² = ∑_x R_A⁻(x)^k`). -/
theorem sq_card_le259 {A : Finset G} (m : ℕ) :
    ((A.card : ℝ) ^ (m + 1)) ^ 2
      ≤ (Fintype.card G : ℝ) ^ m
        * (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)) := by
  classical
  have hcauchy := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin m → G)))
    (f := fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ))
  have hsum1 : (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ))
      = (A.card : ℝ) ^ (m + 1) := by
    exact_mod_cast sum_card_siftSetGen258 A m
  have hsum2 := sum_sq_siftSetGen258 A m
  have hcard : ((Finset.univ : Finset (Fin m → G)).card : ℝ)
      = (Fintype.card G : ℝ) ^ m := by
    simp
  rw [hsum1, hsum2, hcard] at hcauchy
  exact hcauchy

/-- **`‖A⋆A‖_k ≥ 1`** (so `‖A⋆A‖_k^k ≥ 1`): the `k`-norm of the density
`A⋆A` is at least its `1`-norm `1` (KM §3.1 Jensen bullet), proved
here by `sq_card_le259`. This supplies the second size inequality
`≥ ½δ^k` in Lemma 4.4. -/
theorem one_le_knormPow_starDens259 {A : Finset G} (hA : A.Nonempty)
    (m : ℕ) :
    1 ≤ knormPow259 (starDens259 A) (m + 1) := by
  classical
  have hApos := cardA_posR259 hA
  rw [knormPow_starDens259 hA m,
    le_div_iff₀ (pow_pos hApos _)]
  have heq : (A.card : ℝ) ^ (2 * (m + 1))
      = ((A.card : ℝ) ^ (m + 1)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  rw [heq, one_mul]
  exact sq_card_le259 m

/-- **Wedge inner product in counting terms**:
`⟨(A⋆A)^{∧k}, f⟩ = (∑_x R_A⁻(x)^k f(x))/(∑_x R_A⁻(x)^k)` at `k = m+1`.
Indeed `(A⋆A)^{∧k}(x) = |G|·R_A⁻(x)^k/(∑_y R_A⁻(y)^k)`. -/
theorem innerExp_wedgePow_starDens259 {A : Finset G} (hA : A.Nonempty)
    (m : ℕ) (f : G → ℝ) :
    innerExp259 (wedgePow259 (starDens259 A) (m + 1)) f
      = (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x)
        / (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)) := by
  classical
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hSpos : 0 < ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) :=
    sum_pow_rMinus_pos258 A hA m
  have hSne : (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)) ≠ 0 :=
    ne_of_gt hSpos
  have hknormpow : (knorm259 (starDens259 A) (m + 1)) ^ (m + 1)
      = knormPow259 (starDens259 A) (m + 1) :=
    knorm259_pow _ _ (by simp)
  have hpowc : ((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2) ^ (m + 1)
      = (Fintype.card G : ℝ) ^ (m + 1)
        / (A.card : ℝ) ^ (2 * (m + 1)) := by
    rw [div_pow, ← pow_mul]
  have hwedge : ∀ x : G,
      wedgePow259 (starDens259 A) (m + 1) x
        = (Fintype.card G : ℝ)
          * (((rMinus241 A x : ℝ)) ^ (m + 1))
          / (∑ y : G, ((rMinus241 A y : ℝ)) ^ (m + 1)) := by
    intro x
    unfold wedgePow259
    rw [div_pow, hknormpow, knormPow_starDens259 hA m,
      starDens_eq259 hA x, mul_pow, hpowc, pow_succ]
    have hAne2 : (A.card : ℝ) ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ hAne
    have hNm : (Fintype.card G : ℝ) ^ m ≠ 0 := pow_ne_zero _ hNne
    field_simp
  have hterm : ∀ x : G,
      wedgePow259 (starDens259 A) (m + 1) x * f x
        = (((Fintype.card G : ℝ))
            / (∑ y : G, ((rMinus241 A y : ℝ)) ^ (m + 1)))
          * (((rMinus241 A x : ℝ)) ^ (m + 1) * f x) := by
    intro x
    rw [hwedge x]
    ring
  unfold innerExp259 expectReal259
  rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum]
  field_simp

/-! ## §5. KM Lemma 4.4 (density form)

Paper statement (Lemma 4.4, §4.1): "Consider • a set `A ⊆ G` of size
`|A| = δ|G|`, • a function `f : G → ℝ≥0`, and • an integer `k ≥ 2`.
There is a subset `A' ⊆ A` with `⟨A'⋆A', f⟩ ≤ 2·⟨(A⋆A)^{∧k}, f⟩`
and `|A'|/|G| ≥ ½·δ^k·‖A⋆A‖_k^k ≥ ½·δ^k`."

Proof (paper): Lemma 4.2 (counting) at `k`, rewritten by the §4
conversions above (`innerExp_starDens259`,
`innerExp_wedgePow_starDens259`, `sum_pow_div_card259`,
`one_le_knormPow_starDens259`). Here `k = m+1` (Sub266 convention;
the `k ≥ 2` form is `lemma44_density259`). -/

/-- **KM Lemma 4.4 (density form) at general `k = m+1`**: some shift
tuple `s` gives a sifted `A'(s) ⊆ A` with
`⟨A'(s)⋆A'(s), f⟩ ≤ 2·⟨(A⋆A)^{∧(m+1)}, f⟩` and
`|A'(s)|/|G| ≥ ½·δ^{m+1}·‖A⋆A‖_{m+1}^{m+1} ≥ ½·δ^{m+1}`,
`δ = |A|/|G|` (the last norm power is `knormPow259`). -/
theorem lemma44_density_gen259 (A : Finset G) (hA : A.Nonempty) (m : ℕ)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin m → G,
      siftSetGen258 A s ⊆ A
      ∧ innerExp259 (starDens259 (siftSetGen258 A s)) f
          ≤ 2 * innerExp259 (wedgePow259 (starDens259 A) (m + 1)) f
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (starDens259 A) (m + 1)
        ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨s, hsize_count, hweight_count⟩ :=
    exists_sift_median_gen258 A hA m f hf
  have hNpos := cardG_posR259 (G := G)
  have hNne := cardG_ne259 (G := G)
  have hAne := cardA_ne259 hA
  have hSpos : 0 < ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) :=
    sum_pow_rMinus_pos258 A hA m
  -- The sifted set is nonempty (its counting size bound is positive).
  have hTpos : (0 : ℝ) < (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1))
      / (2 * (A.card : ℝ) ^ (m + 1)) := by
    apply div_pos hSpos
    positivity
  have hcardposR : (0 : ℝ) < ((siftSetGen258 A s).card : ℝ) :=
    lt_of_lt_of_le hTpos hsize_count
  have hB : (siftSetGen258 A s).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hcardposR)
  -- Size target equals the counting size bound divided by `|G|`.
  have htarget_eq : (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * knormPow259 (starDens259 A) (m + 1)
      = ((∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1))
          / (2 * (A.card : ℝ) ^ (m + 1))) / (Fintype.card G : ℝ) := by
    have htrans := (sum_pow_div_card259 hA m).symm
    -- `htrans : δ^(m+1) * |G| * ‖A⋆A‖^(m+1) = (∑ R^(m+1))/|A|^(m+1)`
    have hstep : (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (starDens259 A) (m + 1)
        = ((1 / 2 : ℝ)
            * ((((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
              * (Fintype.card G : ℝ)
              * knormPow259 (starDens259 A) (m + 1)))
          / (Fintype.card G : ℝ) := by
      field_simp
    rw [hstep, htrans]
    have h1 : ((A.card : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ hAne
    field_simp
  have hsize_density : (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
        * knormPow259 (starDens259 A) (m + 1)
      ≤ ((siftSetGen258 A s).card : ℝ) / (Fintype.card G : ℝ) := by
    rw [htarget_eq]
    exact (div_le_div_iff_of_pos_right hNpos).mpr hsize_count
  refine ⟨s, Finset.filter_subset _ _, ?_, hsize_density, ?_⟩
  · -- Weight bound: convert both inner products to counting form.
    calc innerExp259 (starDens259 (siftSetGen258 A s)) f
        = (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
          / (((siftSetGen258 A s).card : ℝ) ^ 2) :=
          innerExp_starDens259 hB f
      _ ≤ 2 * (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x)
          / (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)) :=
          hweight_count
      _ = 2 * innerExp259 (wedgePow259 (starDens259 A) (m + 1)) f := by
          rw [innerExp_wedgePow_starDens259 hA m f, mul_div_assoc]
  · -- Second size bound from `‖A⋆A‖_k^k ≥ 1`.
    have hKge := one_le_knormPow_starDens259 hA m
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ)
        * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1)) := by
      positivity
    have hle : (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1)) * 1
        ≤ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ (m + 1))
          * knormPow259 (starDens259 A) (m + 1) :=
      mul_le_mul_of_nonneg_left hKge hnn
    exact le_trans (by simpa using hle) hsize_density

/-- **KM Lemma 4.4 (density form), paper's `k ≥ 2` shape**:
for `A ⊆ G` nonempty, `|A| = δ|G|` with `δ = |A|/|G|`, `f ≥ 0` and
an integer `k ≥ 2`, there is a subset `A' ⊆ A` with
`⟨A'⋆A', f⟩ ≤ 2·⟨(A⋆A)^{∧k}, f⟩` and
`|A'|/|G| ≥ ½·δ^k·‖A⋆A‖_k^k ≥ ½·δ^k`. -/
theorem lemma44_density259 (A : Finset G) (hA : A.Nonempty)
    (k : ℕ) (hk : 2 ≤ k) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ B : Finset G, B ⊆ A
      ∧ innerExp259 (starDens259 B) f
          ≤ 2 * innerExp259 (wedgePow259 (starDens259 A) k) f
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ k)
          * knormPow259 (starDens259 A) k
        ≤ (B.card : ℝ) / (Fintype.card G : ℝ)
      ∧ (1 / 2 : ℝ)
          * (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ k)
        ≤ (B.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  obtain ⟨s, hsub, hw, hsize, hsize2⟩ :=
    lemma44_density_gen259 A hA (k - 1) f hf
  have hk_eq : k - 1 + 1 = k := by omega
  refine ⟨siftSetGen258 A s, hsub, ?_, ?_, ?_⟩
  · simpa [hk_eq] using hw
  · simpa [hk_eq] using hsize
  · simpa [hk_eq] using hsize2

end Erdos787Analytic.Sub270Km44

#print axioms Erdos787Analytic.Sub270Km44.weighted_pigeonhole_subset259
#print axioms Erdos787Analytic.Sub270Km44.weighted_pigeonhole_subset_div259
#print axioms Erdos787Analytic.Sub270Km44.densR259_cast_densityOfSubset259
#print axioms Erdos787Analytic.Sub270Km44.knorm259_pow
#print axioms Erdos787Analytic.Sub270Km44.rMinus241_neg259
#print axioms Erdos787Analytic.Sub270Km44.starDens_eq259
#print axioms Erdos787Analytic.Sub270Km44.sum_rMinus_mul259
#print axioms Erdos787Analytic.Sub270Km44.innerExp_starDens259
#print axioms Erdos787Analytic.Sub270Km44.expectReal_starDens259
#print axioms Erdos787Analytic.Sub270Km44.knormPow_starDens259
#print axioms Erdos787Analytic.Sub270Km44.sum_pow_div_card259
#print axioms Erdos787Analytic.Sub270Km44.sq_card_le259
#print axioms Erdos787Analytic.Sub270Km44.one_le_knormPow_starDens259
#print axioms Erdos787Analytic.Sub270Km44.innerExp_wedgePow_starDens259
#print axioms Erdos787Analytic.Sub270Km44.lemma44_density_gen259
#print axioms Erdos787Analytic.Sub270Km44.lemma44_density259
