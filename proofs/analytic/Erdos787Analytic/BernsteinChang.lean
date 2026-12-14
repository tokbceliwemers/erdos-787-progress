import Erdos787Analytic.ChangDissociated

/-!
# Bernstein exponential bound and Chang's logarithmic bound

This module proves Chang's bound for a dissociated subset of the large
spectrum of a subset density by Bernstein's exponential argument: for a
dissociated set `σ`, the uniform expectation of
`exp (t * ∑ γ ∈ σ, Re (â γ * γ x))` is at most `∏ γ ∈ σ, cosh (t * |â γ|)`,
because every nonempty signed sum of elements of `σ` is a nontrivial
character, hence is killed by uniform averaging.  Jensen over the subset
and Cauchy--Schwarz then give `∑ γ ∈ σ, |â γ|² ≤ 2 log (|G| / |A|)`.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Scalar Bernstein factor bound: for `|y| ≤ 1`, `exp (s * y)` lies below
the secant line of `exp` on `[-s, s]`. -/
theorem exp_mul_le_cosh_add_sinh_mul {s y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    Real.exp (s * y) ≤ Real.cosh s + y * Real.sinh s := by
  have ha : 0 ≤ (1 + y) / 2 := by linarith
  have hb : 0 ≤ (1 - y) / 2 := by linarith
  have hab : (1 + y) / 2 + (1 - y) / 2 = 1 := by ring
  have h := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (-s)) ha hb hab
  simp only [smul_eq_mul] at h
  have harg : (1 + y) / 2 * s + (1 - y) / 2 * (-s) = s * y := by ring
  rw [harg] at h
  refine le_trans h (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- A character is a signed sum of elements of `σ` if it is a difference of
two disjoint subset sums of `σ`. -/
def SignedSum (σ : Finset (AddChar G ℂ)) (ξ : AddChar G ℂ) : Prop :=
  ∃ P ⊆ σ, ∃ N ⊆ σ, Disjoint P N ∧ ξ = (∑ γ ∈ P, γ) - (∑ γ ∈ N, γ)

theorem signedSum_zero (σ : Finset (AddChar G ℂ)) : SignedSum σ 0 :=
  ⟨∅, by simp, ∅, by simp, by simp, by simp⟩

theorem signedSum_subset {σ τ : Finset (AddChar G ℂ)} (hστ : σ ⊆ τ) {ξ : AddChar G ℂ}
    (h : SignedSum σ ξ) : SignedSum τ ξ := by
  obtain ⟨P, hP, N, hN, hd, hξ⟩ := h
  exact ⟨P, hP.trans hστ, N, hN.trans hστ, hd, hξ⟩

theorem dissociatedSet_of_subset {σ τ : Finset (AddChar G ℂ)} (hτ : DissociatedSet τ)
    (hστ : σ ⊆ τ) : DissociatedSet σ := by
  intro S hS T hT hsum
  exact hτ S (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans hστ)) T
    (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans hστ)) hsum

/-- If `γ0 + ξ` is a signed sum of `σ`, then `ξ` is a signed sum of
`insert γ0 σ` (with `γ0` on the negative side). -/
theorem signedSum_insert_of_add {γ0 : AddChar G ℂ} {σ : Finset (AddChar G ℂ)}
    {ξ : AddChar G ℂ} (hγ0 : γ0 ∉ σ) (h : SignedSum σ (γ0 + ξ)) :
    SignedSum (insert γ0 σ) ξ := by
  obtain ⟨P, hP, N, hN, hd, hξ⟩ := h
  have hγN : γ0 ∉ N := fun hh => hγ0 (hN hh)
  have hγP : γ0 ∉ P := fun hh => hγ0 (hP hh)
  refine ⟨P, hP.trans (Finset.subset_insert γ0 σ), insert γ0 N,
    Finset.insert_subset (Finset.mem_insert_self γ0 σ)
      (hN.trans (Finset.subset_insert γ0 σ)), ?_, ?_⟩
  · rw [Finset.disjoint_insert_right]
    exact ⟨hγP, hd⟩
  · rw [Finset.sum_insert hγN]
    calc ξ = (∑ γ ∈ P, γ) - (∑ γ ∈ N, γ) - γ0 := by rw [← hξ]; abel
      _ = (∑ γ ∈ P, γ) - (γ0 + ∑ γ ∈ N, γ) := by abel

/-- If `ξ - γ0` is a signed sum of `σ`, then `ξ` is a signed sum of
`insert γ0 σ` (with `γ0` on the positive side). -/
theorem signedSum_insert_of_sub {γ0 : AddChar G ℂ} {σ : Finset (AddChar G ℂ)}
    {ξ : AddChar G ℂ} (hγ0 : γ0 ∉ σ) (h : SignedSum σ (ξ - γ0)) :
    SignedSum (insert γ0 σ) ξ := by
  obtain ⟨P, hP, N, hN, hd, hξ⟩ := h
  have hγN : γ0 ∉ N := fun hh => hγ0 (hN hh)
  have hγP : γ0 ∉ P := fun hh => hγ0 (hP hh)
  refine ⟨insert γ0 P,
    Finset.insert_subset (Finset.mem_insert_self γ0 σ)
      (hP.trans (Finset.subset_insert γ0 σ)), N,
    hN.trans (Finset.subset_insert γ0 σ), ?_, ?_⟩
  · rw [Finset.disjoint_insert_left]
    exact ⟨hγN, hd⟩
  · rw [Finset.sum_insert hγP]
    calc ξ = (∑ γ ∈ P, γ) - (∑ γ ∈ N, γ) + γ0 := by rw [← hξ]; abel
      _ = (γ0 + ∑ γ ∈ P, γ) - (∑ γ ∈ N, γ) := by abel

/-- A new element of a dissociated set is not a signed sum of the previous
elements. -/
theorem not_signedSum_self_of_dissociated_insert {γ0 : AddChar G ℂ}
    {σ : Finset (AddChar G ℂ)} (hγ0 : γ0 ∉ σ)
    (hdis : DissociatedSet (insert γ0 σ)) : ¬ SignedSum σ γ0 := by
  rintro ⟨P, hP, N, hN, hd, hξ⟩
  have hγN : γ0 ∉ N := fun hh => hγ0 (hN hh)
  have hsum : (∑ γ ∈ insert γ0 N, γ) = (∑ γ ∈ P, γ) := by
    rw [Finset.sum_insert hγN, hξ]
    abel
  have heq := hdis (insert γ0 N)
    (Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_insert_self γ0 σ)
      (hN.trans (Finset.subset_insert γ0 σ))))
    P (Finset.mem_powerset.mpr (hP.trans (Finset.subset_insert γ0 σ))) hsum
  have hmem : γ0 ∈ P := heq ▸ Finset.mem_insert_self γ0 N
  exact hγ0 (hP hmem)

/-- The negative of a new element of a dissociated set is not a signed sum
of the previous elements. -/
theorem not_signedSum_neg_self_of_dissociated_insert {γ0 : AddChar G ℂ}
    {σ : Finset (AddChar G ℂ)} (hγ0 : γ0 ∉ σ)
    (hdis : DissociatedSet (insert γ0 σ)) : ¬ SignedSum σ (-γ0) := by
  rintro ⟨P, hP, N, hN, hd, hξ⟩
  have hγP : γ0 ∉ P := fun hh => hγ0 (hP hh)
  have h2 : (∑ γ ∈ N, γ) = γ0 + ∑ γ ∈ P, γ := by
    calc (∑ γ ∈ N, γ) = -((∑ γ ∈ P, γ) - (∑ γ ∈ N, γ)) + (∑ γ ∈ P, γ) := by abel
      _ = γ0 + ∑ γ ∈ P, γ := by rw [← hξ, neg_neg]
  have hsum : (∑ γ ∈ insert γ0 P, γ) = (∑ γ ∈ N, γ) := by
    rw [Finset.sum_insert hγP, h2]
  have heq := hdis (insert γ0 P)
    (Finset.mem_powerset.mpr (Finset.insert_subset (Finset.mem_insert_self γ0 σ)
      (hP.trans (Finset.subset_insert γ0 σ))))
    N (Finset.mem_powerset.mpr (hN.trans (Finset.subset_insert γ0 σ))) hsum
  have hmem : γ0 ∈ N := heq ▸ Finset.mem_insert_self γ0 P
  exact hγ0 (hN hmem)

/-- The unit phase of a complex number (with arbitrary value `1` at `0`). -/
noncomputable def bernPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)

theorem norm_bernPhase (z : ℂ) : ‖bernPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [bernPhase, hz]
  · have hnormpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    simp [bernPhase, hz, hnormpos.ne']

theorem norm_mul_bernPhase (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * bernPhase z = z := by
  by_cases hz : z = 0
  · simp [bernPhase, hz]
  · have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr hz).ne'
    rw [bernPhase, if_neg hz]
    field_simp

/-- The real Bernstein majorant function: the product, over `σ`, of the
secant-line factors `cosh (t|a_γ|) + sinh (t|a_γ|) Re (u_γ γ(x))`. -/
noncomputable def bernFactor (a : AddChar G ℂ → ℂ) (t : ℝ)
    (σ : Finset (AddChar G ℂ)) (x : G) : ℝ :=
  ∏ γ ∈ σ, (Real.cosh (t * ‖a γ‖) +
    Real.sinh (t * ‖a γ‖) * (bernPhase (a γ) * γ x).re)

/-- The real trigonometric sum `∑ γ ∈ σ, Re (a_γ γ(x))`. -/
noncomputable def bernFun (a : AddChar G ℂ → ℂ) (σ : Finset (AddChar G ℂ))
    (x : G) : ℝ :=
  ∑ γ ∈ σ, (a γ * γ x).re

/-- Pointwise bound: `exp (t * bernFun)` is at most `bernFactor`. -/
theorem exp_bern_le_bernFactor {a : AddChar G ℂ → ℂ} {t : ℝ}
    {σ : Finset (AddChar G ℂ)} {x : G} :
    Real.exp (t * bernFun a σ x) ≤ bernFactor a t σ x := by
  have h1 : t * bernFun a σ x =
      ∑ γ ∈ σ, (t * ‖a γ‖) * (bernPhase (a γ) * γ x).re := by
    rw [bernFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hRe : (a γ * γ x).re = ‖a γ‖ * (bernPhase (a γ) * γ x).re := by
      have heq : a γ * γ x = ((‖a γ‖ : ℝ) : ℂ) * (bernPhase (a γ) * γ x) := by
        conv_lhs => rw [← norm_mul_bernPhase (a γ)]
        ring
      rw [heq]
      simp [Complex.mul_re]
    rw [hRe]
    ring
  rw [h1, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun γ _ => (Real.exp_pos _).le) (fun γ _ => ?_)
  have hyabs : |(bernPhase (a γ) * γ x).re| ≤ 1 := by
    have h := Complex.abs_re_le_norm (bernPhase (a γ) * γ x)
    rw [norm_mul, norm_bernPhase, AddChar.norm_apply, mul_one] at h
    exact h
  have hle := exp_mul_le_cosh_add_sinh_mul (s := t * ‖a γ‖)
    (y := (bernPhase (a γ) * γ x).re) (abs_le.mp hyabs).1 (abs_le.mp hyabs).2
  refine le_trans hle (le_of_eq ?_)
  ring

/-- Pointwise expansion of the Bernstein factor at an inserted character,
multiplied by an arbitrary character `ξ`. -/
theorem bernFactor_insert_mul_char {a : AddChar G ℂ → ℂ} {t : ℝ}
    {γ0 : AddChar G ℂ} {σ : Finset (AddChar G ℂ)} (hγ0 : γ0 ∉ σ)
    (ξ : AddChar G ℂ) (x : G) :
    ((bernFactor a t (insert γ0 σ) x : ℝ) : ℂ) * ξ x =
      ((Real.cosh (t * ‖a γ0‖) : ℝ) : ℂ) *
          (((bernFactor a t σ x : ℝ) : ℂ) * ξ x) +
        (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 * bernPhase (a γ0)) *
          (((bernFactor a t σ x : ℝ) : ℂ) * (γ0 + ξ) x) +
        (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 *
            (starRingEnd ℂ) (bernPhase (a γ0))) *
          (((bernFactor a t σ x : ℝ) : ℂ) * ((-γ0) + ξ) x) := by
  have hfac : bernFactor a t (insert γ0 σ) x = bernFactor a t σ x *
      (Real.cosh (t * ‖a γ0‖) + Real.sinh (t * ‖a γ0‖) *
        (bernPhase (a γ0) * γ0 x).re) := by
    simp only [bernFactor, Finset.prod_insert hγ0]
    rw [mul_comm]
  have hre : (((bernPhase (a γ0) * γ0 x).re : ℝ) : ℂ) =
      (bernPhase (a γ0) * γ0 x +
        (starRingEnd ℂ) (bernPhase (a γ0) * γ0 x)) / 2 := by
    rw [Complex.ext_iff]
    constructor <;> simp <;> ring
  have hconj : (starRingEnd ℂ) (bernPhase (a γ0) * γ0 x) =
      (starRingEnd ℂ) (bernPhase (a γ0)) * ((-γ0) x) := by
    rw [map_mul]
    congr 1
    rw [AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  have hcoe1 : (γ0 + ξ) x = γ0 x * ξ x := by simp [AddChar.coe_add]
  have hcoe2 : ((-γ0) + ξ) x = (-γ0) x * ξ x := by simp [AddChar.coe_add]
  rw [hfac]
  push_cast
  rw [hre, hconj]
  simp only [Pi.mul_apply]
  ring

/-- Vanishing lemma: if `ξ` is not a signed sum of a dissociated set `σ`,
then the `ξ`-Fourier coefficient of the Bernstein factor over `G` vanishes. -/
theorem sum_bernFactor_mul_char_eq_zero {a : AddChar G ℂ → ℂ} {t : ℝ} :
    ∀ (σ : Finset (AddChar G ℂ)), DissociatedSet σ → ∀ (ξ : AddChar G ℂ),
      ¬ SignedSum σ ξ →
        ∑ x, ((bernFactor a t σ x : ℝ) : ℂ) * ξ x = 0 := by
  intro σ
  induction σ using Finset.induction with
  | empty =>
      intro _ ξ hξ
      have hξ0 : ξ ≠ 0 := by
        intro hh
        apply hξ
        rw [hh]
        exact signedSum_zero ∅
      obtain ⟨y, hy⟩ : ∃ y, ξ y ≠ 1 := by
        by_contra hc
        apply hξ0
        ext z
        have hz := not_exists.mp hc z
        simp only [ne_eq, not_not] at hz
        simp [hz]
      have hS : (∑ x, ξ x) = ξ y * (∑ x, ξ x) := by
        calc (∑ x, ξ x) = ∑ x, ξ (x + y) :=
            (Equiv.sum_comp (Equiv.addRight y) ξ).symm
          _ = ξ y * (∑ x, ξ x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [AddChar.map_add_eq_mul]
            ring
      have h0 : (ξ y - 1) * (∑ x, ξ x) = 0 := by linear_combination -hS
      have hsum0 : (∑ x, ξ x) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd (sub_eq_zero.mp h) hy
        · exact h
      simp [bernFactor, hsum0]
  | insert γ0 σ hγ0 ih =>
      intro hdis ξ hξ
      have hdisσ := dissociatedSet_of_subset hdis (Finset.subset_insert γ0 σ)
      have h1 : ¬ SignedSum σ ξ :=
        fun hh => hξ (signedSum_subset (Finset.subset_insert γ0 σ) hh)
      have h2 : ¬ SignedSum σ (γ0 + ξ) :=
        fun hh => hξ (signedSum_insert_of_add hγ0 hh)
      have h3 : ¬ SignedSum σ ((-γ0) + ξ) := by
        intro hh
        apply hξ
        apply signedSum_insert_of_sub hγ0
        have heq : (-γ0) + ξ = ξ - γ0 := by rw [sub_eq_add_neg, add_comm]
        rw [heq] at hh
        exact hh
      have ih1 := ih hdisσ ξ h1
      have ih2 := ih hdisσ (γ0 + ξ) h2
      have ih3 := ih hdisσ ((-γ0) + ξ) h3
      calc ∑ x, ((bernFactor a t (insert γ0 σ) x : ℝ) : ℂ) * ξ x
          = ∑ x, (((Real.cosh (t * ‖a γ0‖) : ℝ) : ℂ) *
                (((bernFactor a t σ x : ℝ) : ℂ) * ξ x) +
              (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 * bernPhase (a γ0)) *
                (((bernFactor a t σ x : ℝ) : ℂ) * (γ0 + ξ) x) +
              (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 *
                  (starRingEnd ℂ) (bernPhase (a γ0))) *
                (((bernFactor a t σ x : ℝ) : ℂ) * ((-γ0) + ξ) x)) :=
            Finset.sum_congr rfl fun x _ => bernFactor_insert_mul_char hγ0 ξ x
        _ = ((Real.cosh (t * ‖a γ0‖) : ℝ) : ℂ) *
              (∑ x, ((bernFactor a t σ x : ℝ) : ℂ) * ξ x) +
            (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 * bernPhase (a γ0)) *
              (∑ x, ((bernFactor a t σ x : ℝ) : ℂ) * (γ0 + ξ) x) +
            (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 *
                (starRingEnd ℂ) (bernPhase (a γ0))) *
              (∑ x, ((bernFactor a t σ x : ℝ) : ℂ) * ((-γ0) + ξ) x) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 0 := by rw [ih1, ih2, ih3]; simp

/-- Summing the Bernstein factor over `G` gives `|G|` times the product of
the cosh factors, for dissociated `σ`. -/
theorem sum_bernFactor {a : AddChar G ℂ → ℂ} {t : ℝ} :
    ∀ (σ : Finset (AddChar G ℂ)), DissociatedSet σ →
      ∑ x, ((bernFactor a t σ x : ℝ) : ℂ) =
        (Fintype.card G : ℂ) *
          ∏ γ ∈ σ, ((Real.cosh (t * ‖a γ‖) : ℝ) : ℂ) := by
  intro σ
  induction σ using Finset.induction with
  | empty =>
      intro _
      simp [bernFactor]
  | insert γ0 σ hγ0 ih =>
      intro hdis
      have hdisσ := dissociatedSet_of_subset hdis (Finset.subset_insert γ0 σ)
      have ihσ := ih hdisσ
      have hcross1 := sum_bernFactor_mul_char_eq_zero (a := a) (t := t) σ hdisσ γ0
        (not_signedSum_self_of_dissociated_insert hγ0 hdis)
      have hcross2 := sum_bernFactor_mul_char_eq_zero (a := a) (t := t) σ hdisσ (-γ0)
        (not_signedSum_neg_self_of_dissociated_insert hγ0 hdis)
      have hpoint : ∀ x, ((bernFactor a t (insert γ0 σ) x : ℝ) : ℂ) =
          ((Real.cosh (t * ‖a γ0‖) : ℝ) : ℂ) *
              ((bernFactor a t σ x : ℝ) : ℂ) +
            (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 * bernPhase (a γ0)) *
              (((bernFactor a t σ x : ℝ) : ℂ) * γ0 x) +
            (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 *
                (starRingEnd ℂ) (bernPhase (a γ0))) *
              (((bernFactor a t σ x : ℝ) : ℂ) * (-γ0) x) := by
        intro x
        have h := bernFactor_insert_mul_char (a := a) (t := t) hγ0 (0 : AddChar G ℂ) x
        simpa using h
      calc ∑ x, ((bernFactor a t (insert γ0 σ) x : ℝ) : ℂ)
          = ∑ x, (((Real.cosh (t * ‖a γ0‖) : ℝ) : ℂ) *
                ((bernFactor a t σ x : ℝ) : ℂ) +
              (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 * bernPhase (a γ0)) *
                (((bernFactor a t σ x : ℝ) : ℂ) * γ0 x) +
              (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 *
                  (starRingEnd ℂ) (bernPhase (a γ0))) *
                (((bernFactor a t σ x : ℝ) : ℂ) * (-γ0) x)) :=
            Finset.sum_congr rfl fun x _ => hpoint x
        _ = ((Real.cosh (t * ‖a γ0‖) : ℝ) : ℂ) *
              (∑ x, ((bernFactor a t σ x : ℝ) : ℂ)) +
            (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 * bernPhase (a γ0)) *
              (∑ x, ((bernFactor a t σ x : ℝ) : ℂ) * γ0 x) +
            (((Real.sinh (t * ‖a γ0‖) : ℝ) : ℂ) / 2 *
                (starRingEnd ℂ) (bernPhase (a γ0))) *
              (∑ x, ((bernFactor a t σ x : ℝ) : ℂ) * (-γ0) x) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (Fintype.card G : ℂ) *
              ∏ γ ∈ insert γ0 σ, ((Real.cosh (t * ‖a γ‖) : ℝ) : ℂ) := by
            rw [ihσ, hcross1, hcross2, Finset.prod_insert hγ0]
            ring

set_option maxHeartbeats 1200000 in
/-- Bernstein bound summed over `G`: the exponential sum is at most
`|G|` times the product of cosh factors. -/
theorem sum_exp_bern_le {a : AddChar G ℂ → ℂ} {t : ℝ} {σ : Finset (AddChar G ℂ)}
    (hdis : DissociatedSet σ) :
    ∑ x, Real.exp (t * bernFun a σ x) ≤
      (Fintype.card G : ℝ) * ∏ γ ∈ σ, Real.cosh (t * ‖a γ‖) := by
  have hsumC := sum_bernFactor (a := a) (t := t) σ hdis
  have hsumR : ∑ x, bernFactor a t σ x =
      (Fintype.card G : ℝ) * ∏ γ ∈ σ, Real.cosh (t * ‖a γ‖) := by
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre
    have hcast : ((Fintype.card G : ℂ) *
          ∏ γ ∈ σ, ((Real.cosh (t * ‖a γ‖) : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ) * ∏ γ ∈ σ, Real.cosh (t * ‖a γ‖) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re] at hre
    exact hre
  calc ∑ x, Real.exp (t * bernFun a σ x) ≤ ∑ x, bernFactor a t σ x :=
        Finset.sum_le_sum fun x _ => exp_bern_le_bernFactor
    _ = (Fintype.card G : ℝ) * ∏ γ ∈ σ, Real.cosh (t * ‖a γ‖) := hsumR

/-- Finite Jensen bound for `exp (t * ·)` over a nonempty finset. -/
theorem exp_avg_le_avg_exp {A : Finset G} (hA : A.Nonempty) (F : G → ℝ) (t : ℝ) :
    Real.exp (t * ((A.card : ℝ)⁻¹ * ∑ x ∈ A, F x)) ≤
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.exp (t * F x) := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hw : ∀ x ∈ A, 0 ≤ (A.card : ℝ)⁻¹ :=
    fun x _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw1 : (∑ x ∈ A, (A.card : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have h := convexOn_exp.map_sum_le (s := Set.univ) (t := A)
    (w := fun _ => (A.card : ℝ)⁻¹) (p := fun x => t * F x) hw hw1
    (fun x _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have heq : (∑ x ∈ A, (A.card : ℝ)⁻¹ * (t * F x)) =
      t * ((A.card : ℝ)⁻¹ * ∑ x ∈ A, F x) := by
    calc (∑ x ∈ A, (A.card : ℝ)⁻¹ * (t * F x)) =
        ∑ x ∈ A, t * ((A.card : ℝ)⁻¹ * F x) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ = t * (∑ x ∈ A, (A.card : ℝ)⁻¹ * F x) := (Finset.mul_sum ..).symm
      _ = t * ((A.card : ℝ)⁻¹ * ∑ x ∈ A, F x) := by
          congr 1
          rw [Finset.mul_sum]
  have heq2 : (∑ x ∈ A, (A.card : ℝ)⁻¹ * Real.exp (t * F x)) =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.exp (t * F x) := (Finset.mul_sum ..).symm
  rw [heq, heq2] at h
  exact h

/-- The average of `bernFun` over a subset `A` whose Fourier coefficients
are given by `a` equals `∑ γ ∈ σ, ‖a γ‖²`. -/
theorem bernFun_avg_subset {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (a : AddChar G ℂ → ℂ)
    (ha : ∀ γ, a γ = ((A.card : ℂ))⁻¹ * ∑ x ∈ A, (starRingEnd ℂ) (γ x)) :
    (A.card : ℝ)⁻¹ * ∑ x ∈ A, bernFun a σ x = ∑ γ ∈ σ, ‖a γ‖ ^ 2 := by
  have hγsum : ∀ γ, ((A.card : ℂ))⁻¹ * (∑ x ∈ A, γ x) = (starRingEnd ℂ) (a γ) := by
    intro γ
    have h2 := congrArg (starRingEnd ℂ) (ha γ)
    simp only [map_mul, map_inv₀, map_sum, Complex.conj_conj, map_natCast] at h2
    exact h2.symm
  have hper : ∀ γ ∈ σ, (A.card : ℝ)⁻¹ * (∑ x ∈ A, (a γ * γ x).re) = ‖a γ‖ ^ 2 := by
    intro γ _
    have hre : (∑ x ∈ A, (a γ * γ x).re) = (∑ x ∈ A, a γ * γ x).re :=
      (Complex.re_sum A _).symm
    have hsumx : (∑ x ∈ A, a γ * γ x) = a γ * (∑ x ∈ A, γ x) :=
      (Finset.mul_sum ..).symm
    have hcast : ((A.card : ℝ)⁻¹ : ℂ) * (∑ x ∈ A, γ x) =
        (starRingEnd ℂ) (a γ) := by
      push_cast
      exact hγsum γ
    calc (A.card : ℝ)⁻¹ * (∑ x ∈ A, (a γ * γ x).re)
        = (((A.card : ℝ)⁻¹ : ℂ) * (a γ * (∑ x ∈ A, γ x))).re := by
          rw [hre, hsumx]
          simp [Complex.mul_re]
      _ = (a γ * (starRingEnd ℂ) (a γ)).re := by
          congr 1
          calc ((A.card : ℝ)⁻¹ : ℂ) * (a γ * (∑ x ∈ A, γ x)) =
              a γ * (((A.card : ℝ)⁻¹ : ℂ) * (∑ x ∈ A, γ x)) := by ring
            _ = a γ * (starRingEnd ℂ) (a γ) := by rw [hcast]
      _ = ‖a γ‖ ^ 2 := by
          rw [Complex.mul_conj]
          simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc (A.card : ℝ)⁻¹ * ∑ x ∈ A, bernFun a σ x
      = ∑ γ ∈ σ, (A.card : ℝ)⁻¹ * (∑ x ∈ A, (a γ * γ x).re) := by
        rw [Finset.mul_sum]
        have hterm : ∀ x ∈ A, (A.card : ℝ)⁻¹ * bernFun a σ x =
            ∑ γ ∈ σ, (A.card : ℝ)⁻¹ * (a γ * γ x).re := by
          intro x _
          rw [bernFun, Finset.mul_sum]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ γ ∈ σ, ‖a γ‖ ^ 2 := Finset.sum_congr rfl hper

/-- Chang's logarithmic bound for a dissociated set, via Bernstein's
exponential argument: the sum of squared Fourier coefficients of a subset
density over any dissociated set is at most
`2 log (|G| / |A|)`. -/
theorem sum_norm_sq_fourierCoeff_le_two_mul_log {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ) :
    ∑ γ ∈ σ, ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  classical
  set a : AddChar G ℂ → ℂ := fun γ => fourierCoeff (densityOfSubset A) γ with hadef
  have ha : ∀ γ, a γ = ((A.card : ℂ))⁻¹ * ∑ x ∈ A, (starRingEnd ℂ) (γ x) :=
    fun γ => fourierCoeff_densityOfSubset_apply hA γ
  set S1 : ℝ := ∑ γ ∈ σ, ‖a γ‖ ^ 2 with hS1def
  have hcardA : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hcardG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have key : ∀ t : ℝ, 2 * t * S1 ≤
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) + 2 * t ^ 2 * S1 := by
    intro t
    have hJ := exp_avg_le_avg_exp hA (bernFun a σ) t
    rw [bernFun_avg_subset hA a ha, ← hS1def] at hJ
    have hCauchy : (∑ x ∈ A, Real.exp (t * bernFun a σ x)) ^ 2 ≤
        (A.card : ℝ) * ∑ x, Real.exp ((2 * t) * bernFun a σ x) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq A
        (fun x => Real.exp (t * bernFun a σ x)) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hexp : ∀ x, (Real.exp (t * bernFun a σ x)) ^ 2 =
          Real.exp ((2 * t) * bernFun a σ x) := by
        intro x
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hsumexp : (∑ x ∈ A, (Real.exp (t * bernFun a σ x)) ^ 2) =
          ∑ x ∈ A, Real.exp ((2 * t) * bernFun a σ x) :=
        Finset.sum_congr rfl fun x _ => hexp x
      rw [hsumexp] at h1
      refine le_trans h1 ?_
      calc (∑ x ∈ A, Real.exp ((2 * t) * bernFun a σ x)) * (A.card : ℝ)
          = (A.card : ℝ) * (∑ x ∈ A, Real.exp ((2 * t) * bernFun a σ x)) := by ring
        _ ≤ (A.card : ℝ) * ∑ x, Real.exp ((2 * t) * bernFun a σ x) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              (fun x _ _ => (Real.exp_pos _).le))
            (Nat.cast_nonneg (α := ℝ) A.card)
    have hBern2 := sum_exp_bern_le (a := a) (t := 2 * t) hdis
    have hcosh : ∏ γ ∈ σ, Real.cosh ((2 * t) * ‖a γ‖) ≤
        Real.exp (2 * t ^ 2 * S1) := by
      calc ∏ γ ∈ σ, Real.cosh ((2 * t) * ‖a γ‖)
          ≤ ∏ γ ∈ σ, Real.exp (((2 * t) * ‖a γ‖) ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun γ _ => (Real.cosh_pos _).le)
              (fun γ _ => Real.cosh_le_exp_half_sq _)
        _ = Real.exp (∑ γ ∈ σ, ((2 * t) * ‖a γ‖) ^ 2 / 2) :=
            (Real.exp_sum σ _).symm
        _ = Real.exp (2 * t ^ 2 * S1) := by
            congr 1
            rw [hS1def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => by ring
    have hBernSum : ∑ x, Real.exp ((2 * t) * bernFun a σ x) ≤
        (Fintype.card G : ℝ) * Real.exp (2 * t ^ 2 * S1) :=
      le_trans hBern2 (mul_le_mul_of_nonneg_left hcosh (Nat.cast_nonneg _))
    have hsq : (Real.exp (t * S1)) ^ 2 ≤
        ((Fintype.card G : ℝ) / (A.card : ℝ)) * Real.exp (2 * t ^ 2 * S1) := by
      have hJ2 : (Real.exp (t * S1)) ^ 2 ≤
          ((A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.exp (t * bernFun a σ x)) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hJ 2
      refine le_trans hJ2 ?_
      rw [mul_pow]
      refine le_trans (mul_le_mul_of_nonneg_left hCauchy (sq_nonneg _)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hBernSum (Nat.cast_nonneg (α := ℝ) A.card))
        (sq_nonneg _)) ?_
      refine le_of_eq ?_
      field_simp
    have hlog := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_exp, Real.log_mul (div_ne_zero hcardG.ne' hcardA.ne')
      (Real.exp_ne_zero _), Real.log_div hcardG.ne' hcardA.ne', Real.log_exp] at hlog
    rw [Real.log_div hcardG.ne' hcardA.ne']
    simp only [Nat.cast_ofNat] at hlog
    linarith [hlog]
  have hfinal := key (1 / 2)
  linarith [hfinal]

/-- Chang's bound in cardinality form: a dissociated subset of the
`η`-large spectrum has `(card) * η² ≤ 2 log (|G| / |A|)`. -/
theorem card_mul_sq_le_two_mul_log_of_dissociated {A : Finset G} (hA : A.Nonempty)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ) {η : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ γ ∈ σ, η ≤ ‖fourierCoeff (densityOfSubset A) γ‖) :
    (σ.card : ℝ) * η ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  refine le_trans ?_ (sum_norm_sq_fourierCoeff_le_two_mul_log hA hdis)
  calc (σ.card : ℝ) * η ^ 2 = ∑ γ ∈ σ, η ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ σ, ‖fourierCoeff (densityOfSubset A) γ‖ ^ 2 :=
        Finset.sum_le_sum fun γ hγ => pow_le_pow_left₀ hη (hspec γ hγ) 2

/-- Chang's theorem in spanning form: the `η`-large spectrum of a subset
density is contained in the span of a dissociated subset of itself whose
cardinality satisfies `(card) * η² ≤ 2 log (|G| / |A|)`. -/
theorem exists_dissociated_span_largeSpectrum_card_le {A : Finset G} (hA : A.Nonempty)
    {η : ℝ} (hη : 0 ≤ η) :
    ∃ D : Finset (AddChar G ℂ),
      D ⊆ Finset.univ.filter
          (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff (densityOfSubset A) ψ‖) ∧
      DissociatedSet D ∧
      (∀ χ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => η ≤ ‖fourierCoeff (densityOfSubset A) ψ‖),
        χ ∈ AddSubgroup.closure (↑D : Set (AddChar G ℂ))) ∧
      (D.card : ℝ) * η ^ 2 ≤
        2 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  obtain ⟨D, hDsub, hDdis, _, hspan⟩ :=
    largeSpectrum_subset_span_maximal_dissociated (densityOfSubset A) η
  refine ⟨D, hDsub, hDdis, hspan, ?_⟩
  refine card_mul_sq_le_two_mul_log_of_dissociated hA hDdis hη (fun γ hγ => ?_)
  exact (Finset.mem_filter.mp (hDsub hγ)).2

end Erdos787Analytic
