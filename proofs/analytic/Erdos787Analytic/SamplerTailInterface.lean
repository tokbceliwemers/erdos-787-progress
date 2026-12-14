import Mathlib

/-!
# Sampler tail interface

This module records the analytic tail input of the relative sampler as an
explicit named hypothesis and derives the combinatorial consequence that is
actually used in §1 of the internally audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, equations (4)-(6)).

`EmpiricalTailMoment w E p K` is the audit's moment consequence (5) of the
Bernstein tail, `E_w ‖E‖_p^p ≤ K^p`, for a finite probability weight `w`.
The proved theorem `half_good_of_tail_moment` is the Markov step (6): when
`2K ≤ ζ`, at least half of the mass satisfies `E ≤ ζ`.  The Bernstein bound
itself is *not* proved here; it enters as the named hypothesis `hmoment`.
-/

namespace Erdos787Analytic

/-- The empirical tail moment bound of the sampler, kept as an explicit
predicate: `∑_ω w ω · E ω ^ p ≤ K ^ p`. -/
def EmpiricalTailMoment {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (E : Ω → ℝ) (p : ℕ) (K : ℝ) : Prop :=
  ∑ ω, w ω * E ω ^ p ≤ K ^ p

/-- Markov step: if the `p`-th moment of the error is at most `K^p` and
`2K ≤ ζ`, then at least half of the weight is good (`E ≤ ζ`). -/
theorem half_good_of_tail_moment
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℝ) (hE : ∀ ω, 0 ≤ E ω)
    {p : ℕ} (hp : 1 ≤ p) {K ζ : ℝ} (hK0 : 0 ≤ K) (hζ : 0 < ζ)
    (hmoment : EmpiricalTailMoment w E p K) (hKζ : 2 * K ≤ ζ) :
    (1 : ℝ) / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω := by
  have hmarkov : (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) * ζ ^ p ≤
      K ^ p := by
    calc
      (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) * ζ ^ p =
          ∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω * ζ ^ p := by
        rw [Finset.sum_mul]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω * E ω ^ p := by
        apply Finset.sum_le_sum
        intro ω hω
        have hlt : ζ < E ω := (Finset.mem_filter.mp hω).2
        have hpow : ζ ^ p ≤ E ω ^ p := pow_le_pow_left₀ hζ.le hlt.le p
        exact mul_le_mul_of_nonneg_left hpow (hw0 ω)
      _ ≤ ∑ ω, w ω * E ω ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => mul_nonneg (hw0 ω) (pow_nonneg (hE ω) p))
      _ ≤ K ^ p := hmoment
  have hsplit : (∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ)
      (fun ω => E ω ≤ ζ) w
    have hnot : (∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω ≤ ζ), w ω) =
        ∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω := by
      apply Finset.sum_congr
      · apply Finset.filter_congr
        intro ω _
        simp [not_le]
      · intro _ _
        rfl
    rw [hnot] at h
    simpa [hw1] using h
  have hKp : K ^ p ≤ (ζ / 2) ^ p := pow_le_pow_left₀ hK0 (by linarith) p
  have hζp : 0 < ζ ^ p := pow_pos hζ p
  have hratio : ((ζ / 2) ^ p) / ζ ^ p = (1 / 2) ^ p := by
    rw [← div_pow]
    congr 1
    field_simp
  have htail : (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) ≤ 1 / 2 := by
    have h1 : (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) * ζ ^ p ≤
        (ζ / 2) ^ p := le_trans hmarkov hKp
    have h2 : (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) ≤
        ((ζ / 2) ^ p) / ζ ^ p := (le_div_iff₀ hζp).mpr h1
    rw [hratio] at h2
    calc
      (∑ ω ∈ Finset.univ.filter (fun ω => ζ < E ω), w ω) ≤ (1 / 2) ^ p := h2
      _ ≤ (1 / 2) ^ 1 := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
      _ = 1 / 2 := by norm_num
  linarith

end Erdos787Analytic
