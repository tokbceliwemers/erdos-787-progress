import Mathlib

/-!
# Tuple-counting pigeonhole for the relative sampler shift step

This module formalizes the counting step (7) of §1 of the internally
audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`): given a nonempty finset
`Good` of good tuples and a nonempty finset `B0` of shifts, some translate
tuple `b = a + (s, …, s)` has many shifts `s ∈ B0` with `b - (s, …, s)` good,
by averaging over the fibres of `(a, s) ↦ a + (s, …, s)`.  The ratio form
`exists_shift_tuple_ratio_ge` is the abstract form of the audit's bound
`|T| / |B0| ≥ (1/2) (α₂ / 2)^m`, with the image-size and good-count bounds
supplied as hypotheses.
-/

namespace Erdos787Analytic

open Finset

/-- Average pigeonhole: for a map `φ` on a nonempty finset `s`, some fibre
has cardinality at least `s.card / (image).card`, in the multiplied-out
form `(image).card * (fibre).card ≥ s.card`. -/
theorem exists_card_image_mul_fiber_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} (hs : s.Nonempty) (φ : α → β) :
    ∃ b ∈ s.image φ, (s.card : ℝ) ≤
      ((s.image φ).card : ℝ) * ((s.filter (fun a => φ a = b)).card : ℝ) := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨b0, hb0⟩ := hs.image φ
  have hsum : (∑ b ∈ s.image φ, ((s.filter (fun a => φ a = b)).card : ℝ)) =
      (s.card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_image φ s
    exact_mod_cast hnat.symm
  have hlt : (∑ b ∈ s.image φ,
        ((s.image φ).card : ℝ) * ((s.filter (fun a => φ a = b)).card : ℝ)) <
      ∑ _b ∈ s.image φ, (s.card : ℝ) :=
    Finset.sum_lt_sum (fun b hb => le_of_lt (h b hb)) ⟨b0, hb0, h b0 hb0⟩
  rw [← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- Tuple pigeonhole: some translate `b` of a good tuple by a constant
shift has at least `(Good.card * B0.card) / (image).card` shifts back into
`Good`. -/
theorem exists_shift_tuple_fiber_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m : ℕ} {Good : Finset (Fin m → G)} {B0 : Finset G}
    (hB0 : B0.Nonempty) (hGood : Good.Nonempty) :
    ∃ b ∈ (Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2),
      (Good.card : ℝ) * (B0.card : ℝ) ≤
        (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) *
          ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) := by
  classical
  obtain ⟨b, hb, hfib⟩ := exists_card_image_mul_fiber_ge
    (s := Good ×ˢ B0) (hGood.product hB0) (fun p => fun j => p.1 j + p.2)
  have hfiber : ((Good ×ˢ B0).filter
        (fun p => (fun j => p.1 j + p.2) = b)).card =
      (B0.filter (fun s => (fun j => b j - s) ∈ Good)).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨haG, hsB⟩, hpeq⟩ := hp
      refine ⟨hsB, ?_⟩
      have hsub : (fun j => b j - p.2) = p.1 := by
        funext j
        have hj := congrFun hpeq j
        calc b j - p.2 = (p.1 j + p.2) - p.2 := by rw [hj]
          _ = p.1 j := add_sub_cancel_right _ _
      rw [hsub]
      exact haG
    · intro p hp q hq hpq2
      simp only [Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨_, _⟩, hpeq⟩ := hp
      obtain ⟨⟨_, _⟩, hqeq⟩ := hq
      have hs : p.2 = q.2 := hpq2
      apply Prod.ext
      · funext j
        have h1 := congrFun hpeq j
        have h2 := congrFun hqeq j
        rw [← hs] at h2
        calc p.1 j = b j - p.2 := by rw [← h1]; abel
          _ = q.1 j := by rw [← h2]; abel
      · exact hs
    · intro s hs
      simp only [Finset.mem_filter] at hs
      refine ⟨((fun j => b j - s), s), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hs.2, hs.1⟩, ?_⟩
      funext j
      exact sub_add_cancel _ _
  rw [Finset.card_product] at hfib
  refine ⟨b, hb, ?_⟩
  have hcast : (((Good ×ˢ B0).filter
        (fun p => (fun j => p.1 j + p.2) = b)).card : ℝ) =
      ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) := by
    exact_mod_cast hfiber
  rw [hcast] at hfib
  push_cast at hfib
  exact hfib

/-- Ratio form of the tuple pigeonhole: if the translate image has
cardinality at most `U` and the good set has cardinality at least `V`,
then some translate `b` has a proportion at least `V / U` of its shifts
`B0` landing back in the good set. -/
theorem exists_shift_tuple_ratio_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m : ℕ} {Good : Finset (Fin m → G)} {B0 : Finset G}
    (hB0 : B0.Nonempty) (hGood : Good.Nonempty) {U V : ℝ} (hU : 0 < U)
    (hIm : (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) ≤ U)
    (hGoodV : V ≤ (Good.card : ℝ)) :
    ∃ b ∈ (Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2),
      V / U ≤ ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) /
        (B0.card : ℝ) := by
  classical
  obtain ⟨b, hb, hfib⟩ := exists_shift_tuple_fiber_ge hB0 hGood
  refine ⟨b, hb, ?_⟩
  have hB0pos : (0 : ℝ) < (B0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB0
  rw [div_le_div_iff₀ hU hB0pos]
  have h1 : V * (B0.card : ℝ) ≤ (Good.card : ℝ) * (B0.card : ℝ) :=
    mul_le_mul_of_nonneg_right hGoodV hB0pos.le
  have h2 : (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) *
        ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) ≤
      U * ((B0.filter (fun s => (fun j => b j - s) ∈ Good)).card : ℝ) :=
    mul_le_mul_of_nonneg_right hIm (Nat.cast_nonneg _)
  linarith [h1, hfib, h2]

end Erdos787Analytic
