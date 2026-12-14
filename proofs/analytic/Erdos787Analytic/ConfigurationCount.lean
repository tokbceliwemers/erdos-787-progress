import Mathlib

/-!
# Sequential configuration count

This module formalizes the probabilistic configuration-count lower bound used
in the internally audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, equation (22)).

The tuples are built coordinate by coordinate.  At step `r`, after a prefix
`y : Fin r → G`, the admissible next coordinates form a set with density
`γ r` in `G` (in the application this is the intersection of the midpoint
witness conditions, whose complement is charged by the uniformization
alternative).  Then the good set has at least `(∏_{r<k} γ r) · |G|^k`
elements.

The formalized statements are:

* `card_goodTuples_succ`: the recursive good set slices over its last
  coordinate, with exactly `#{a | P r y a}` elements over each good prefix;
* `sequential_count_lower`: `(∏_{r<k} γ r) |G|^k ≤ |Good k|` under the
  density hypothesis at every level;
* `configuration_count_lower`: inserting per-level densities `β`, the count
  is at least `∏_{r<j} β_{rj} · |G|^k / 2^k`.

The actual midpoint geometry producing the `β` and the analytic
uniformization input are not formalized here.
-/

namespace Erdos787Analytic

open Classical

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The set of good `k`-tuples for a sequential predicate `P`.
`P r y a` says that `a` may be appended to the prefix `y : Fin r → G`. -/
noncomputable def goodTuples (P : (r : ℕ) → (Fin r → G) → G → Prop) :
    (k : ℕ) → Finset (Fin k → G)
  | 0 => Finset.univ
  | k + 1 =>
      (goodTuples P k).biUnion (fun y =>
        (Finset.univ.filter (fun a => P k y a)).image (fun a => Fin.snoc y a))

/-- Slicing a good set by its last coordinate. -/
theorem card_goodTuples_succ (P : (r : ℕ) → (Fin r → G) → G → Prop) (k : ℕ) :
    (goodTuples P (k + 1)).card =
      ∑ y ∈ goodTuples P k,
        (Finset.univ.filter (fun a => P k y a)).card := by
  rw [goodTuples, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_image_of_injective]
    intro a a' h
    have := congrFun h (Fin.last k)
    simpa using this
  · intro y _ y' _ hne
    show Disjoint
      ((Finset.univ.filter (fun a => P k y a)).image
        (fun a => (Fin.snoc y a : Fin (k + 1) → G)))
      ((Finset.univ.filter (fun a => P k y' a)).image
        (fun a => (Fin.snoc y' a : Fin (k + 1) → G)))
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_filter] at hx hx'
    obtain ⟨a, -, hxa⟩ := hx
    obtain ⟨a', -, hxa'⟩ := hx'
    apply hne
    funext i
    have h1 : (Fin.snoc y a : Fin (k + 1) → G) =
        (Fin.snoc y' a' : Fin (k + 1) → G) := hxa.trans hxa'.symm
    have h2 := congrFun h1 i.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h2
    exact h2

/-- Sequential count: if every good prefix has at least a `γ r` fraction of
all possible extensions, then the good set has at least
`(∏_{r<k} γ r) |G|^k` elements. -/
theorem sequential_count_lower (P : (r : ℕ) → (Fin r → G) → G → Prop)
    (γ : ℕ → ℝ) (k : ℕ)
    (hγ : ∀ r < k, 0 ≤ γ r)
    (hP : ∀ r < k, ∀ y ∈ goodTuples P r,
      γ r * (Fintype.card G : ℝ) ≤
        ((Finset.univ.filter (fun a => P r y a)).card : ℝ)) :
    (∏ r ∈ Finset.range k, γ r) * (Fintype.card G : ℝ) ^ k ≤
      ((goodTuples P k).card : ℝ) := by
  induction k with
  | zero => simp [goodTuples]
  | succ k ih =>
      have ih' := ih (fun r hr => hγ r (by omega))
        (fun r hr y hy => hP r (by omega) y hy)
      have hk := hP k (by omega)
      have hk0 : 0 ≤ γ k := hγ k (by omega)
      have hterm : ∀ y ∈ goodTuples P k,
          γ k * (Fintype.card G : ℝ) ≤
            ((Finset.univ.filter (fun a => P k y a)).card : ℝ) := hk
      have hsum : γ k * (Fintype.card G : ℝ) * ((goodTuples P k).card : ℝ) ≤
          ∑ y ∈ goodTuples P k,
            ((Finset.univ.filter (fun a => P k y a)).card : ℝ) := by
        calc
          γ k * (Fintype.card G : ℝ) * ((goodTuples P k).card : ℝ) =
              ∑ _y ∈ goodTuples P k, γ k * (Fintype.card G : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          _ ≤ ∑ y ∈ goodTuples P k,
                ((Finset.univ.filter (fun a => P k y a)).card : ℝ) :=
            Finset.sum_le_sum hterm
      have hcast : ((goodTuples P (k + 1)).card : ℝ) =
          ∑ y ∈ goodTuples P k,
            ((Finset.univ.filter (fun a => P k y a)).card : ℝ) := by
        rw [card_goodTuples_succ]
        push_cast
        rfl
      have hstep : γ k * (Fintype.card G : ℝ) *
            ((∏ r ∈ Finset.range k, γ r) * (Fintype.card G : ℝ) ^ k) ≤
          γ k * (Fintype.card G : ℝ) * ((goodTuples P k).card : ℝ) :=
        mul_le_mul_of_nonneg_left ih' (mul_nonneg hk0 (Nat.cast_nonneg _))
      calc
        (∏ r ∈ Finset.range (k + 1), γ r) * (Fintype.card G : ℝ) ^ (k + 1) =
            (∏ r ∈ Finset.range k, γ r) * γ k *
              ((Fintype.card G : ℝ) ^ k * (Fintype.card G : ℝ)) := by
          rw [Finset.prod_range_succ, pow_succ]
        _ = γ k * (Fintype.card G : ℝ) *
              ((∏ r ∈ Finset.range k, γ r) * (Fintype.card G : ℝ) ^ k) := by
          ring
        _ ≤ γ k * (Fintype.card G : ℝ) * ((goodTuples P k).card : ℝ) := hstep
        _ ≤ ((goodTuples P (k + 1)).card : ℝ) := by
          rw [hcast]
          exact hsum

/-- Configuration count with per-level densities: if at level `r` every good
prefix has at least `(∏_{j<r} β_{rj}) |G| / 2` admissible extensions, then
the good set has at least `(∏_{r<j} β_{rj}) |G|^k / 2^k` elements. -/
theorem configuration_count_lower (P : (r : ℕ) → (Fin r → G) → G → Prop)
    (β : (r : ℕ) → Fin r → ℝ)
    (hβ0 : ∀ r j, 0 ≤ β r j) (k : ℕ)
    (hP : ∀ r < k, ∀ y ∈ goodTuples P r,
      (∏ j : Fin r, β r j) * (Fintype.card G : ℝ) ≤
        2 * ((Finset.univ.filter (fun a => P r y a)).card : ℝ)) :
    (∏ r ∈ Finset.range k, ∏ j : Fin r, β r j) *
        (Fintype.card G : ℝ) ^ k ≤
      2 ^ k * ((goodTuples P k).card : ℝ) := by
  have hγ : ∀ r < k, 0 ≤ (∏ j : Fin r, β r j) / 2 :=
    fun r _ => div_nonneg (Finset.prod_nonneg fun j _ => hβ0 r j) (by norm_num)
  have hP' : ∀ r < k, ∀ y ∈ goodTuples P r,
      (∏ j : Fin r, β r j) / 2 * (Fintype.card G : ℝ) ≤
        ((Finset.univ.filter (fun a => P r y a)).card : ℝ) := by
    intro r hr y hy
    have := hP r hr y hy
    linarith
  have hmain := sequential_count_lower P
    (fun r => (∏ j : Fin r, β r j) / 2) k hγ hP'
  have hprod : (∏ r ∈ Finset.range k, (∏ j : Fin r, β r j) / 2) =
      (∏ r ∈ Finset.range k, ∏ j : Fin r, β r j) / 2 ^ k := by
    rw [Finset.prod_div_distrib]
    congr 1
    rw [Finset.prod_const, Finset.card_range]
  rw [hprod] at hmain
  have hpow : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) _
  have hkey : (∏ r ∈ Finset.range k, ∏ j : Fin r, β r j) *
      (Fintype.card G : ℝ) ^ k =
      2 ^ k * ((∏ r ∈ Finset.range k, ∏ j : Fin r, β r j) / 2 ^ k *
        (Fintype.card G : ℝ) ^ k) := by
    field_simp
  rw [hkey]
  exact mul_le_mul_of_nonneg_left hmain hpow.le

end Erdos787Analytic
