import Mathlib

/-!
# Configuration extraction

This module formalizes the extraction step at the end of the configuration
count in the internally audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, equation (22) and the
terminal collision estimate (23)).

The configuration count produces a finite set `S` of `k`-tuples that are
midpoint-good.  The terminal collision estimate says at most `binom k 2`
tuples collide in one coordinate, out of `|G|^(k-1)` tuples per pair.  Hence,
if `|S|` exceeds `k^2 |G|^(k-1)`, some tuple in `S` is injective.

The two formalized facts are:

* `card_coord_eq_le`: the equality fiber `{x | x i = x j}` has at most
  `|G|^(k-1)` elements for `i ≠ j` (proved by injecting into the functions on
  the remaining `k-1` coordinates);
* `card_nonInjective_le` and `exists_injective_of_card_gt`: the union bound
  over collision pairs and the resulting extraction.

The 1/13 configuration count itself (the probabilistic lower bound for `S`)
is an analytic input and is not proved here.
-/

namespace Erdos787Analytic

/-- An ordered pair of distinct coordinates. -/
structure CollisionPair (k : ℕ) where
  i : Fin k
  j : Fin k
  hij : i < j
deriving DecidableEq, Fintype

/-- A coordinate-equality fiber has at most `|G|^(k-1)` elements. -/
theorem card_coord_eq_le {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) :
    Fintype.card {x : Fin k → G // x i = x j} ≤ Fintype.card G ^ (k - 1) := by
  have h : Fintype.card {x : Fin k → G // x i = x j} ≤
      Fintype.card ({l : Fin k // l ≠ i} → G) := by
    apply Fintype.card_le_of_injective (fun x l => x.1 l.1)
    intro x y hxy
    apply Subtype.ext
    funext l
    by_cases hl : l = i
    · subst hl
      have hxj : x.1 j = y.1 j := congrFun hxy ⟨j, hij.symm⟩
      rw [x.2, y.2, hxj]
    · exact congrFun hxy ⟨l, hl⟩
  have hcard : Fintype.card ({l : Fin k // l ≠ i} → G) =
      Fintype.card G ^ (k - 1) := by
    rw [Fintype.card_fun]
    have hsub : Fintype.card {l : Fin k // l ≠ i} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hsub]
  rwa [hcard] at h

/-- The number of non-injective `k`-tuples is at most `k^2 |G|^(k-1)`. -/
theorem card_nonInjective_le {G : Type*} [Fintype G] [DecidableEq G] (k : ℕ) :
    Fintype.card {x : Fin k → G // ¬ Function.Injective x} ≤
      k * k * Fintype.card G ^ (k - 1) := by
  have hsurj : Function.Surjective
      (fun q : (p : CollisionPair k) × {x : Fin k → G // x p.i = x p.j} =>
        (⟨q.2.1, by
          intro hinj
          have heq : q.1.i = q.1.j := hinj q.2.2
          exact absurd heq (ne_of_lt q.1.hij)⟩ :
          {x : Fin k → G // ¬ Function.Injective x})) := by
    intro x
    have hx : ¬ Function.Injective x.1 := x.2
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, hxij, hij⟩ := hx
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨⟨⟨i, j, hlt⟩, ⟨x.1, hxij⟩⟩, Subtype.ext rfl⟩
    · exact ⟨⟨⟨j, i, hgt⟩, ⟨x.1, hxij.symm⟩⟩, Subtype.ext rfl⟩
  have hcard : Fintype.card {x : Fin k → G // ¬ Function.Injective x} ≤
      Fintype.card ((p : CollisionPair k) × {x : Fin k → G // x p.i = x p.j}) :=
    Fintype.card_le_of_surjective _ hsurj
  have hdomain :
      Fintype.card ((p : CollisionPair k) × {x : Fin k → G // x p.i = x p.j}) ≤
        k * k * Fintype.card G ^ (k - 1) := by
    have hsum : Fintype.card
        ((p : CollisionPair k) × {x : Fin k → G // x p.i = x p.j}) =
        ∑ p : CollisionPair k,
          Fintype.card {x : Fin k → G // x p.i = x p.j} :=
      Fintype.card_sigma
    have hterm : ∑ p : CollisionPair k,
        Fintype.card {x : Fin k → G // x p.i = x p.j} ≤
        ∑ _p : CollisionPair k, Fintype.card G ^ (k - 1) :=
      Finset.sum_le_sum fun p _ => card_coord_eq_le (ne_of_lt p.hij)
    have hconst : ∑ _p : CollisionPair k, Fintype.card G ^ (k - 1) =
        Fintype.card (CollisionPair k) * Fintype.card G ^ (k - 1) := by
      rw [Finset.sum_const, Finset.card_univ]
      simp
    have hpair : Fintype.card (CollisionPair k) ≤ k * k := by
      calc
        Fintype.card (CollisionPair k) ≤ Fintype.card (Fin k × Fin k) :=
          Fintype.card_le_of_injective (fun p => (p.i, p.j))
            (fun p q h => by
              obtain ⟨i, j, hij⟩ := p
              obtain ⟨i', j', hij'⟩ := q
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rfl)
        _ = k * k := by rw [Fintype.card_prod, Fintype.card_fin]
    calc
      Fintype.card ((p : CollisionPair k) × {x : Fin k → G // x p.i = x p.j})
          = ∑ p : CollisionPair k,
              Fintype.card {x : Fin k → G // x p.i = x p.j} := hsum
      _ ≤ ∑ _p : CollisionPair k, Fintype.card G ^ (k - 1) := hterm
      _ = Fintype.card (CollisionPair k) * Fintype.card G ^ (k - 1) := hconst
      _ ≤ k * k * Fintype.card G ^ (k - 1) :=
        Nat.mul_le_mul_right _ hpair
  exact le_trans hcard hdomain

/-- Collision extraction: a set of `k`-tuples larger than the collision
reserve contains an injective tuple. -/
theorem exists_injective_of_card_gt {G : Type*} [Fintype G] [DecidableEq G]
    {k : ℕ} (S : Finset (Fin k → G))
    (hS : k * k * Fintype.card G ^ (k - 1) < S.card) :
    ∃ x ∈ S, Function.Injective x := by
  by_contra h
  push Not at h
  have hsub : S ⊆ Finset.univ.filter
      (fun x : Fin k → G => ¬ Function.Injective x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h x hx
  have hle1 : S.card ≤ (Finset.univ.filter
      (fun x : Fin k → G => ¬ Function.Injective x)).card :=
    Finset.card_le_card hsub
  have hle2 : (Finset.univ.filter
      (fun x : Fin k → G => ¬ Function.Injective x)).card =
        Fintype.card {x : Fin k → G // ¬ Function.Injective x} := by
    rw [Fintype.card_subtype]
  have hbound := card_nonInjective_le (G := G) k
  omega

end Erdos787Analytic
