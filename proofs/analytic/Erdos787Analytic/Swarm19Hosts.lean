import Mathlib

/-!
# Swarm 19: hosts, sum-avoiding subsets, and `M`

## Chosen convention (primary, used consistently below)

The **primary** predicate in this file is the internal, strong, sum-free
convention specified in the task:

`SumAvoidingG A B ↔ B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B`

for `B A : Finset G`, where `G` is an additive commutative group.

* The pair `x = y` is allowed as a potential witness.
* The forbidden sum is required to lie in `B` itself.  The host `A` only
  records the ambient-set condition `B ⊆ A`.
* Consequently `{a}` is internally sum-avoiding iff `a ∈ A ∧ a ≠ 0`; in
  particular `{0}` is **not** internally sum-avoiding.  The empty set is
  always internally sum-avoiding.

The numbers `MG` (and its instances `M` for `ℤ`, `MReal` for `ℝ`) are the
maximum cardinalities for this internal convention.

## Warning: this is not the host convention of §1.1 of the problem file

`problems/asymptotic_problem.md` §1.1, and the existing repository predicate
`IsSumAvoiding`, use the *host* convention: `x ≠ y` are distinct elements of
`B` and `x + y ∉ A`, i.e. `B` is an independent set in the conflict graph
`G_A`.  That different predicate is formalised separately below as
`SumAvoidingHostG`, with maximum `MHostG` (instances `MHost` for `ℤ`).
Do not identify `M` / `MG` with `MHost` / `MHostG`: with the internal
convention `MG` is monotone in the host, whereas the host independence
number need not be monotone (cf. line 23 of the problem file:
`{-1, 0, 1}` versus `{-1, 1}`).

The rational-projection invariance core is the preservation theorem under
injective additive homomorphisms: if `φ : G →+ H` is injective and additive,
then internal (and, separately, host) sum-avoidance of `B ⊆ A` implies the
same for the images `B.image φ ⊆ A.image φ`, with cardinalities preserved.
-/

namespace Erdos787Analytic

open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

/-! ## Primary internal convention: `SumAvoidingG` and `MG` -/

/-- Internal sum-avoidance (primary convention of this file):
`B ⊆ A` and no two (not necessarily distinct) elements of `B` sum to an
element of `B`. -/
def SumAvoidingG (A B : Finset G) : Prop :=
  B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B

/-- The finite candidate family of internally sum-free subsets of `A`. -/
def sumFreeSubsetsG (A : Finset G) : Finset (Finset G) :=
  A.powerset.filter fun B => ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B

theorem mem_sumFreeSubsetsG {A B : Finset G} :
    B ∈ sumFreeSubsetsG A ↔ SumAvoidingG A B := by
  simp only [sumFreeSubsetsG, SumAvoidingG, Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_sumFreeSubsetsG (A : Finset G) : ∅ ∈ sumFreeSubsetsG A :=
  mem_sumFreeSubsetsG.mpr ⟨Finset.empty_subset A, by simp⟩

theorem image_card_sumFreeSubsetsG_nonempty (A : Finset G) :
    ((sumFreeSubsetsG A).image Finset.card).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, empty_mem_sumFreeSubsetsG A, rfl⟩⟩

/-- Maximum cardinality of an internally sum-avoiding subset of `A`,
defined as `Finset.max'` of the cardinalities of the candidate family. -/
def MG (A : Finset G) : ℕ :=
  ((sumFreeSubsetsG A).image Finset.card).max' (image_card_sumFreeSubsetsG_nonempty A)

/-- (d, forward bound) Every internally sum-avoiding `B ⊆ A` has
`B.card ≤ MG A`. -/
theorem le_MG_of_sumAvoidingG {A B : Finset G} (hB : SumAvoidingG A B) :
    B.card ≤ MG A := by
  unfold MG
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨B, mem_sumFreeSubsetsG.mpr hB, rfl⟩

/-- An achiever for `MG`: some internally sum-avoiding `B ⊆ A` has
`B.card = MG A`. -/
theorem exists_sumAvoidingG_card_eq_MG (A : Finset G) :
    ∃ B : Finset G, SumAvoidingG A B ∧ B.card = MG A := by
  have hmem : MG A ∈ (sumFreeSubsetsG A).image Finset.card := by
    unfold MG
    exact Finset.max'_mem _ _
  obtain ⟨B, hB, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨B, mem_sumFreeSubsetsG.mp hB, hcard⟩

/-- `MG A ≤ A.card`. -/
theorem MG_le_card (A : Finset G) : MG A ≤ A.card := by
  obtain ⟨B, hB, hcard⟩ := exists_sumAvoidingG_card_eq_MG A
  calc MG A = B.card := hcard.symm
    _ ≤ A.card := Finset.card_le_card hB.1

/-- (d) Existence formulation for the internal maximum:
there is an internally sum-avoiding `B ⊆ A` with `m ≤ B.card` iff
`m ≤ MG A`. -/
theorem exists_sumAvoidingG_ge_iff_le_MG {A : Finset G} {m : ℕ} :
    (∃ B : Finset G, SumAvoidingG A B ∧ m ≤ B.card) ↔ m ≤ MG A := by
  constructor
  · rintro ⟨B, hB, hm⟩
    exact hm.trans (le_MG_of_sumAvoidingG hB)
  · intro hm
    obtain ⟨B, hB, hcard⟩ := exists_sumAvoidingG_card_eq_MG A
    refine ⟨B, hB, ?_⟩
    rw [hcard]
    exact hm

/-- Monotonicity of `MG` in the host (internal convention only):
`A ⊆ A' → MG A ≤ MG A'`. -/
theorem MG_mono {A A' : Finset G} (hA : A ⊆ A') : MG A ≤ MG A' := by
  obtain ⟨B, hB, hcard⟩ := exists_sumAvoidingG_card_eq_MG A
  have hB' : SumAvoidingG A' B := ⟨hB.1.trans hA, hB.2⟩
  calc MG A = B.card := hcard.symm
    _ ≤ MG A' := le_MG_of_sumAvoidingG hB'

/-! ### (a) Empty set and singletons for the internal convention -/

theorem sumAvoidingG_empty (A : Finset G) : SumAvoidingG A ∅ :=
  ⟨Finset.empty_subset A, by simp⟩

theorem sumAvoidingG_singleton_iff {A : Finset G} {a : G} :
    SumAvoidingG A {a} ↔ a ∈ A ∧ a ≠ 0 := by
  constructor
  · intro h
    refine ⟨Finset.singleton_subset_iff.mp h.1, ?_⟩
    intro ha
    exact h.2 a (Finset.mem_singleton_self a) a (Finset.mem_singleton_self a) (by simp [ha])
  · rintro ⟨haA, ha0⟩
    refine ⟨Finset.singleton_subset_iff.mpr haA, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_singleton] at hx hy hxy
    subst hx
    subst hy
    apply ha0
    have h2 := congrArg (fun t : G => t + -a) hxy
    simpa using h2

theorem sumAvoidingG_singleton_of_ne_zero {A : Finset G} {a : G}
    (haA : a ∈ A) (ha0 : a ≠ 0) : SumAvoidingG A {a} :=
  sumAvoidingG_singleton_iff.mpr ⟨haA, ha0⟩

/-- Under the internal convention `{0}` is never sum-avoiding, even though
the empty set is. -/
theorem not_sumAvoidingG_singleton_zero (A : Finset G) :
    ¬ SumAvoidingG A ({0} : Finset G) := by
  intro h
  exact h.2 0 (Finset.mem_singleton_self 0) 0 (Finset.mem_singleton_self 0) (by simp)

/-! ### (b) Monotonicity under subsets for the internal convention -/

theorem sumAvoidingG_of_subset {A B B' : Finset G}
    (hB : SumAvoidingG A B) (hB' : B' ⊆ B) : SumAvoidingG A B' :=
  ⟨hB'.trans hB.1, fun x hx y hy => hB.2 x (hB' hx) y (hB' hy)⟩

theorem sumAvoidingG_mono_host {A A' B : Finset G}
    (hB : SumAvoidingG A B) (hA : A ⊆ A') : SumAvoidingG A' B :=
  ⟨hB.1.trans hA, hB.2⟩

/-! ### (c) Preservation under injective additive homomorphisms -/

/-- Preservation of internal sum-avoidance under an injective additive
homomorphism `φ : G →+ H`.  This is the rational-projection invariance
core: injectivity reflects `φ x + φ y ∈ B.image φ` back to `x + y ∈ B`. -/
theorem sumAvoidingG_image_addMonoidHom (φ : G →+ H) (hφ : Function.Injective φ)
    {A B : Finset G} (hB : SumAvoidingG A B) :
    SumAvoidingG (A.image φ) (B.image φ) := by
  refine ⟨Finset.image_subset_image hB.1, ?_⟩
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨z, hz, hzφ⟩ := Finset.mem_image.mp huv
  have hzy : z = x + y := by
    apply hφ
    rw [hzφ, map_add]
  exact hB.2 x hx y hy (hzy ▸ hz)

/-- Injective images preserve cardinality, hence the maximum can only
grow under an injective additive homomorphism (internal convention). -/
theorem MG_le_MG_image_addMonoidHom (φ : G →+ H) (hφ : Function.Injective φ)
    (A : Finset G) : MG A ≤ MG (A.image φ) := by
  obtain ⟨B, hB, hcard⟩ := exists_sumAvoidingG_card_eq_MG A
  have hle := le_MG_of_sumAvoidingG (sumAvoidingG_image_addMonoidHom φ hφ hB)
  rwa [Finset.card_image_of_injective B hφ, hcard] at hle

/-! ## Host convention of `asymptotic_problem.md` §1.1: `SumAvoidingHostG`, `MHostG` -/

/-- Host sum-avoidance (the §1.1 convention, kept separate from the primary
internal convention): `B ⊆ A` and no two *distinct* elements of `B` sum to
an element of the host `A`. -/
def SumAvoidingHostG (A B : Finset G) : Prop :=
  B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ∉ A

/-- Candidate family for the host convention. -/
def sumAvoidingHostSubsetsG (A : Finset G) : Finset (Finset G) :=
  A.powerset.filter fun B => ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ∉ A

theorem mem_sumAvoidingHostSubsetsG {A B : Finset G} :
    B ∈ sumAvoidingHostSubsetsG A ↔ SumAvoidingHostG A B := by
  simp only [sumAvoidingHostSubsetsG, SumAvoidingHostG, Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_sumAvoidingHostSubsetsG (A : Finset G) :
    ∅ ∈ sumAvoidingHostSubsetsG A :=
  mem_sumAvoidingHostSubsetsG.mpr ⟨Finset.empty_subset A, by simp⟩

theorem image_card_sumAvoidingHostSubsetsG_nonempty (A : Finset G) :
    ((sumAvoidingHostSubsetsG A).image Finset.card).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, empty_mem_sumAvoidingHostSubsetsG A, rfl⟩⟩

/-- Maximum cardinality for the host convention, i.e. the independence
number `α(G_A)` of §1.1, defined via `Finset.max'`. -/
def MHostG (A : Finset G) : ℕ :=
  ((sumAvoidingHostSubsetsG A).image Finset.card).max'
    (image_card_sumAvoidingHostSubsetsG_nonempty A)

theorem le_MHostG_of_sumAvoidingHostG {A B : Finset G} (hB : SumAvoidingHostG A B) :
    B.card ≤ MHostG A := by
  unfold MHostG
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨B, mem_sumAvoidingHostSubsetsG.mpr hB, rfl⟩

theorem exists_sumAvoidingHostG_card_eq_MHostG (A : Finset G) :
    ∃ B : Finset G, SumAvoidingHostG A B ∧ B.card = MHostG A := by
  have hmem : MHostG A ∈ (sumAvoidingHostSubsetsG A).image Finset.card := by
    unfold MHostG
    exact Finset.max'_mem _ _
  obtain ⟨B, hB, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨B, mem_sumAvoidingHostSubsetsG.mp hB, hcard⟩

theorem MHostG_le_card (A : Finset G) : MHostG A ≤ A.card := by
  obtain ⟨B, hB, hcard⟩ := exists_sumAvoidingHostG_card_eq_MHostG A
  calc MHostG A = B.card := hcard.symm
    _ ≤ A.card := Finset.card_le_card hB.1

/-- Existence formulation for the host maximum. -/
theorem exists_sumAvoidingHostG_ge_iff_le_MHostG {A : Finset G} {m : ℕ} :
    (∃ B : Finset G, SumAvoidingHostG A B ∧ m ≤ B.card) ↔ m ≤ MHostG A := by
  constructor
  · rintro ⟨B, hB, hm⟩
    exact hm.trans (le_MHostG_of_sumAvoidingHostG hB)
  · intro hm
    obtain ⟨B, hB, hcard⟩ := exists_sumAvoidingHostG_card_eq_MHostG A
    refine ⟨B, hB, ?_⟩
    rw [hcard]
    exact hm

theorem sumAvoidingHostG_empty (A : Finset G) : SumAvoidingHostG A ∅ :=
  ⟨Finset.empty_subset A, by simp⟩

/-- Under the host convention every singleton `{a}` with `a ∈ A` is
sum-avoiding, including `{0}`: distinctness of the pair is vacuous. -/
theorem sumAvoidingHostG_singleton {A : Finset G} {a : G} (haA : a ∈ A) :
    SumAvoidingHostG A {a} := by
  refine ⟨Finset.singleton_subset_iff.mpr haA, ?_⟩
  intro x hx y hy hne _
  apply hne
  rw [Finset.mem_singleton] at hx hy
  rw [hx, hy]

theorem sumAvoidingHostG_of_subset {A B B' : Finset G}
    (hB : SumAvoidingHostG A B) (hB' : B' ⊆ B) : SumAvoidingHostG A B' :=
  ⟨hB'.trans hB.1, fun x hx y hy hne => hB.2 x (hB' hx) y (hB' hy) hne⟩

/-- Host shrinking (with `B ⊆ A'`) preserves host sum-avoidance; host
enlargement need not.  Hence no `MHostG_mono` is asserted. -/
theorem sumAvoidingHostG_of_host_subset {A A' B : Finset G}
    (hB : SumAvoidingHostG A B) (hBsub : B ⊆ A') (hAA' : A' ⊆ A) :
    SumAvoidingHostG A' B :=
  ⟨hBsub, fun x hx y hy hne hsum => hB.2 x hx y hy hne (hAA' hsum)⟩

/-- Preservation of host sum-avoidance under an injective additive
homomorphism. -/
theorem sumAvoidingHostG_image_addMonoidHom (φ : G →+ H) (hφ : Function.Injective φ)
    {A B : Finset G} (hB : SumAvoidingHostG A B) :
    SumAvoidingHostG (A.image φ) (B.image φ) := by
  refine ⟨Finset.image_subset_image hB.1, ?_⟩
  intro u hu v hv hne huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  have hxy : x ≠ y := by
    intro hxy
    apply hne
    rw [hxy]
  obtain ⟨a, haA, haφ⟩ := Finset.mem_image.mp huv
  have hay : a = x + y := by
    apply hφ
    rw [haφ, map_add]
  exact hB.2 x hx y hy hxy (hay ▸ haA)

/-! ## Instances for `ℤ` (primary) and `ℝ` -/

/-- Primary internal predicate for integer hosts. -/
abbrev SumAvoiding (A B : Finset ℤ) : Prop := SumAvoidingG A B

/-- Primary internal maximum for integer hosts. -/
abbrev M (A : Finset ℤ) : ℕ := MG A

/-- Primary internal predicate for real hosts. -/
abbrev SumAvoidingReal (A B : Finset ℝ) : Prop := SumAvoidingG A B

/-- Primary internal maximum for real hosts. -/
abbrev MReal (A : Finset ℝ) : ℕ := MG A

/-- Host-convention predicate for integer hosts (§1.1). -/
abbrev SumAvoidingHost (A B : Finset ℤ) : Prop := SumAvoidingHostG A B

/-- Host-convention maximum for integer hosts (§1.1). -/
abbrev MHost (A : Finset ℤ) : ℕ := MHostG A

/-- Host-convention predicate for real hosts (§1.1). -/
abbrev SumAvoidingHostReal (A B : Finset ℝ) : Prop := SumAvoidingHostG A B

/-- Host-convention maximum for real hosts (§1.1). -/
abbrev MHostReal (A : Finset ℝ) : ℕ := MHostG A

theorem sumAvoiding_empty (A : Finset ℤ) : SumAvoiding A ∅ :=
  sumAvoidingG_empty A

theorem sumAvoiding_singleton_of_ne_zero {A : Finset ℤ} {a : ℤ}
    (haA : a ∈ A) (ha0 : a ≠ 0) : SumAvoiding A {a} :=
  sumAvoidingG_singleton_of_ne_zero haA ha0

theorem sumAvoiding_of_subset {A B B' : Finset ℤ}
    (hB : SumAvoiding A B) (hB' : B' ⊆ B) : SumAvoiding A B' :=
  sumAvoidingG_of_subset hB hB'

/-- (d) for integer hosts: existence of a sum-avoiding `B ⊆ A` with
`m ≤ B.card` iff `m ≤ M A` (internal convention). -/
theorem exists_sumAvoiding_ge_iff_le_M {A : Finset ℤ} {m : ℕ} :
    (∃ B : Finset ℤ, SumAvoiding A B ∧ m ≤ B.card) ↔ m ≤ M A :=
  exists_sumAvoidingG_ge_iff_le_MG

theorem le_M_of_sumAvoiding {A B : Finset ℤ} (hB : SumAvoiding A B) :
    B.card ≤ M A :=
  le_MG_of_sumAvoidingG hB

theorem M_le_card (A : Finset ℤ) : M A ≤ A.card :=
  MG_le_card A

theorem M_mono {A A' : Finset ℤ} (hA : A ⊆ A') : M A ≤ M A' :=
  MG_mono hA

/-- The integer-to-real cast as an additive homomorphism, for the
concrete `ℤ → ℝ` instance of injective-hom preservation. -/
def intCastAddHomReal : ℤ →+ ℝ where
  toFun n := (n : ℝ)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem intCastAddHomReal_injective : Function.Injective intCastAddHomReal := by
  intro a b hab
  have hab' : (a : ℝ) = (b : ℝ) := hab
  exact_mod_cast hab'

theorem sumAvoiding_image_intCastToReal {A B : Finset ℤ} (hB : SumAvoiding A B) :
    SumAvoidingReal (A.image intCastAddHomReal) (B.image intCastAddHomReal) :=
  sumAvoidingG_image_addMonoidHom intCastAddHomReal intCastAddHomReal_injective hB

theorem M_le_MReal_image_intCastToReal (A : Finset ℤ) :
    M A ≤ MReal (A.image intCastAddHomReal) :=
  MG_le_MG_image_addMonoidHom intCastAddHomReal intCastAddHomReal_injective A

end Erdos787Analytic
