import Mathlib

/-!
# Sub206: real-to-integer projection reduction for the Erdős 787 host maximum

Scratch only: `C:\Temp\opencode\sub206_rationalproj.lean`.
No `sorry`/`native_decide`. No `lake build` was run.

## Definitions (self-contained; no tree import)

For a host `A` in any `Add`/`DecidableEq` type, `SumFreeWrt206 S A` means
`∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A` (distinct-pair sums avoid `A`), and
`hostMaxGen A` is the maximum card of such an `S ⊆ A`, defined exactly as
`hostMaxOfHost200` in `Sub200Close` but generically (so the same code gives
`hostMaxReal` on `Finset ℝ` and `hostMaxInt` on `Finset ℤ`).  This avoids
importing the `Sub200Close` chain.

## 1. Sign reduction (`hostMax_posPart206_le`, `hostMax_negPart206_le`,
`exists_positive_host206`)

For `a, b` in the positive part, `a + b > 0`, so `a + b ∈ A ↔ a + b ∈ A⁺`;
hence an `A⁺`-sum-free `S` is `A`-sum-free and
`hostMaxReal A⁺ ≤ hostMaxReal A`.  Symmetrically for `A⁻` (sums of two
negatives are negative).  Negating `A⁻` preserves all sum equations, so
`hostMaxReal (image Neg A⁻) = hostMaxReal A⁻ ≤ hostMaxReal A`.
Zero is discarded: `A ⊆ insert 0 (A⁺ ∪ A⁻)`, so
`|A| ≤ |A⁺| + |A⁻| + 1`, the larger sign class `P` satisfies
`P.card = max |A⁺| |A⁻|`, `(|A| - 1) / 2 ≤ P.card` (Nat division) and
`|A| ≤ 2 * P.card + 1`.  (Zero would be in conflict with every other
element of `A`, since `a + 0 = a ∈ A`; removing it is exactly what the
same-sign argument licenses, because pairs inside one sign class never
sum into the other classes or to `0`.)

## 2. Rational functional projection (**proved**, in fact)

The statement isolated during development as the hypothesis
`hExistsFunctional : ∀ P : Finset ℝ, (∀ a ∈ P, 0 < a) → ExistsRationalFunctional206 P`
is **discharged unconditionally** below as
`existsRationalFunctional206_of_positive`.  Here
`ExistsRationalFunctional206 P` asserts the existence of a
`ℚ`-linear `φ : (span ℚ P) →ₗ[ℚ] ℚ` that is positive on every `a ∈ P`,
injective on `P` (pairwise distinct values — linear injectivity on the
whole span is impossible in dimension `> 1`), and preserves/refuses
every equation `a + b = c` (`a,b,c ∈ P`): true equations are automatic
by linearity, false ones are refused by choice of `φ` outside the
finitely many bad kernels `φ(a + b - c) = 0`, `φ(a - b) = 0`.
Proof: a rational point `φ₀` in the positive cone (approximate the
inclusion values of a `ℚ`-basis of `span ℚ P` by rationals;
`exists_positive_rational_functional206`), a direction `d` with
`d v ≠ 0` on every bad vector `v` (Mathlib's finite-union lemma
`Submodule.exists_forall_notMem_of_forall_ne_top`, packaged as
`Module.exists_dual_forall_apply_ne_zero` in
`Mathlib/Algebra/Module/Submodule/Union.lean`), and a sufficiently
small positive rational perturbation `s = ((N : ℚ) + 1)⁻¹` with `N`
exceeding the finitely many bounds `-d a / φ₀ a` and the inverses of
the roots `-φ₀ v / d v`.

Clearing denominators
(`exists_int_host206`): with `D = ∏ a ∈ P, (φ a).den > 0`, every
`D * φ a` is an integer `f a`; `B = P.image f` is a positive integer
host with `|B| = |P|` and `hostMaxInt B = hostMaxReal P`, because
`f` is injective on `P` and `a + b = c ↔ f a + f b = f c` for
`a, b, c ∈ P` (both directions are exactly preservation/refusal).

## 3. Assembly (`bound_le_hostMaxReal206`, plus unconditional
`*_uncond206` corollaries instantiating §2)

From an integer bound `∀ m B, B.card = m → bound m ≤ hostMaxInt B`
one obtains, for every real host `A` of card `n`,
`bound (max |A⁺| |A⁻|) ≤ hostMaxReal A`, and (for monotone `bound`)
`bound ((n - 1) / 2) ≤ hostMaxReal A`.  This is the exact size loss
of the projection: `log ((n-1)/2) = log n - log 2 + o(1)`.
-/

namespace Sub206RationalProj

/-! ## 0. Generic host maximum -/

/-- `S` is sum-avoiding with respect to host `A` (distinct pairs only). -/
def SumFreeWrt206 {α : Type*} [Add α] (S A : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A

/-- The family of `SumFreeWrt206`-subsets of `A` (filter form, as in
`Sub200Close.sumFreeFamilyOfHost200`). -/
noncomputable def sumFreeFamily206 {α : Type*} [DecidableEq α] [Add α]
    (A : Finset α) : Finset (Finset α) :=
  A.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A)

theorem mem_sumFreeFamily206 {α : Type*} [DecidableEq α] [Add α]
    {A S : Finset α} :
    S ∈ sumFreeFamily206 A ↔ S ⊆ A ∧ SumFreeWrt206 S A := by
  simp [sumFreeFamily206, SumFreeWrt206]

theorem empty_mem_sumFreeFamily206 {α : Type*} [DecidableEq α] [Add α]
    (A : Finset α) : ∅ ∈ sumFreeFamily206 A :=
  mem_sumFreeFamily206.mpr
    ⟨Finset.empty_subset A, by simp [SumFreeWrt206]⟩

theorem image_card_nonempty206 {α : Type*} [DecidableEq α] [Add α]
    (A : Finset α) :
    ((sumFreeFamily206 A).image Finset.card).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, empty_mem_sumFreeFamily206 A, rfl⟩⟩

/-- Maximum card of a sum-avoiding subset of the host `A`. -/
noncomputable def hostMaxGen {α : Type*} [DecidableEq α] [Add α]
    (A : Finset α) : ℕ :=
  ((sumFreeFamily206 A).image Finset.card).max' (image_card_nonempty206 A)

theorem card_le_hostMaxGen {α : Type*} [DecidableEq α] [Add α]
    {A S : Finset α} (hsub : S ⊆ A) (hfree : SumFreeWrt206 S A) :
    S.card ≤ hostMaxGen A := by
  unfold hostMaxGen
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨S, mem_sumFreeFamily206.mpr ⟨hsub, hfree⟩, rfl⟩

/-- The maximum is attained. -/
theorem exists_card_eq_hostMaxGen {α : Type*} [DecidableEq α] [Add α]
    (A : Finset α) :
    ∃ S : Finset α, S ⊆ A ∧ SumFreeWrt206 S A ∧ S.card = hostMaxGen A := by
  have hmem : hostMaxGen A ∈ (sumFreeFamily206 A).image Finset.card := by
    unfold hostMaxGen
    exact Finset.max'_mem _ _
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp hmem
  obtain ⟨hsub, hfree⟩ := mem_sumFreeFamily206.mp hS
  exact ⟨S, hsub, hfree, hcard⟩

/-- Real specialization (name required by the paper's `M(A)`). -/
abbrev SumFreeWrtReal206 (S A : Finset ℝ) : Prop := SumFreeWrt206 S A

/-- `M(A)` for `A ⊆ ℝ`: max card of a sum-avoiding subset. -/
noncomputable abbrev hostMaxReal (A : Finset ℝ) : ℕ := hostMaxGen A

/-- Integer specialization. -/
abbrev SumFreeWrtInt206 (S A : Finset ℤ) : Prop := SumFreeWrt206 S A

/-- `M(B)` for `B ⊆ ℤ` (same definition as `Sub200Close.hostMaxOfHost200`). -/
noncomputable abbrev hostMaxInt (B : Finset ℤ) : ℕ := hostMaxGen B

/-! ## 0b. Transfer along sum-equation-preserving maps -/

section Transfer

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Add α] [Add β]
  {f : α → β} {P S : Finset α}

omit [DecidableEq α] in
/-- If `f` is injective on `P` and preserves/refuses all equations
`a + b = c` inside `P` (both directions), then `S ⊆ P` is sum-avoiding
w.r.t. `P` iff its image is sum-avoiding w.r.t. `P.image f`. -/
theorem sumFreeWrt_image_iff (hf : Set.InjOn f P) (hS : S ⊆ P)
    (hsum : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a + b = c ↔ f a + f b = f c) :
    SumFreeWrt206 (S.image f) (P.image f) ↔ SumFreeWrt206 S P := by
  constructor
  · intro hfree a haS b hbS hab hsumMem
    have haP : a ∈ P := hS haS
    have hbP : b ∈ P := hS hbS
    have hne : f a ≠ f b := fun h => hab (hf haP hbP h)
    have hmem : f a + f b ∈ P.image f := by
      refine Finset.mem_image.mpr ⟨a + b, hsumMem, ?_⟩
      exact ((hsum a haP b hbP (a + b) hsumMem).mp rfl).symm
    exact hfree (f a) (Finset.mem_image.mpr ⟨a, haS, rfl⟩)
      (f b) (Finset.mem_image.mpr ⟨b, hbS, rfl⟩) hne hmem
  · intro hfree x hx y hy hne hmem
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hcP, hcEq⟩ := Finset.mem_image.mp hmem
    have haP : a ∈ P := hS haS
    have hbP : b ∈ P := hS hbS
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hEq : a + b = c := (hsum a haP b hbP c hcP).mpr hcEq.symm
    exact hfree a haS b hbS hab (hEq ▸ hcP)

theorem hostMaxGen_le_hostMaxGen_image (hf : Set.InjOn f P)
    (hsum : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a + b = c ↔ f a + f b = f c) :
    hostMaxGen P ≤ hostMaxGen (P.image f) := by
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_card_eq_hostMaxGen P
  have hle := card_le_hostMaxGen (A := P.image f) (S := S.image f)
    (Finset.image_subset_image hSsub)
    ((sumFreeWrt_image_iff hf hSsub hsum).mpr hSfree)
  rwa [Finset.card_image_of_injOn
    (fun a ha b hb h => hf (hSsub ha) (hSsub hb) h), hScard] at hle

theorem hostMaxGen_image_le_hostMaxGen (hf : Set.InjOn f P)
    (hsum : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a + b = c ↔ f a + f b = f c) :
    hostMaxGen (P.image f) ≤ hostMaxGen P := by
  obtain ⟨T, hTsub, hTfree, hTcard⟩ := exists_card_eq_hostMaxGen (P.image f)
  classical
  set S := P.filter (fun a => f a ∈ T) with hSdef
  have himageS : S.image f = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ha).2
    · intro hy
      obtain ⟨a, haP, rfl⟩ := Finset.mem_image.mp (hTsub hy)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haP, hy⟩, rfl⟩
  have hSsub : S ⊆ P := Finset.filter_subset _ _
  have hScard : S.card = T.card := by
    rw [← himageS, Finset.card_image_of_injOn
      (fun a ha b hb h => hf (hSsub ha) (hSsub hb) h)]
  have hSfree : SumFreeWrt206 S P := by
    apply (sumFreeWrt_image_iff hf hSsub hsum).mp
    rwa [himageS]
  have hle := card_le_hostMaxGen hSsub hSfree
  rwa [hScard, hTcard] at hle

/-- **Conflict-graph invariance.** A map injective on `P` preserving and
refusing every `a + b = c` inside `P` satisfies
`hostMaxGen (P.image f) = hostMaxGen P`. -/
theorem hostMaxGen_image_eq (hf : Set.InjOn f P)
    (hsum : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a + b = c ↔ f a + f b = f c) :
    hostMaxGen (P.image f) = hostMaxGen P :=
  le_antisymm (hostMaxGen_image_le_hostMaxGen hf hsum)
    (hostMaxGen_le_hostMaxGen_image hf hsum)

end Transfer

/-! ## 1. Sign reduction for real hosts -/

/-- Positive part of a real host. -/
noncomputable def posPart206 (A : Finset ℝ) : Finset ℝ :=
  A.filter (fun a => 0 < a)

/-- Negative part of a real host. -/
noncomputable def negPart206 (A : Finset ℝ) : Finset ℝ :=
  A.filter (fun a => a < 0)

theorem mem_posPart206 {A : Finset ℝ} {a : ℝ} :
    a ∈ posPart206 A ↔ a ∈ A ∧ 0 < a := by
  simp [posPart206]

theorem mem_negPart206 {A : Finset ℝ} {a : ℝ} :
    a ∈ negPart206 A ↔ a ∈ A ∧ a < 0 := by
  simp [negPart206]

theorem sumFreeWrt_of_posPart206 {S A : Finset ℝ}
    (hS : S ⊆ posPart206 A) (hfree : SumFreeWrt206 S (posPart206 A)) :
    SumFreeWrt206 S A := by
  intro a haS b hbS hab hsumA
  have haPos : 0 < a := (mem_posPart206.mp (hS haS)).2
  have hbPos : 0 < b := (mem_posPart206.mp (hS hbS)).2
  have hsumPos : a + b ∈ posPart206 A :=
    mem_posPart206.mpr ⟨hsumA, by linarith⟩
  exact hfree a haS b hbS hab hsumPos

theorem sumFreeWrt_of_negPart206 {S A : Finset ℝ}
    (hS : S ⊆ negPart206 A) (hfree : SumFreeWrt206 S (negPart206 A)) :
    SumFreeWrt206 S A := by
  intro a haS b hbS hab hsumA
  have haNeg : a < 0 := (mem_negPart206.mp (hS haS)).2
  have hbNeg : b < 0 := (mem_negPart206.mp (hS hbS)).2
  have hsumNeg : a + b ∈ negPart206 A :=
    mem_negPart206.mpr ⟨hsumA, by linarith⟩
  exact hfree a haS b hbS hab hsumNeg

theorem posPart206_subset (A : Finset ℝ) : posPart206 A ⊆ A :=
  Finset.filter_subset _ _

theorem negPart206_subset (A : Finset ℝ) : negPart206 A ⊆ A :=
  Finset.filter_subset _ _

/-- `hostMaxReal A⁺ ≤ hostMaxReal A`: an optimal positive-part set is
sum-avoiding w.r.t. all of `A`, since same-sign sums stay positive. -/
theorem hostMax_posPart206_le (A : Finset ℝ) :
    hostMaxReal (posPart206 A) ≤ hostMaxReal A := by
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_card_eq_hostMaxGen (posPart206 A)
  have hle := card_le_hostMaxGen
    (Finset.Subset.trans hSsub (posPart206_subset A))
    (sumFreeWrt_of_posPart206 hSsub hSfree)
  rwa [hScard] at hle

/-- `hostMaxReal A⁻ ≤ hostMaxReal A` (sums of negatives are negative). -/
theorem hostMax_negPart206_le (A : Finset ℝ) :
    hostMaxReal (negPart206 A) ≤ hostMaxReal A := by
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_card_eq_hostMaxGen (negPart206 A)
  have hle := card_le_hostMaxGen
    (Finset.Subset.trans hSsub (negPart206_subset A))
    (sumFreeWrt_of_negPart206 hSsub hSfree)
  rwa [hScard] at hle

/-- Negation preserves the conflict graph of the negative part. -/
theorem hostMax_negPart_image_neg206 (A : Finset ℝ) :
    hostMaxReal ((negPart206 A).image (fun a : ℝ => -a))
      = hostMaxReal (negPart206 A) := by
  apply hostMaxGen_image_eq
  · intro a _ b _ h
    exact neg_inj.mp h
  · intro a _ b _ c _
    constructor <;> intro h <;> linarith

/-- Exact counting: removing `0` costs at most one element, so
`|A| ≤ |A⁺| + |A⁻| + 1`. -/
theorem card_le_pos_add_neg_add_one206 (A : Finset ℝ) :
    A.card ≤ (posPart206 A).card + (negPart206 A).card + 1 := by
  have hsub : A ⊆ insert 0 (posPart206 A ∪ negPart206 A) := by
    intro a ha
    rcases lt_trichotomy a 0 with h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (mem_negPart206.mpr ⟨ha, h⟩))
    · rw [h]
      exact Finset.mem_insert_self (0 : ℝ) _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (mem_posPart206.mpr ⟨ha, h⟩))
  have hdisj : Disjoint (posPart206 A) (negPart206 A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 : 0 < a := (mem_posPart206.mp ha).2
    have h2 : a < 0 := (mem_negPart206.mp hb).2
    linarith
  calc A.card ≤ (insert 0 (posPart206 A ∪ negPart206 A)).card :=
        Finset.card_le_card hsub
    _ ≤ (posPart206 A ∪ negPart206 A).card + 1 := Finset.card_insert_le _ _
    _ = (posPart206 A).card + (negPart206 A).card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj]

/-- The larger sign class has size `≥ (|A| - 1) / 2` (Nat division). -/
theorem div_two_sub_one_le_max_card206 (A : Finset ℝ) :
    (A.card - 1) / 2 ≤ max (posPart206 A).card (negPart206 A).card := by
  have h := card_le_pos_add_neg_add_one206 A
  have h1 := Nat.le_max_left (posPart206 A).card (negPart206 A).card
  have h2 := Nat.le_max_right (posPart206 A).card (negPart206 A).card
  omega

/-- Packaged sign reduction: some positive real host `P` (either `A⁺`,
or the negation of `A⁻`) has `|P| = max |A⁺| |A⁻|`,
`hostMaxReal P ≤ hostMaxReal A`, `(|A| - 1) / 2 ≤ |P|` and
`|A| ≤ 2 * |P| + 1`. -/
theorem exists_positive_host206 (A : Finset ℝ) :
    ∃ P : Finset ℝ, (∀ a ∈ P, 0 < a)
      ∧ P.card = max (posPart206 A).card (negPart206 A).card
      ∧ hostMaxReal P ≤ hostMaxReal A
      ∧ (A.card - 1) / 2 ≤ P.card
      ∧ A.card ≤ 2 * P.card + 1 := by
  have hcount := card_le_pos_add_neg_add_one206 A
  by_cases hcmp : (negPart206 A).card ≤ (posPart206 A).card
  · refine ⟨posPart206 A, fun _ ha => (mem_posPart206.mp ha).2,
      (max_eq_left hcmp).symm, hostMax_posPart206_le A, ?_, ?_⟩
    · have hm := div_two_sub_one_le_max_card206 A
      rwa [max_eq_left hcmp] at hm
    · have hmax : max (posPart206 A).card (negPart206 A).card
          = (posPart206 A).card := max_eq_left hcmp
      omega
  · have hle : (posPart206 A).card ≤ (negPart206 A).card := by omega
    refine ⟨(negPart206 A).image (fun a : ℝ => -a), ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have : a < 0 := (mem_negPart206.mp ha).2
      linarith
    · rw [Finset.card_image_of_injOn (fun a _ b _ h => neg_inj.mp h)]
      exact (max_eq_right hle).symm
    · rw [hostMax_negPart_image_neg206]
      exact hostMax_negPart206_le A
    · have hm := div_two_sub_one_le_max_card206 A
      rw [max_eq_right hle] at hm
      have hcard : ((negPart206 A).image (fun a : ℝ => -a)).card
          = (negPart206 A).card :=
        Finset.card_image_of_injOn (fun a _ b _ h => neg_inj.mp h)
      rwa [hcard]
    · have hcard : ((negPart206 A).image (fun a : ℝ => -a)).card
          = (negPart206 A).card :=
        Finset.card_image_of_injOn (fun a _ b _ h => neg_inj.mp h)
      rw [hcard]
      have hmax : max (posPart206 A).card (negPart206 A).card
          = (negPart206 A).card := max_eq_right hle
      omega

/-! ## 2. Rational functional and denominator clearing -/

/-- Viewing `a ∈ P` as an element of the rational span of `P`. -/
def spanElt206 {P : Finset ℝ} (a : ℝ) (ha : a ∈ P) :
    ↥(Submodule.span ℚ ((P : Set ℝ))) :=
  ⟨a, Submodule.subset_span (Finset.mem_coe.mpr ha)⟩

theorem spanElt206_add_of_add_eq {P : Finset ℝ} {a b c : ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (h : a + b = c) :
    spanElt206 a ha + spanElt206 b hb = spanElt206 c hc := by
  apply Subtype.ext
  simp [spanElt206, h]

/-- A rational projection of the positive host `P`: `ℚ`-linear `φ` on
`span ℚ P`, strictly positive on `P`, injective on `P`, and refusing
every false equation `a + b = c` (`a, b, c ∈ P`).  True equations are
then automatic by linearity.  Proved to exist for every positive `P`
below (`existsRationalFunctional206_of_positive`). -/
def ExistsRationalFunctional206 (P : Finset ℝ) : Prop :=
  ∃ φ : ↥(Submodule.span ℚ ((P : Set ℝ))) →ₗ[ℚ] ℚ,
    (∀ a (ha : a ∈ P), 0 < φ (spanElt206 a ha)) ∧
    (∀ a (ha : a ∈ P) b (hb : b ∈ P), a ≠ b →
      φ (spanElt206 a ha) ≠ φ (spanElt206 b hb)) ∧
    (∀ a (ha : a ∈ P) b (hb : b ∈ P) c (hc : c ∈ P), a + b ≠ c →
      φ (spanElt206 a ha) + φ (spanElt206 b hb) ≠ φ (spanElt206 c hc))

/-- Uniform small `δ > 0` beating finitely many positive values against
finite sums of absolute rational coefficients. -/
theorem exists_pos_delta206 {ι : Type*} {k : ℕ} (s : Finset ι) (val : ι → ℝ)
    (hval : ∀ i ∈ s, 0 < val i) (w : ι → Fin k → ℚ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, (∑ j, |((w i j : ℚ) : ℝ)|) * δ < val i := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    exact ⟨1, one_pos, by simp⟩
  · set C : ℝ := ∑ i ∈ s, ∑ j, |((w i j : ℚ) : ℝ)| with hCdef
    have hCnn : 0 ≤ C :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hsim : (s.image val).Nonempty := hs.image val
    set m : ℝ := (s.image val).min' hsim with hmdef
    have hmpos : 0 < m := by
      obtain ⟨i, hi, him⟩ := Finset.mem_image.mp (Finset.min'_mem _ hsim)
      rw [hmdef, ← him]
      exact hval i hi
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    refine ⟨m / (C + 1), div_pos hmpos hC1, ?_⟩
    intro i hi
    have hSi_le_C : (∑ j, |((w i j : ℚ) : ℝ)|) ≤ C := by
      rw [hCdef]
      exact Finset.single_le_sum
        (f := fun i => ∑ j, |((w i j : ℚ) : ℝ)|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hi
    have hCδ_lt_m : C * (m / (C + 1)) < m := by
      have hfrac : C / (C + 1) < 1 := (div_lt_one hC1).mpr (by linarith)
      calc C * (m / (C + 1)) = (C / (C + 1)) * m := by ring
        _ < 1 * m := mul_lt_mul_of_pos_right hfrac hmpos
        _ = m := one_mul m
    have hm_le : m ≤ val i :=
      Finset.min'_le (s.image val) (val i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    calc (∑ j, |((w i j : ℚ) : ℝ)|) * (m / (C + 1))
        ≤ C * (m / (C + 1)) :=
          mul_le_mul_of_nonneg_right hSi_le_C (div_pos hmpos hC1).le
      _ < m := hCδ_lt_m
      _ ≤ val i := hm_le

/-- A rational functional on `span ℚ P` strictly positive on the finite
positive set `P`: approximate the inclusion values `b j` (in a rational
basis) by rationals `t j` closely enough. -/
theorem exists_positive_rational_functional206 {P : Finset ℝ}
    (hpos : ∀ a ∈ P, 0 < a) :
    ∃ φ0 : ↥(Submodule.span ℚ ((P : Set ℝ))) →ₗ[ℚ] ℚ,
      ∀ a (ha : a ∈ P), 0 < φ0 (spanElt206 a ha) := by
  classical
  set b := Module.finBasis ℚ ↥(Submodule.span ℚ ((P : Set ℝ))) with hbdef
  set coord : ℝ → Fin (Module.finrank ℚ ↥(Submodule.span ℚ ((P : Set ℝ)))) → ℚ :=
    fun a j => if ha : a ∈ P then b.equivFun (spanElt206 a ha) j else 0 with hcoorddef
  have hcoord : ∀ a (ha : a ∈ P) j,
      coord a j = b.equivFun (spanElt206 a ha) j := by
    intro a ha j
    simp [hcoorddef, ha]
  set e : Fin (Module.finrank ℚ ↥(Submodule.span ℚ ((P : Set ℝ)))) → ℝ :=
    fun j => ((b j : ↥(Submodule.span ℚ ((P : Set ℝ)))) : ℝ) with hedef
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_delta206 P id hpos coord
  have hexq : ∀ j, ∃ t : ℚ, |e j - (t : ℝ)| < δ :=
    fun j => exists_rat_near (e j) hδpos
  choose t ht using hexq
  set φ0 := b.constr ℚ t with hφ0def
  refine ⟨φ0, ?_⟩
  intro a ha
  have hcastφ : (((φ0 (spanElt206 a ha) : ℚ)) : ℝ)
      = ∑ j, ((coord a j : ℚ) : ℝ) * (t j : ℝ) := by
    have h1 : φ0 (spanElt206 a ha)
        = ∑ j, b.equivFun (spanElt206 a ha) j • t j :=
      b.constr_apply_fintype ℚ t _
    rw [h1]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoord a ha j]
    simp [smul_eq_mul]
  have hreal : a = ∑ j, ((coord a j : ℚ) : ℝ) * e j := by
    have hV : (∑ j, b.equivFun (spanElt206 a ha) j • b j) = spanElt206 a ha :=
      b.sum_equivFun _
    calc a = (((∑ j, b.equivFun (spanElt206 a ha) j • b j :
        ↥(Submodule.span ℚ ((P : Set ℝ)))) : ℝ)) := by
          rw [hV]
          rfl
      _ = ∑ j, ((b.equivFun (spanElt206 a ha) j : ℚ) : ℝ) * e j := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, hedef]
      _ = ∑ j, ((coord a j : ℚ) : ℝ) * e j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcoord a ha j]
  have hbounda : (∑ j, |((coord a j : ℚ) : ℝ)|) * δ < a := hδ a ha
  have hdiff_abs_lt : |(((φ0 (spanElt206 a ha) : ℚ)) : ℝ) - a| < a := by
    have hdiff_eq : (((φ0 (spanElt206 a ha) : ℚ)) : ℝ) - a
        = ∑ j, ((coord a j : ℚ) : ℝ) * ((t j : ℝ) - e j) := by
      rw [hcastφ]
      nth_rewrite 2 [hreal]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hterm : ∀ j : Fin (Module.finrank ℚ ↥(Submodule.span ℚ ((P : Set ℝ)))),
        |((coord a j : ℚ) : ℝ)| * |(t j : ℝ) - e j|
          ≤ |((coord a j : ℚ) : ℝ)| * δ := by
      intro j
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_sub_comm]
      exact (ht j).le
    calc |(((φ0 (spanElt206 a ha) : ℚ)) : ℝ) - a|
        = |∑ j, ((coord a j : ℚ) : ℝ) * ((t j : ℝ) - e j)| := by
          rw [hdiff_eq]
      _ ≤ ∑ j, |((coord a j : ℚ) : ℝ) * ((t j : ℝ) - e j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |((coord a j : ℚ) : ℝ)| * |(t j : ℝ) - e j| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul]
      _ ≤ ∑ j, |((coord a j : ℚ) : ℝ)| * δ :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j, |((coord a j : ℚ) : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
      _ < a := hbounda
  have hcastpos : (0 : ℝ) < (((φ0 (spanElt206 a ha) : ℚ)) : ℝ) := by
    have h := (abs_lt.mp hdiff_abs_lt).1
    linarith
  exact_mod_cast hcastpos

/-- Index type of the "bad" vectors in `span ℚ P`: false equations
`a + b ≠ c` and distinct pairs `a ≠ b`. -/
abbrev BadIdx206 (P : Finset ℝ) : Type :=
  {x : ↥P × ↥P × ↥P // (x.1 : ℝ) + (x.2.1 : ℝ) ≠ (x.2.2 : ℝ)}
    ⊕ {x : ↥P × ↥P // (x.1 : ℝ) ≠ (x.2 : ℝ)}

/-- The bad vector attached to an index: `a + b - c` or `a - b`. -/
noncomputable def badVec206 {P : Finset ℝ} (j : BadIdx206 P) :
    ↥(Submodule.span ℚ ((P : Set ℝ))) :=
  match j with
  | Sum.inl t =>
      spanElt206 (t.1.1 : ℝ) t.1.1.2 + spanElt206 (t.1.2.1 : ℝ) t.1.2.1.2
        - spanElt206 (t.1.2.2 : ℝ) t.1.2.2.2
  | Sum.inr p =>
      spanElt206 (p.1.1 : ℝ) p.1.1.2 - spanElt206 (p.1.2 : ℝ) p.1.2.2

theorem badVec206_ne_zero {P : Finset ℝ} (j : BadIdx206 P) :
    badVec206 j ≠ 0 := by
  rcases j with t | p
  · intro h
    have hval := congrArg (fun v : ↥(Submodule.span ℚ ((P : Set ℝ))) => (v : ℝ)) h
    simp [badVec206, spanElt206] at hval
    exact t.2 (by linarith)
  · intro h
    have hval := congrArg (fun v : ↥(Submodule.span ℚ ((P : Set ℝ))) => (v : ℝ)) h
    simp [badVec206, spanElt206] at hval
    exact p.2 (by linarith)

/-- **Unconditional rational functional.** For every finite positive
real host `P` there is a `ℚ`-linear `φ` on `span ℚ P`, positive and
injective on `P`, refusing every false equation `a + b = c` in `P`.

Proof: take a rational point `φ₀` in the positive cone
(`exists_positive_rational_functional206`), a direction `d` with
`d v ≠ 0` on every bad vector `v` (`Module.exists_dual_forall_apply_ne_zero`,
the finite-union-of-subspaces route), and a sufficiently small
positive rational `s = ((N : ℚ) + 1)⁻¹` chosen (via a natural bound
`N` exceeding finitely many rational bounds) so that `φ₀ + s • d`
stays positive and avoids every root `-φ₀ v / d v`. -/
theorem existsRationalFunctional206_of_positive {P : Finset ℝ}
    (hpos : ∀ a ∈ P, 0 < a) : ExistsRationalFunctional206 P := by
  classical
  obtain ⟨φ0, hφ0pos⟩ := exists_positive_rational_functional206 hpos
  obtain ⟨d, hd⟩ := Module.exists_dual_forall_apply_ne_zero
    (K := ℚ) (M := ↥(Submodule.span ℚ ((P : Set ℝ))))
    (badVec206 (P := P)) (fun j => badVec206_ne_zero j)
  set T1 : Finset ℚ := P.attach.image
    (fun a : ↥P => -d (spanElt206 a.1 a.2) / φ0 (spanElt206 a.1 a.2)) with hT1def
  set T2 : Finset ℚ := Finset.univ.image
    (fun j : BadIdx206 P => (-φ0 (badVec206 j) / d (badVec206 j))⁻¹) with hT2def
  set T : Finset ℚ := T1 ∪ T2 with hTdef
  set M : ℚ := ∑ x ∈ T, |x| with hMdef
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hTlt : ∀ x ∈ T, x < (N : ℚ) := by
    intro x hx
    refine lt_of_le_of_lt ?_ hN
    refine le_trans (le_abs_self x) ?_
    exact Finset.single_le_sum (f := fun x : ℚ => |x|) (fun i _ => abs_nonneg i) hx
  set s : ℚ := ((N : ℚ) + 1)⁻¹ with hsdef
  have hNnn : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  have hspos : 0 < s := inv_pos.mpr (by linarith)
  set φ : ↥(Submodule.span ℚ ((P : Set ℝ))) →ₗ[ℚ] ℚ := φ0 + s • d with hφdef
  have hφapply : ∀ v, φ v = φ0 v + s * d v := by
    intro v
    simp [hφdef]
  have hφbad : ∀ j, φ (badVec206 j) ≠ 0 := by
    intro j
    rw [hφapply]
    intro hzero
    have hdne : d (badVec206 j) ≠ 0 := hd j
    have hsroot : s = -φ0 (badVec206 j) / d (badVec206 j) := by
      rw [eq_div_iff hdne]
      linarith
    have hbound : (-φ0 (badVec206 j) / d (badVec206 j))⁻¹ < (N : ℚ) := by
      apply hTlt
      rw [hTdef]
      apply Finset.mem_union_right
      rw [hT2def]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    by_cases hrpos : 0 < -φ0 (badVec206 j) / d (badVec206 j)
    · have hinv : ((N : ℚ) + 1) = (-φ0 (badVec206 j) / d (badVec206 j))⁻¹ := by
        have h := congrArg Inv.inv hsroot
        rw [hsdef, inv_inv] at h
        exact h
      linarith
    · have hle : s ≤ 0 := by
        rw [hsroot]
        exact le_of_not_gt hrpos
      linarith
  have hφpos : ∀ a (ha : a ∈ P), 0 < φ (spanElt206 a ha) := by
    intro a ha
    rw [hφapply]
    have hu : 0 < φ0 (spanElt206 a ha) := hφ0pos a ha
    have hbound : -d (spanElt206 a ha) / φ0 (spanElt206 a ha) < (N : ℚ) := by
      apply hTlt
      rw [hTdef]
      apply Finset.mem_union_left
      rw [hT1def]
      exact Finset.mem_image.mpr
        ⟨⟨a, ha⟩, Finset.mem_attach P ⟨a, ha⟩, rfl⟩
    have hbound1 : -d (spanElt206 a ha) / φ0 (spanElt206 a ha)
        < (N : ℚ) + 1 := by linarith
    have hineq : -d (spanElt206 a ha)
        < ((N : ℚ) + 1) * φ0 (spanElt206 a ha) :=
      (div_lt_iff₀ hu).mp hbound1
    have hnum : 0 < φ0 (spanElt206 a ha) * ((N : ℚ) + 1)
        + d (spanElt206 a ha) := by
      linarith [hineq]
    have heq : φ0 (spanElt206 a ha) + s * d (spanElt206 a ha)
        = (φ0 (spanElt206 a ha) * ((N : ℚ) + 1) + d (spanElt206 a ha))
          / ((N : ℚ) + 1) := by
      rw [hsdef]
      field_simp
    rw [heq]
    exact div_pos hnum (by linarith)
  refine ⟨φ, hφpos, ?_, ?_⟩
  · intro a ha b hb hab hφeq
    have hbad := hφbad (Sum.inr ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩)
    apply hbad
    simp [badVec206, hφeq]
  · intro a ha b hb c hc habne hφeq
    have hbad := hφbad (Sum.inl ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), habne⟩)
    apply hbad
    show φ (badVec206 (Sum.inl ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), habne⟩)) = 0
    simp only [badVec206, map_sub, map_add]
    linarith [hφeq]

/-- **Denominator clearing.** Assuming `ExistsRationalFunctional206 P`,
there is a positive integer host `B` with `|B| = |P|` and
`hostMaxInt B = hostMaxReal P` (same conflict graph). -/
theorem exists_int_host206 {P : Finset ℝ} (_hpos : ∀ a ∈ P, 0 < a)
    (hφ : ExistsRationalFunctional206 P) :
    ∃ B : Finset ℤ, B.card = P.card ∧ (∀ b ∈ B, 0 < b)
      ∧ hostMaxInt B = hostMaxReal P := by
  obtain ⟨φ, hφpos, hφdist, hφfalse⟩ := hφ
  classical
  -- The rational values of `φ` on `P`, as a function `ℝ → ℚ`.
  set q : ℝ → ℚ := fun a => if ha : a ∈ P then φ (spanElt206 a ha) else 0 with hqdef
  have hq : ∀ a (ha : a ∈ P), q a = φ (spanElt206 a ha) := by
    intro a ha
    rw [hqdef]
    exact dite_eq_left ha
  -- Common denominator.
  set D : ℕ := ∏ a ∈ P, (q a).den with hDdef
  have hDne : D ≠ 0 := by
    rw [hDdef, Ne, Finset.prod_eq_zero_iff]
    push Not
    intro a _
    exact (q a).den_ne_zero
  have hDpos : 0 < D := Nat.pos_of_ne_zero hDne
  have hDcast : (D : ℚ) ≠ 0 := by exact_mod_cast hDne
  have hexInt : ∀ a ∈ P, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q a := by
    intro a ha
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun a => (q a).den) ha
    refine ⟨(q a).num * (k : ℤ), ?_⟩
    have hden : ((q a).den : ℚ) ≠ 0 := by
      exact_mod_cast (q a).den_ne_zero
    have hqq : ((q a).den : ℚ) * q a = (q a).num := by
      calc ((q a).den : ℚ) * q a
          = ((q a).den : ℚ) * ((q a).num / (q a).den) := by
            rw [(q a).num_div_den]
        _ = (q a).num := by field_simp
    have hcastD : (D : ℚ) = ((q a).den : ℚ) * (k : ℚ) := by
      rw [hDdef]
      exact_mod_cast hk
    rw [hcastD]
    push_cast
    rw [← hqq]
    ring
  have hexAll : ∀ a : ℝ, ∃ z : ℤ, a ∈ P → (z : ℚ) = (D : ℚ) * q a := by
    intro a
    by_cases ha : a ∈ P
    · obtain ⟨z, hz⟩ := hexInt a ha
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose f hf using hexAll
  have hfInj : Set.InjOn f P := by
    intro a ha b hb habEq
    have ha' : a ∈ P := Finset.mem_coe.mp ha
    have hb' : b ∈ P := Finset.mem_coe.mp hb
    by_contra hne
    have hcast : (f a : ℚ) = (f b : ℚ) := by exact_mod_cast habEq
    rw [hf a ha', hf b hb'] at hcast
    have hqeq : q a = q b := mul_left_cancel₀ hDcast hcast
    rw [hq a ha', hq b hb'] at hqeq
    exact hφdist a ha' b hb' hne hqeq
  have hfPos : ∀ a ∈ P, 0 < f a := by
    intro a ha
    have h1 : (0 : ℚ) < (f a : ℚ) := by
      rw [hf a ha, hq a ha]
      exact mul_pos (by exact_mod_cast hDpos) (hφpos a ha)
    exact_mod_cast h1
  have hsumIff : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      a + b = c ↔ f a + f b = f c := by
    intro a ha b hb c hc
    have hcastEq : ((f a + f b : ℤ) : ℚ) = ((f c : ℤ) : ℚ)
        ↔ φ (spanElt206 a ha) + φ (spanElt206 b hb) = φ (spanElt206 c hc) := by
      rw [Int.cast_add, hf a ha, hf b hb, hf c hc, hq a ha, hq b hb, hq c hc,
        ← mul_add]
      exact ⟨fun h => mul_left_cancel₀ hDcast h, fun h => by rw [h]⟩
    constructor
    · intro hEq
      have hφsum : φ (spanElt206 a ha) + φ (spanElt206 b hb)
          = φ (spanElt206 c hc) := by
        have hspan := spanElt206_add_of_add_eq ha hb hc hEq
        calc φ (spanElt206 a ha) + φ (spanElt206 b hb)
            = φ (spanElt206 a ha + spanElt206 b hb) := (map_add φ _ _).symm
          _ = φ (spanElt206 c hc) := by rw [hspan]
      have : ((f a + f b : ℤ) : ℚ) = ((f c : ℤ) : ℚ) :=
        hcastEq.mpr hφsum
      exact_mod_cast this
    · intro hEqInt
      by_contra hne
      have hcast : ((f a + f b : ℤ) : ℚ) = ((f c : ℤ) : ℚ) := by
        exact_mod_cast hEqInt
      exact hφfalse a ha b hb c hc hne (hcastEq.mp hcast)
  refine ⟨P.image f, Finset.card_image_of_injOn hfInj, ?_,
    hostMaxGen_image_eq hfInj hsumIff⟩
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact hfPos a ha

/-! ## 3. Assembly -/

/-- Positive host `P` first, then the integer host `B`: `P` is positive,
`|P| = max |A⁺| |A⁻|`, `(|A| - 1) / 2 ≤ |P|`, `|A| ≤ 2|P| + 1`,
`hostMaxReal P ≤ hostMaxReal A`, and `B` is a positive integer host with
`|B| = |P|` and `hostMaxInt B = hostMaxReal P` (hence
`hostMaxInt B ≤ hostMaxReal A`).

**Hypothesis used (verbatim):**
`hExistsFunctional : ∀ P : Finset ℝ, (∀ a ∈ P, 0 < a) → ExistsRationalFunctional206 P`. -/
theorem exists_int_host_transfer206
    (hExistsFunctional : ∀ P : Finset ℝ, (∀ a ∈ P, 0 < a) →
      ExistsRationalFunctional206 P)
    (A : Finset ℝ) :
    ∃ P : Finset ℝ, ∃ B : Finset ℤ,
      (∀ a ∈ P, 0 < a)
      ∧ B.card = P.card
      ∧ (∀ b ∈ B, 0 < b)
      ∧ hostMaxInt B = hostMaxReal P
      ∧ hostMaxReal P ≤ hostMaxReal A
      ∧ P.card = max (posPart206 A).card (negPart206 A).card
      ∧ (A.card - 1) / 2 ≤ P.card
      ∧ A.card ≤ 2 * P.card + 1 := by
  obtain ⟨P, hPpos, hPcard, hPle, hPsize, hPsize2⟩ := exists_positive_host206 A
  obtain ⟨B, hBcard, hBpos, hBeq⟩ :=
    exists_int_host206 hPpos (hExistsFunctional P hPpos)
  exact ⟨P, B, hPpos, hBcard, hBpos, hBeq, hPle, hPcard, hPsize, hPsize2⟩

/-- Bound transfer at the exact size `max |A⁺| |A⁻|` (no monotonicity
needed).  Integer hypothesis in the task's form:
`∀ m, ∀ B, B.card = m → bound m ≤ hostMaxInt B`. -/
theorem bound_max_le_hostMaxReal206 {bound : ℕ → ℕ}
    (hExistsFunctional : ∀ P : Finset ℝ, (∀ a ∈ P, 0 < a) →
      ExistsRationalFunctional206 P)
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m → bound m ≤ hostMaxInt B)
    (A : Finset ℝ) :
    bound (max (posPart206 A).card (negPart206 A).card)
      ≤ hostMaxReal A := by
  obtain ⟨P, B, _hPpos, hBcard, _hBpos, hBeq, hPle, hPcard, _h1, _h2⟩ :=
    exists_int_host_transfer206 hExistsFunctional A
  have h := hint P.card B hBcard
  rw [hBeq, hPcard] at h
  exact le_trans h hPle

/-- **Main assembly.** For monotone `bound`, an integer bound at every
size gives `bound ((|A| - 1) / 2) ≤ hostMaxReal A` for every real host
`A` — the exact `(n - 1) / 2` loss of the sign + projection reduction. -/
theorem bound_le_hostMaxReal206 {bound : ℕ → ℕ}
    (hExistsFunctional : ∀ P : Finset ℝ, (∀ a ∈ P, 0 < a) →
      ExistsRationalFunctional206 P)
    (hmono : Monotone bound)
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m → bound m ≤ hostMaxInt B)
    (A : Finset ℝ) :
    bound ((A.card - 1) / 2) ≤ hostMaxReal A
      ∧ bound (max (posPart206 A).card (negPart206 A).card)
        ≤ hostMaxReal A := by
  obtain ⟨P, B, _hPpos, hBcard, _hBpos, hBeq, hPle, hPcard, hPsize, _h2⟩ :=
    exists_int_host_transfer206 hExistsFunctional A
  have hmax : bound (max (posPart206 A).card (negPart206 A).card)
      ≤ hostMaxReal A := by
    have h := hint P.card B hBcard
    rw [hBeq, hPcard] at h
    exact le_trans h hPle
  refine ⟨le_trans (hmono hPsize) ?_, hmax⟩
  have h := hint P.card B hBcard
  rw [hBeq] at h
  exact le_trans h hPle

/-- Positive-host corollary (no sign loss): an integer bound implies
the same bound for every positive real host, assuming
`hExistsFunctional`.  See `bound_le_hostMaxReal_of_positive_uncond206`
for the unconditional form. -/
theorem bound_le_hostMaxReal_of_positive206 {bound : ℕ → ℕ}
    (hExistsFunctional : ∀ P : Finset ℝ, (∀ a ∈ P, 0 < a) →
      ExistsRationalFunctional206 P)
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m → bound m ≤ hostMaxInt B)
    {P : Finset ℝ} (hpos : ∀ a ∈ P, 0 < a) :
    bound P.card ≤ hostMaxReal P := by
  obtain ⟨B, hBcard, _hBpos, hBeq⟩ :=
    exists_int_host206 hpos (hExistsFunctional P hpos)
  have h := hint P.card B hBcard
  rwa [hBeq] at h

/-! ## 3b. Unconditional forms (instantiating `hExistsFunctional` by
`existsRationalFunctional206_of_positive`) -/

/-- Denominator clearing, unconditional: every finite positive real
host `P` has a positive integer host `B` with `|B| = |P|` and
`hostMaxInt B = hostMaxReal P`. -/
theorem exists_int_host_uncond206 {P : Finset ℝ} (hpos : ∀ a ∈ P, 0 < a) :
    ∃ B : Finset ℤ, B.card = P.card ∧ (∀ b ∈ B, 0 < b)
      ∧ hostMaxInt B = hostMaxReal P :=
  exists_int_host206 hpos (existsRationalFunctional206_of_positive hpos)

/-- Sign + projection transfer, unconditional. -/
theorem exists_int_host_transfer_uncond206 (A : Finset ℝ) :
    ∃ P : Finset ℝ, ∃ B : Finset ℤ,
      (∀ a ∈ P, 0 < a)
      ∧ B.card = P.card
      ∧ (∀ b ∈ B, 0 < b)
      ∧ hostMaxInt B = hostMaxReal P
      ∧ hostMaxReal P ≤ hostMaxReal A
      ∧ P.card = max (posPart206 A).card (negPart206 A).card
      ∧ (A.card - 1) / 2 ≤ P.card
      ∧ A.card ≤ 2 * P.card + 1 :=
  exists_int_host_transfer206
    (fun _P hPpos => existsRationalFunctional206_of_positive hPpos) A

/-- Bound transfer at `max |A⁺| |A⁻|`, unconditional. -/
theorem bound_max_le_hostMaxReal_uncond206 {bound : ℕ → ℕ}
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m → bound m ≤ hostMaxInt B)
    (A : Finset ℝ) :
    bound (max (posPart206 A).card (negPart206 A).card)
      ≤ hostMaxReal A :=
  bound_max_le_hostMaxReal206
    (fun _P hPpos => existsRationalFunctional206_of_positive hPpos) hint A

/-- **Main theorem, unconditional.** For monotone `bound`, an integer
host bound at every size implies `bound ((|A| - 1) / 2) ≤ hostMaxReal A`
for every real host `A`. -/
theorem bound_le_hostMaxReal_uncond206 {bound : ℕ → ℕ}
    (hmono : Monotone bound)
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m → bound m ≤ hostMaxInt B)
    (A : Finset ℝ) :
    bound ((A.card - 1) / 2) ≤ hostMaxReal A
      ∧ bound (max (posPart206 A).card (negPart206 A).card)
        ≤ hostMaxReal A :=
  bound_le_hostMaxReal206
    (fun _P hPpos => existsRationalFunctional206_of_positive hPpos)
    hmono hint A

/-- Positive-host bound transfer, unconditional (no sign loss). -/
theorem bound_le_hostMaxReal_of_positive_uncond206 {bound : ℕ → ℕ}
    (hint : ∀ m : ℕ, ∀ B : Finset ℤ, B.card = m → bound m ≤ hostMaxInt B)
    {P : Finset ℝ} (hpos : ∀ a ∈ P, 0 < a) :
    bound P.card ≤ hostMaxReal P :=
  bound_le_hostMaxReal_of_positive206
    (fun _P hPpos => existsRationalFunctional206_of_positive hPpos) hint hpos

end Sub206RationalProj

#print axioms Sub206RationalProj.exists_positive_host206
#print axioms Sub206RationalProj.hostMaxGen_image_eq
#print axioms Sub206RationalProj.exists_int_host206
#print axioms Sub206RationalProj.exists_int_host_transfer206
#print axioms Sub206RationalProj.bound_max_le_hostMaxReal206
#print axioms Sub206RationalProj.bound_le_hostMaxReal206
#print axioms Sub206RationalProj.bound_le_hostMaxReal_of_positive206
#print axioms Sub206RationalProj.existsRationalFunctional206_of_positive
#print axioms Sub206RationalProj.exists_int_host_uncond206
#print axioms Sub206RationalProj.exists_int_host_transfer_uncond206
#print axioms Sub206RationalProj.bound_max_le_hostMaxReal_uncond206
#print axioms Sub206RationalProj.bound_le_hostMaxReal_uncond206
#print axioms Sub206RationalProj.bound_le_hostMaxReal_of_positive_uncond206
