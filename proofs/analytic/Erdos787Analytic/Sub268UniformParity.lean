import Erdos787Analytic.Sub252MainTerm

/-!
# Sub258 scratch: clean core of the Freiman-model parity-class route

Scratch only (`C:\Temp\opencode\sub258_uniform_parity.lean`); nothing in
`proofs/` is edited.  Verify with `lake env lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

Proved here (the parts of the parity-class strategy that are true as stated):

* `exists_add_self_of_emod_two_eq258` / `exists_midpoint_mem_Icc258`:
  same parity in `ℤ` gives an integral midpoint, inside any interval
  containing both points.
* `card_le_intPairCount_of_filter258`: any filtered pair-count whose pairs
  all have a midpoint in `X''` is `≤ intPairCount X'' A`.
* `sum_pairSetMid258_card_le_intPairCount`: **partition bound** — for a
  class function `cls`, the sum over classes of the same-class midpoint
  pair counts is `≤ intPairCount X'' A` (classes are disjoint).
* `card_sq_le_classes_mul_intPairCount258`: Cauchy combination — if every
  class `c` satisfies `|A_c|² ≤ L · (same-class midpoint pairs in X'')`,
  then `|A|² ≤ (#classes · L) · intPairCount X'' A`.
* `sq_card_le_pairSetMid258_card_of_parity_interval`: per-class interval
  lemma in the **full-interval** case `δ = 1` (every midpoint of a
  same-parity pair of `B` lies in the interval, hence in `X''`):
  `|B|² ≤ #{same-class midpoint pairs}` — loss `1` per parity class,
  loss `2` overall (`sq_card_le_two_mul_intPairCount_of_interval258`).
* `card_le_pairSetMid258_card`: the sharp universal bound for arbitrary
  `δ < 1`: `|B| ≤ #{midpoint pairs in X''}` (diagonal only), i.e. per-class
  loss `|B|`, and this is best possible (AP-free `B` + padding `W`,
  see the accompanying report `sub258_uniform_parity.md`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub252MainTerm
open scoped Pointwise

namespace Erdos787Analytic.Sub268UniformParity

set_option maxRecDepth 8192

/-- Midpoint pair set: ordered pairs in `B ×ˢ B` whose sum is a double of
an element of `X''` (same predicate as `intPairCount`). -/
def pairSetMid258 (X'' B : Finset ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))

/-- `intPairCount X'' B` is the cast card of `pairSetMid258 X'' B`
(definitionally). -/
theorem intPairCount_eq_pairSetMid258 (X'' B : Finset ℤ) :
    intPairCount X'' B = ((pairSetMid258 X'' B).card : ℝ) := rfl

/-- Same parity (mod 2) in `ℤ` gives an integral midpoint. -/
theorem exists_add_self_of_emod_two_eq258 {a b : ℤ} (h : a % 2 = b % 2) :
    ∃ z : ℤ, a + b = z + z := by
  have hev : Even (a + b) := by
    rw [Int.even_iff]
    omega
  exact hev

/-- The integral midpoint of two same-parity points of an interval lies
in the interval. -/
theorem exists_midpoint_mem_Icc258 {a b lo hi : ℤ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (h : a % 2 = b % 2) :
    ∃ z : ℤ, a + b = z + z ∧ lo ≤ z ∧ z ≤ hi := by
  obtain ⟨z, hz⟩ := exists_add_self_of_emod_two_eq258 h
  refine ⟨z, hz, by omega, by omega⟩

/-- Any filtered pair-count whose pairs all have a midpoint in `X''` is
bounded by `intPairCount`. -/
theorem card_le_intPairCount_of_filter258 {X'' A : Finset ℤ} {P : ℤ × ℤ → Prop}
    [DecidablePred P]
    (hP : ∀ p ∈ A ×ˢ A, P p → ∃ z ∈ X'', p.1 + p.2 = z + z) :
    (((A ×ˢ A).filter P).card : ℝ) ≤ intPairCount X'' A := by
  unfold intPairCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  obtain ⟨z, hzX, hzsum⟩ := hP p hp.1 hp.2
  exact Finset.mem_image.mpr ⟨z, hzX, hzsum.symm⟩

/-- **Partition bound**: sum over classes of the same-class midpoint pair
counts is at most `intPairCount X'' A`, for any class function `cls`. -/
theorem sum_pairSetMid258_card_le_intPairCount {ι : Type*} [DecidableEq ι]
    {cls : ℤ → ι} {C : Finset ι} {X'' A : Finset ℤ} :
    (∑ c ∈ C, (pairSetMid258 X'' (A.filter fun a => cls a = c)).card : ℝ)
      ≤ intPairCount X'' A := by
  classical
  have hdisj : (C : Set ι).PairwiseDisjoint
      (fun c => pairSetMid258 X'' (A.filter fun a => cls a = c)) := by
    intro c _hc d _hd hcd
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 : cls p.1 = c := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
    have h2 : cls p.1 = d := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).2
    exact hcd (h1.symm.trans h2)
  have hsub : C.biUnion (fun c => pairSetMid258 X'' (A.filter fun a => cls a = c))
      ⊆ pairSetMid258 X'' A := by
    intro p hp
    obtain ⟨c, _hc, hp'⟩ := Finset.mem_biUnion.mp hp
    have hpA1 := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1).1
    have hpA2 := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpA1, hpA2⟩, (Finset.mem_filter.mp hp').2⟩
  have hnat : (∑ c ∈ C, (pairSetMid258 X'' (A.filter fun a => cls a = c)).card)
      ≤ (pairSetMid258 X'' A).card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  rw [intPairCount_eq_pairSetMid258, ← Nat.cast_sum]
  exact_mod_cast hnat

/-- **Cauchy combination**: if every class satisfies
`|A_c|² ≤ L · (same-class midpoint pair count in X'')`, then
`|A|² ≤ (#classes · L) · intPairCount X'' A`. -/
theorem card_sq_le_classes_mul_intPairCount258 {ι : Type*} [DecidableEq ι]
    {cls : ℤ → ι} {C : Finset ι} {X'' A : Finset ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hmaps : ∀ a ∈ A, cls a ∈ C)
    (hclass : ∀ c ∈ C,
      ((A.filter fun a => cls a = c).card : ℝ) ^ 2
        ≤ L * ((pairSetMid258 X'' (A.filter fun a => cls a = c)).card : ℝ)) :
    (A.card : ℝ) ^ 2 ≤ ((C.card : ℝ) * L) * intPairCount X'' A := by
  classical
  have hsumReal := sum_pairSetMid258_card_le_intPairCount
    (cls := cls) (C := C) (X'' := X'') (A := A)
  have hmapsTo : Set.MapsTo cls (↑A : Set ℤ) (↑C : Set ι) := by
    intro a ha
    exact Finset.mem_coe.mpr (hmaps a (Finset.mem_coe.mp ha))
  have hcardNat : A.card = ∑ c ∈ C, (A.filter fun a => cls a = c).card :=
    Finset.card_eq_sum_card_fiberwise hmapsTo
  have hcardReal : (A.card : ℝ)
      = ∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) := by
    rw [hcardNat]
    push_cast
    rfl
  have hCS := _root_.sq_sum_le_card_mul_sum_sq (s := C)
    (f := fun c => ((A.filter fun a => cls a = c).card : ℝ))
  have hsumSq : (∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) ^ 2)
      ≤ L * (∑ c ∈ C,
          ((pairSetMid258 X'' (A.filter fun a => cls a = c)).card : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => hclass c hc
  calc (A.card : ℝ) ^ 2
      = (∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ)) ^ 2 := by rw [hcardReal]
    _ ≤ (C.card : ℝ)
          * ∑ c ∈ C, ((A.filter fun a => cls a = c).card : ℝ) ^ 2 := hCS
    _ ≤ (C.card : ℝ)
          * (L * (∑ c ∈ C,
              ((pairSetMid258 X'' (A.filter fun a => cls a = c)).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsumSq (Nat.cast_nonneg _)
    _ = ((C.card : ℝ) * L)
          * (∑ c ∈ C,
              ((pairSetMid258 X'' (A.filter fun a => cls a = c)).card : ℝ)) := by ring
    _ ≤ ((C.card : ℝ) * L) * intPairCount X'' A :=
        mul_le_mul_of_nonneg_left hsumReal
          (mul_nonneg (Nat.cast_nonneg _) hL)

/-- **Sharp diagonal bound** (any `δ`): the diagonal pairs `(a,a)` are
midpoint pairs, so `|B| ≤ #{midpoint pairs in X''}` for `B ⊆ X''`.  Hence
per-class loss `≤ |B|`, and the AP-free + padding examples in the report
show loss `= |B|` is attained. -/
theorem card_le_pairSetMid258_card {B X'' : Finset ℤ} (hB : B ⊆ X'') :
    (B.card : ℝ) ≤ ((pairSetMid258 X'' B).card : ℝ) := by
  classical
  have hcard : B.card ≤ (pairSetMid258 X'' B).card := by
    apply Finset.card_le_card_of_injOn (f := fun a : ℤ => (a, a))
    · intro a ha
      rw [Finset.mem_coe]
      unfold pairSetMid258
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, ha⟩, Finset.mem_image.mpr ⟨a, hB ha, rfl⟩⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  exact_mod_cast hcard

/-- **Per-class interval lemma, full-interval case (`δ = 1`)**: if `B` is
parity-homogeneous mod 2 and contained in an interval
`[lo,hi] ⊆ X''`, then **every** pair of `B` is a midpoint pair in `X''`:
`|B|² ≤ #{midpoint pairs in X''}` (loss `1`). -/
theorem sq_card_le_pairSetMid258_card_of_parity_interval {B X'' : Finset ℤ}
    {lo hi r : ℤ}
    (hpar : ∀ a ∈ B, a % 2 = r)
    (hlohi : ∀ a ∈ B, lo ≤ a ∧ a ≤ hi)
    (hIX : Finset.Icc lo hi ⊆ X'') :
    ((B.card : ℝ) ^ 2) ≤ ((pairSetMid258 X'' B).card : ℝ) := by
  classical
  have hall : pairSetMid258 X'' B = B ×ˢ B := by
    ext p
    unfold pairSetMid258
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp
      exact hp.1
    · intro hp
      refine ⟨hp, ?_⟩
      have hparab : p.1 % 2 = p.2 % 2 := by
        rw [hpar p.1 hp.1, hpar p.2 hp.2]
      obtain ⟨z, hzsum, hzlo, hzhi⟩ :=
        exists_midpoint_mem_Icc258 (hlohi p.1 hp.1) (hlohi p.2 hp.2) hparab
      exact Finset.mem_image.mpr
        ⟨z, hIX (Finset.mem_Icc.mpr ⟨hzlo, hzhi⟩), hzsum.symm⟩
  rw [hall, Finset.card_product]
  push_cast
  rw [pow_two]

/-- **Interval parity lemma (full interval)**: if `B` is contained in an
interval `[lo,hi] ⊆ X''` (any `B`, no parity restriction), splitting by
`a % 2` into the two classes `{0,1}` gives
`|B|² ≤ 2 · intPairCount X'' B`.  This is the `δ = 1` case; for
`δ < 1` the factor `2` is false in general (see
`card_le_pairSetMid258_card` and the report). -/
theorem sq_card_le_two_mul_intPairCount_of_interval258 {B X'' : Finset ℤ}
    {lo hi : ℤ}
    (hlohi : ∀ a ∈ B, lo ≤ a ∧ a ≤ hi)
    (hIX : Finset.Icc lo hi ⊆ X'') :
    ((B.card : ℝ) ^ 2) ≤ 2 * intPairCount X'' B := by
  classical
  have h := card_sq_le_classes_mul_intPairCount258
    (cls := fun a : ℤ => a % 2) (C := ({0, 1} : Finset ℤ))
    (X'' := X'') (A := B) (L := 1) zero_le_one
    (by
      intro a _ha
      have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num)
      have h2 : a % 2 < 2 := Int.emod_lt a (by norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)
    (by
      intro c _hc
      have hhelp := sq_card_le_pairSetMid258_card_of_parity_interval
        (B := B.filter fun a => a % 2 = c) (X'' := X'') (lo := lo) (hi := hi)
        (r := c)
        (by intro a ha; exact (Finset.mem_filter.mp ha).2)
        (by
          intro a ha
          exact hlohi a (Finset.mem_filter.mp ha).1)
        hIX
      simpa using hhelp)
  have hc2 : (({0, 1} : Finset ℤ).card : ℝ) = 2 := by
    rw [Finset.card_pair (by norm_num : (0 : ℤ) ≠ 1)]
    norm_num
  rw [hc2] at h
  simpa using h

end Erdos787Analytic.Sub268UniformParity

#print axioms Erdos787Analytic.Sub268UniformParity.exists_midpoint_mem_Icc258
#print axioms Erdos787Analytic.Sub268UniformParity.card_le_intPairCount_of_filter258
#print axioms Erdos787Analytic.Sub268UniformParity.sum_pairSetMid258_card_le_intPairCount
#print axioms Erdos787Analytic.Sub268UniformParity.card_sq_le_classes_mul_intPairCount258
#print axioms Erdos787Analytic.Sub268UniformParity.card_le_pairSetMid258_card
#print axioms Erdos787Analytic.Sub268UniformParity.sq_card_le_pairSetMid258_card_of_parity_interval
#print axioms Erdos787Analytic.Sub268UniformParity.sq_card_le_two_mul_intPairCount_of_interval258
