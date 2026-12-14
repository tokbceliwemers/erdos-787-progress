import Erdos787Analytic.Sub200Close

/-!
# Sub205: `g787` as a true minimisation over all hosts of each size

Scratch only: `C:\Temp\opencode\sub205_gdef.lean`. No in-tree file edited
(`proofs/`, `verify_all.py`, `README` untouched). No `lake build` was run.
No `sorry`/`native_decide`.

## Definitions

* `g787 n := sInf {m | ∃ A : Finset ℤ, A.card = n ∧ hostMaxOfHost200 A = m}`
  (`Erdos787Analytic.Sub200Close.hostMaxOfHost200`; `sInf` on `Set ℕ`).
  This is the minimiser form of `g(n)` in
  `problems/asymptotic_problem.md` line 27
  (`g(n) = min_{A⊆ℤ, |A|=n} α(G_A)`), and is *not* Sub201's `g201 n`
  (which is `hostMaxOfHost200 (Icc 1 ↑n)`, one specific host).
* `hostMaxReal A` for `A : Finset ℝ`: the exact analogue of
  `hostMaxOfHost200`, namely the `Finset.max'` of the cards of the
  subsets `S ⊆ A` with no two distinct elements summing into `A`
  (filter predicate `∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A`).
* `g787Real n := sInf {m | ∃ A : Finset ℝ, A.card = n ∧ hostMaxReal A = m}`,
  the line-15 real-host form `g(n) = min_{A⊆ℝ, |A|=n} M(A)`.

## Proven here

* (a) `g787_le_of_card_eq`: for every host `A` of card `n`,
  `g787 n ≤ hostMaxOfHost200 A` (`Nat.sInf_le`; membership of
  `hostMaxOfHost200 A` in the defining set, witnessed by `A` itself).
* (b) `le_g787_of_forall` (the bridge used by every lower-bound proof):
  `(∀ A : Finset ℤ, A.card = n → B ≤ hostMaxOfHost200 A) → B ≤ g787 n`
  (`le_csInf` — this Mathlib has no `Nat.le_sInf`; nonemptiness from an
  explicit `n`-element host, `exists_finset_int_card_eq`).
* The real analogues `g787Real_le_of_card_eq`, `le_g787Real_of_forall`.
* (c) `le_g787Real_of_forall_int_of_proj`: the reduction shape
  `(∀ B : Finset ℤ, B.card = n → Bnd ≤ hostMaxOfHost200 B) → Bnd ≤ g787Real n`
  under the projection hypothesis `hProj` stated verbatim in the theorem.

## Remaining real-host input (NOT proved here; attacked by Sub206)

`hProj : ∀ A : Finset ℝ, A.card = n → ∃ B : Finset ℤ, B.card = n ∧ hostMaxReal A = hostMaxOfHost200 B`

i.e. every real host of size `n` has an integer host of size `n` with the
same host-maximum (the Freiman-isomorphism / Choi reduction of
`asymptotic_problem.md` §1.3, line 27). Everything else in the
`ℝ → ℤ` reduction is proved below.
-/

namespace Sub205Gdef

open Erdos787Analytic.Sub200Close

/-! ## 0. Explicit hosts of every cardinality (nonemptiness witnesses) -/

/-- There is an integer host of every finite cardinality `n`. -/
theorem exists_finset_int_card_eq (n : ℕ) : ∃ A : Finset ℤ, A.card = n := by
  refine ⟨(Finset.range n).image fun k : ℕ => (k : ℤ), ?_⟩
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) := by
    intro a b hab
    dsimp only at hab
    exact_mod_cast hab
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- There is a real host of every finite cardinality `n`. -/
theorem exists_finset_real_card_eq (n : ℕ) : ∃ A : Finset ℝ, A.card = n := by
  refine ⟨(Finset.range n).image fun k : ℕ => (k : ℝ), ?_⟩
  have hinj : Function.Injective fun k : ℕ => (k : ℝ) := by
    intro a b hab
    dsimp only at hab
    exact_mod_cast hab
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-! ## 1. The integer minimiser `g787` -/

/-- **`g787 n`**: the minimum, over all integer hosts `A` with
`A.card = n`, of `hostMaxOfHost200 A` (the independence number
`α(G_A)`). Defined as `Nat.sInf` (`sInf` on `Set ℕ`) of the attained
values. -/
noncomputable def g787 (n : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset ℤ, A.card = n ∧ hostMaxOfHost200 A = m}

/-- The defining set of `g787 n` is nonempty (an explicit host exists). -/
theorem g787_set_nonempty (n : ℕ) :
    {m | ∃ A : Finset ℤ, A.card = n ∧ hostMaxOfHost200 A = m}.Nonempty := by
  obtain ⟨A, hA⟩ := exists_finset_int_card_eq n
  exact ⟨hostMaxOfHost200 A, ⟨A, hA, rfl⟩⟩

/-- **(a)** `g787 n` is a lower bound for the host maximum of *every*
integer host of card `n` (`Nat.sInf_le`; the host witnesses membership
of its own maximum in the defining set). -/
theorem g787_le_of_card_eq {n : ℕ} {A : Finset ℤ} (hA : A.card = n) :
    g787 n ≤ hostMaxOfHost200 A := by
  unfold g787
  exact Nat.sInf_le ⟨A, hA, rfl⟩

/-- **(b) Bridge.** A bound valid for *every* integer host of card `n`
is `≤ g787 n` (`le_csInf`: nonemptiness from `g787_set_nonempty` plus
the bound at every member; there is no `Nat.le_sInf` in this Mathlib).
This is the exact shape consumed by lower-bound
proofs for `g`: prove the bound host-by-host in `ℤ`, conclude it for
`g787 n`. -/
theorem le_g787_of_forall {n B : ℕ}
    (h : ∀ A : Finset ℤ, A.card = n → B ≤ hostMaxOfHost200 A) :
    B ≤ g787 n := by
  unfold g787
  apply le_csInf (g787_set_nonempty n)
  rintro m ⟨A, hA, rfl⟩
  exact h A hA

/-! ## 2. The real host maximum and minimiser -/

/-- Host-sum-free subsets of a real host `A`: subsets `S ⊆ A` with no
two distinct elements summing to an element of `A` (the exact analogue
of `Sub200Close.sumFreeFamilyOfHost200`). -/
noncomputable def sumFreeFamilyReal (A : Finset ℝ) : Finset (Finset ℝ) :=
  A.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A)

theorem mem_sumFreeFamilyReal {A S : Finset ℝ} :
    S ∈ sumFreeFamilyReal A ↔
      S ⊆ A ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A) := by
  simp only [sumFreeFamilyReal, Finset.mem_filter, Finset.mem_powerset]

theorem empty_mem_sumFreeFamilyReal (A : Finset ℝ) :
    ∅ ∈ sumFreeFamilyReal A :=
  mem_sumFreeFamilyReal.mpr ⟨Finset.empty_subset A, by simp⟩

theorem image_card_sumFreeFamilyReal_nonempty (A : Finset ℝ) :
    ((sumFreeFamilyReal A).image Finset.card).Nonempty :=
  ⟨0, Finset.mem_image.mpr ⟨∅, empty_mem_sumFreeFamilyReal A, rfl⟩⟩

/-- **`hostMaxReal A`**: the largest cardinality of a subset of the
real host `A` with no two distinct elements summing into `A`, i.e.
`M(A) = α(G_A)` of `asymptotic_problem.md` §1.1 for `A : Finset ℝ`.
Exact analogue of `hostMaxOfHost200` (same filter predicate, same
`Finset.max'` construction). -/
noncomputable def hostMaxReal (A : Finset ℝ) : ℕ :=
  ((sumFreeFamilyReal A).image Finset.card).max'
    (image_card_sumFreeFamilyReal_nonempty A)

/-- **`g787Real n`**: the minimum, over all real hosts `A` with
`A.card = n`, of `hostMaxReal A`. This is the line-15 form
`g(n) = min_{A⊆ℝ, |A|=n} M(A)`. -/
noncomputable def g787Real (n : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset ℝ, A.card = n ∧ hostMaxReal A = m}

/-- The defining set of `g787Real n` is nonempty. -/
theorem g787Real_set_nonempty (n : ℕ) :
    {m | ∃ A : Finset ℝ, A.card = n ∧ hostMaxReal A = m}.Nonempty := by
  obtain ⟨A, hA⟩ := exists_finset_real_card_eq n
  exact ⟨hostMaxReal A, ⟨A, hA, rfl⟩⟩

/-- **(a), real form.** `g787Real n` is a lower bound for `hostMaxReal A`
of every real host `A` of card `n`. -/
theorem g787Real_le_of_card_eq {n : ℕ} {A : Finset ℝ} (hA : A.card = n) :
    g787Real n ≤ hostMaxReal A := by
  unfold g787Real
  exact Nat.sInf_le ⟨A, hA, rfl⟩

/-- **(b), real form.** A bound valid for every real host of card `n`
is `≤ g787Real n`. -/
theorem le_g787Real_of_forall {n Bnd : ℕ}
    (h : ∀ A : Finset ℝ, A.card = n → Bnd ≤ hostMaxReal A) :
    Bnd ≤ g787Real n := by
  unfold g787Real
  apply le_csInf (g787Real_set_nonempty n)
  rintro m ⟨A, hA, rfl⟩
  exact h A hA

/-! ## 3. The `ℝ → ℤ` reduction, assuming the projection hypothesis -/

/-- **(c) Reduction shape.** *Assuming* the projection hypothesis

`hProj : ∀ A : Finset ℝ, A.card = n → ∃ B : Finset ℤ, B.card = n ∧ hostMaxReal A = hostMaxOfHost200 B`

(stated verbatim; this is the remaining real-host input, attacked by
Sub206 — the Freiman/Choi `ℝ`-to-`ℤ` reduction preserving `G_A`), a
bound proved for every integer host transfers to the real minimiser:
`(∀ B : Finset ℤ, B.card = n → Bnd ≤ hostMaxOfHost200 B) → Bnd ≤ g787Real n`.
No other real-host input is used. -/
theorem le_g787Real_of_forall_int_of_proj {n Bnd : ℕ}
    (hInt : ∀ B : Finset ℤ, B.card = n → Bnd ≤ hostMaxOfHost200 B)
    (hProj : ∀ A : Finset ℝ, A.card = n →
      ∃ B : Finset ℤ, B.card = n ∧ hostMaxReal A = hostMaxOfHost200 B) :
    Bnd ≤ g787Real n := by
  apply le_g787Real_of_forall
  intro A hA
  obtain ⟨B, hB, hEq⟩ := hProj A hA
  rw [hEq]
  exact hInt B hB

end Sub205Gdef

#print axioms Sub205Gdef.exists_finset_int_card_eq
#print axioms Sub205Gdef.exists_finset_real_card_eq
#print axioms Sub205Gdef.g787_set_nonempty
#print axioms Sub205Gdef.g787_le_of_card_eq
#print axioms Sub205Gdef.le_g787_of_forall
#print axioms Sub205Gdef.mem_sumFreeFamilyReal
#print axioms Sub205Gdef.g787Real_set_nonempty
#print axioms Sub205Gdef.g787Real_le_of_card_eq
#print axioms Sub205Gdef.le_g787Real_of_forall
#print axioms Sub205Gdef.le_g787Real_of_forall_int_of_proj
