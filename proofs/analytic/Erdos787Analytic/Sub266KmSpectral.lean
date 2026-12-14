import Erdos787Analytic.Sub258KmBlock

/-!
# Sub258 (spectral assignment): KM Lemma 4.2 at general `k` — tuple sifting

Scratch only: `C:\Temp\opencode\sub258_km_spectral.lean` (+ report
`C:\Temp\opencode\sub258_km_spectral.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub258_km_spectral.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Choice and roadmap relation (KMInput230, Sub230KMHp1 line 85)

`KMInput230 C` (Sub230, `def KMInput230` at line 85 of
`Sub230KMHp1.lean`) is a single universal supersaturation statement; it has
no conjuncts, and **nothing here proves or discharges it**. This file
formalizes the next self-contained ingredient of its Kelley--Meka proof
(arXiv:2302.05537): **KM Lemma 4.2 (sifting, counting formulation, §4.1)
at general `k ≥ 2`**, extending the `k = 2` case proved in
`Sub258KmBlock.exists_sift_median256` (itself the promoted Sub256 block).
The induction/factorization over the `k − 1` shift coordinates is proved
explicitly (`siftSetGen_cons258` is the set-level induction step;
`sum_card_siftSetGen258` / `count_siftGen258` are the coordinate
factorizations, via `Finset.sum_prod_piFinset`), and the median selection
argument of Sub258 is then uniform in `k`.

Paper form (Lemma 4.2, §4.1; `A'(s) = A ∩ (A+s₁) ∩ ⋯ ∩ (A+s_{k−1})` for
`s ∈ G^{k−1}`):

> `1/|A'|² · Σ_{a,b∈A'} f(a−b) ≤ 2 · (Σ_x R_A⁻(x)^k f(x)) / (Σ_x R_A⁻(x)^k)`
> and `|A'| ≥ ½ · (Σ_x R_A⁻(x)^k) / |A|^k`.

Here `k = m + 1` with `m` shift coordinates `s : Fin m → G` (paper:
`k ≥ 2`, i.e. `m ≥ 1`; the `m = 0` case is included and also true).
`a ∈ A'(s) ↔ a ∈ A ∧ ∀ j, a − s j ∈ A` (equivalent to the paper's
intersection form). At `m = 1` this recovers Sub258's `k = 2` statement
(`exists_sift_median_one258` below, via `siftSetGen_one258`).

Feeds (proof side, KM §4 → §8 → §6): Lemma 4.4 (density form) and
Cor 4.5 (robust witness) consume Lemma 4.2 directly; its local variant
feeds Cor 4.13 → Lemma 8.4 (§8) → Lemma 6.6 → Thm 6.1/1.2 → (Sub229
reparameterization, math-only) `KMInput230 C` → `hp1_prod209_km` (Sub230).
Lemmas 4.4/4.7/4.11, Cor 4.5/4.13 themselves are **not** formalized here.

## Contents

* `siftSetGen258`, `mem_siftSetGen258`, `siftSetGen_cons258` (induction
  step), `siftSetGen_zero258`;
* counting identities: `sum_card_siftSetGen258`
  (`∑_s |A'(s)| = |A|^{m+1}`), `count_siftGen258`
  (`∑_s [a,b ∈ A'(s)] = R_A⁻(a−b)^m`), `sum_sift_weighted_gen258`
  (`∑_s Σ_{a,b∈A'(s)} f(a−b) = ∑_x R_A⁻(x)^{m+1} f(x)`, KM Remark 4.3),
  `sum_sq_siftSetGen258` (`∑_s |A'(s)|² = ∑_x R_A⁻(x)^{m+1}`);
* `sum_pow_rMinus_pos258` (energy positivity), median bound
  `sum_sq_siftSetGen_le_of_card_le258`
  (`∑_{|A'(s)|≤M} |A'(s)|² ≤ M·|A|^{m+1}`);
* main: `exists_sift_median_gen258` (KM Lemma 4.2, general `k = m+1`),
  `exists_sift_median_cross_gen258` (cross-multiplied form);
* `siftSetGen_one258` + `exists_sift_median_one258` (`k = 2` recovery,
  matching `Sub258KmBlock.exists_sift_median256`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal
open Erdos787Analytic.Sub258KmBlock

namespace Erdos787Analytic.Sub266KmSpectral

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **General-`k` sifted set** (KM §4.1, Lemma 4.2): for `m = k − 1` shift
coordinates `s : Fin m → G`,
`A'(s) = A ∩ (A+s₁) ∩ ⋯ ∩ (A+sₘ)`, written as a filter. At `m = 1` this
is (up to `Fin 1`) Sub241's `siftSet241`. -/
def siftSetGen258 (A : Finset G) {m : ℕ} (s : Fin m → G) : Finset G :=
  A.filter (fun a => ∀ j, a - s j ∈ A)

/-- Membership in the general sifted set. -/
theorem mem_siftSetGen258 {A : Finset G} {m : ℕ} {s : Fin m → G} {a : G} :
    a ∈ siftSetGen258 A s ↔ a ∈ A ∧ ∀ j, a - s j ∈ A := by
  simp [siftSetGen258]

/-- **Induction step (set level)**: prepending one shift coordinate,
`A'(s, t) = A'(t)` sifted once more by `s` (with respect to the original
`A`): `siftSetGen258 A (Fin.cons s t)
   = (siftSetGen258 A t).filter (· − s ∈ A)`. -/
theorem siftSetGen_cons258 (A : Finset G) {m : ℕ} (s : G) (t : Fin m → G) :
    siftSetGen258 A (Fin.cons s t)
      = (siftSetGen258 A t).filter (fun a => a - s ∈ A) := by
  ext a
  simp only [mem_siftSetGen258, Finset.mem_filter]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨haA, ha0, hat⟩
    exact ⟨⟨haA, hat⟩, ha0⟩
  · rintro ⟨⟨haA, hat⟩, ha0⟩
    exact ⟨haA, ha0, hat⟩

/-- The zero tuple sifts nothing: `A'(0) = A`. -/
theorem siftSetGen_zero258 (A : Finset G) {m : ℕ} :
    siftSetGen258 A (0 : Fin m → G) = A := by
  ext a
  constructor
  · intro ha
    exact (mem_siftSetGen258.mp ha).1
  · intro ha
    rw [mem_siftSetGen258]
    refine ⟨ha, fun j => ?_⟩
    simpa using ha

/-- Indicator of a universal condition as a product of indicators. -/
theorem ite_forall_eq_prod258 {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    (if ∀ j, P j then (1 : ℕ) else 0) = ∏ j, (if P j then 1 else 0) := by
  by_cases h : ∀ j, P j
  · rw [if_pos h]
    exact (Finset.prod_eq_one fun j _ => if_pos (h j)).symm
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- Indicator of two universal conditions as a product over coordinates. -/
theorem ite_and_forall_eq_prod258 {m : ℕ} (P Q : Fin m → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (if (∀ j, P j) ∧ (∀ j, Q j) then (1 : ℕ) else 0)
      = ∏ j, (if P j ∧ Q j then 1 else 0) := by
  have h := ite_forall_eq_prod258 (fun j => P j ∧ Q j)
  simpa [forall_and] using h

/-- Factorization of a sum over shift tuples of a product over
coordinates (the induction over coordinates, packaged):
`∑_s ∏_j g_j(s_j) = ∏_j ∑_t g_j(t)`. -/
theorem sum_prod_pi258 {m : ℕ} (g : Fin m → G → ℕ) :
    (∑ s : Fin m → G, ∏ j, g j (s j)) = ∏ j, ∑ t : G, g j t := by
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset G)) (g := g)
  rwa [Fintype.piFinset_univ] at h

/-- **KM sifting identity I, general `k = m+1`**:
`∑_s |A'(s)| = |A|^{m+1}` (paper §4.1: `∑_s |A'(s)| = |A|^k`).
Proof: swap sums; for fixed `a` the `s`-count factorizes over
coordinates, each factor being `#{t : a − t ∈ A} = |A|`. -/
theorem sum_card_siftSetGen258 (A : Finset G) (m : ℕ) :
    (∑ s : Fin m → G, (siftSetGen258 A s).card) = A.card ^ (m + 1) := by
  classical
  have hcoord : ∀ a : G, (∑ t : G, (if a - t ∈ A then (1 : ℕ) else 0))
      = A.card := by
    intro a
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun t _ => a - t)
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
    · intro t _ u _ htu
      have h := congrArg (fun y => a - y) htu
      simpa using h
    · intro b hb
      exact ⟨a - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
        by simp⟩
  have h1 : ∀ s : Fin m → G, (siftSetGen258 A s).card
      = ∑ a ∈ A, (if ∀ j, a - s j ∈ A then (1 : ℕ) else 0) := by
    intro s
    rw [siftSetGen258, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_comm]
  have h2 : ∀ a : G, (∑ s : Fin m → G,
        (if ∀ j, a - s j ∈ A then (1 : ℕ) else 0)) = A.card ^ m := by
    intro a
    calc (∑ s : Fin m → G, (if ∀ j, a - s j ∈ A then (1 : ℕ) else 0))
        = ∑ s : Fin m → G, ∏ j, (if a - s j ∈ A then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl fun s _ =>
            ite_forall_eq_prod258 (fun j => a - s j ∈ A)
      _ = ∏ j : Fin m, ∑ t : G, (if a - t ∈ A then (1 : ℕ) else 0) :=
          sum_prod_pi258 (fun _j t => if a - t ∈ A then (1 : ℕ) else 0)
      _ = ∏ _j : Fin m, A.card :=
          Finset.prod_congr rfl fun j _ => hcoord a
      _ = A.card ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_const, smul_eq_mul,
    pow_succ']

/-- **Pair count, general `k = m+1`**: for fixed `a b`,
`#{s : a, b ∈ A'(s)} = R_A⁻(a−b)^m`. Proof: the indicator factorizes
over coordinates; each coordinate count is `count_sift241` (Sub241). -/
theorem count_siftGen258 (A : Finset G) (m : ℕ) (a b : G) :
    (∑ s : Fin m → G, (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A)
        then (1 : ℕ) else 0))
      = (rMinus241 A (a - b)) ^ m := by
  classical
  calc (∑ s : Fin m → G, (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A)
          then (1 : ℕ) else 0))
      = ∑ s : Fin m → G, ∏ j,
          (if a - s j ∈ A ∧ b - s j ∈ A then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun s _ =>
          ite_and_forall_eq_prod258 (fun j => a - s j ∈ A)
            (fun j => b - s j ∈ A)
    _ = ∏ j : Fin m, ∑ t : G,
          (if a - t ∈ A ∧ b - t ∈ A then (1 : ℕ) else 0) :=
        sum_prod_pi258 (fun _j t => if a - t ∈ A ∧ b - t ∈ A then (1 : ℕ) else 0)
    _ = ∏ _j : Fin m, rMinus241 A (a - b) :=
        Finset.prod_congr rfl fun j _ => count_sift241 A a b
    _ = (rMinus241 A (a - b)) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **KM sifting identity, weighted, general `k = m+1`** (KM Remark 4.3):
`∑_s ∑_{a,b∈A'(s)} f(a−b) = ∑_x R_A⁻(x)^{m+1}·f(x)`.
Proof: expand `A'(s)`, swap sums, inner `s`-count is
`count_siftGen258`, then group pairs by `x = a−b`. -/
theorem sum_sift_weighted_gen258 (A : Finset G) (m : ℕ) (f : G → ℝ) :
    (∑ s : Fin m → G, ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
      = ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x := by
  classical
  have hsqf : ∀ s : Fin m → G,
      (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
        = ∑ a ∈ A, ∑ b ∈ A,
            (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A) then f (a - b) else 0) := by
    intro s
    simp only [siftSetGen258, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : ∀ j, a - s j ∈ A
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : ∀ j, b - s j ∈ A <;> simp [ha, hb]
    · simp [ha]
  calc (∑ s : Fin m → G, ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
      = ∑ a ∈ A, ∑ b ∈ A, ((rMinus241 A (a - b) : ℝ)) ^ m * f (a - b) := by
        rw [Finset.sum_congr rfl (fun s _ => hsqf s), Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hterm : ∀ s : Fin m → G,
            (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A) then f (a - b) else (0 : ℝ))
              = (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A) then (1 : ℝ) else 0)
                * f (a - b) := by
          intro s
          by_cases hs : (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A) <;> simp [hs]
        rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.sum_mul]
        have hc := count_siftGen258 A m a b
        have hcR : ((∑ s : Fin m → G,
              (if (∀ j, a - s j ∈ A) ∧ (∀ j, b - s j ∈ A) then (1 : ℕ) else 0) : ℕ) : ℝ)
            = ((rMinus241 A (a - b) : ℝ)) ^ m := by
          exact_mod_cast hc
        rw [Nat.cast_sum] at hcR
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcR
        rw [hcR]
    _ = ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x := by
        rw [← Finset.sum_product']
        calc (∑ p ∈ A ×ˢ A, ((rMinus241 A (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2))
            = ∑ x : G, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = x),
                ((rMinus241 A (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2) :=
              (Finset.sum_fiberwise_of_maps_to
                (g := fun p : G × G => p.1 - p.2)
                (s := A ×ˢ A) (t := Finset.univ)
                (fun p _ => Finset.mem_univ _)
                (fun p => ((rMinus241 A (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2))).symm
          _ = ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hconst : ∀ p ∈ (A ×ˢ A).filter (fun p => p.1 - p.2 = x),
                  ((rMinus241 A (p.1 - p.2) : ℝ)) ^ m * f (p.1 - p.2)
                    = ((rMinus241 A x : ℝ)) ^ m * f x := by
                intro p hp
                rw [(Finset.mem_filter.mp hp).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              have hfib : ((A ×ˢ A).filter (fun p => p.1 - p.2 = x)).card
                  = rMinus241 A x := rfl
              rw [hfib, pow_succ']
              ring

/-- **KM sifting identity II, general `k = m+1`** (`f ≡ 1` case):
`∑_s |A'(s)|² = ∑_x R_A⁻(x)^{m+1}` (paper §4.1:
`∑_x R_A⁻(x)^k = ∑_s |A'(s)|²`). -/
theorem sum_sq_siftSetGen258 (A : Finset G) (m : ℕ) :
    (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ) ^ 2)
      = ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) := by
  classical
  have h := sum_sift_weighted_gen258 A m (fun _ => (1 : ℝ))
  have hterm : ∀ s : Fin m → G,
      (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, (1 : ℝ))
        = ((siftSetGen258 A s).card : ℝ) ^ 2 := by
    intro s
    simp [pow_two, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)] at h
  simpa using h

/-- The total sifting energy `∑_x R_A⁻(x)^{m+1}` is positive for
nonempty `A`: the `s = 0` term already contributes `|A|² > 0`. -/
theorem sum_pow_rMinus_pos258 (A : Finset G) (hA : A.Nonempty) (m : ℕ) :
    0 < ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) := by
  classical
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  rw [← sum_sq_siftSetGen258 A m]
  have hsingle := Finset.single_le_sum
    (f := fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ^ 2)
    (fun s _ => by positivity) (Finset.mem_univ (0 : Fin m → G))
  rw [siftSetGen_zero258] at hsingle
  have h0pos : (0 : ℝ) < ((A.card : ℝ)) ^ 2 := by positivity
  exact lt_of_lt_of_le h0pos hsingle

/-- **Median bound, general `k = m+1`** (KM §4.1, proof of Lemma 4.2):
`∑_{s : |A'(s)| ≤ M} |A'(s)|² ≤ M·|A|^{m+1}`.
Proof: each summand `|A'(s)|² ≤ M·|A'(s)|` on the filtered set, then
`∑_s |A'(s)| = |A|^{m+1}` (`sum_card_siftSetGen258`). -/
theorem sum_sq_siftSetGen_le_of_card_le258 (A : Finset G) (m : ℕ)
    {M : ℝ} (hM : 0 ≤ M) :
    (∑ s ∈ Finset.univ.filter
        (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ≤ M),
      ((siftSetGen258 A s).card : ℝ) ^ 2)
      ≤ M * (A.card : ℝ) ^ (m + 1) := by
  classical
  have hsumcardR : (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ))
      = (A.card : ℝ) ^ (m + 1) := by
    have h := sum_card_siftSetGen258 A m
    exact_mod_cast h
  calc (∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ≤ M),
        ((siftSetGen258 A s).card : ℝ) ^ 2)
      ≤ ∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ≤ M),
        M * ((siftSetGen258 A s).card : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hle : ((siftSetGen258 A s).card : ℝ) ≤ M :=
          (Finset.mem_filter.mp hs).2
        have hnn : (0 : ℝ) ≤ ((siftSetGen258 A s).card : ℝ) :=
          Nat.cast_nonneg _
        have h := mul_le_mul_of_nonneg_right hle hnn
        rw [pow_two]
        exact h
    _ = M * (∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ≤ M),
        ((siftSetGen258 A s).card : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ M * (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => Nat.cast_nonneg _)
    _ = M * (A.card : ℝ) ^ (m + 1) := by rw [hsumcardR]

/-- **KM Lemma 4.2 at general `k = m+1` (counting sifting, median
selection)**. For nonempty `A ⊆ G`, any `m : ℕ` (paper: `k = m+1 ≥ 2`,
i.e. `m ≥ 1`) and any `f : G → ℝ` with `f ≥ 0`, there is a tuple
`s : Fin m → G` whose sifted set `A'(s) = A ∩ ⋂_j (A + s_j)` satisfies
both

* size: `|A'(s)| ≥ (∑_x R_A⁻(x)^{m+1}) / (2·|A|^{m+1})`, and
* weight: `(Σ_{a,b ∈ A'(s)} f(a−b)) / |A'(s)|²
    ≤ 2·(Σ_x R_A⁻(x)^{m+1}·f(x)) / (Σ_x R_A⁻(x)^{m+1})`.

Proof (KM §4.1): with `S = ∑_x R_A⁻(x)^{m+1}` and threshold
`T = S/(2·|A|^{m+1})`, the median bound
`sum_sq_siftSetGen_le_of_card_le258` (plus `sum_card_siftSetGen258`)
shows the shifts with `|A'(s)|² ≥ T²` carry at least half of
`∑_s|A'(s)|² = S` (`sum_sq_siftSetGen258`); Prop 4.1(iii)
(`weighted_pigeonhole_ge241`, Sub241) with
`g(s) = Σ_{a,b∈A'(s)} f(a−b)`, `h(s) = |A'(s)|²`, `τ = 1/2`, using
`sum_sift_weighted_gen258`, gives the weight bound. This is
`exists_sift_median256` (Sub258KmBlock) at `k = 2` generalized to all
`k = m+1`; see `exists_sift_median_one258` for the `k = 2` recovery. -/
theorem exists_sift_median_gen258 (A : Finset G) (hA : A.Nonempty) (m : ℕ)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin m → G,
      (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1))
        / (2 * (A.card : ℝ) ^ (m + 1))
        ≤ ((siftSetGen258 A s).card : ℝ)
      ∧ (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
          / (((siftSetGen258 A s).card : ℝ) ^ 2)
        ≤ 2 * (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x)
          / (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1)) := by
  classical
  set S : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) with hSdef
  set Wtot : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x with hWdef
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hSpos : 0 < S := sum_pow_rMinus_pos258 A hA m
  have hsumh : (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ) ^ 2) = S :=
    sum_sq_siftSetGen258 A m
  have hsumg : (∑ s : Fin m → G,
        ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
      = Wtot := sum_sift_weighted_gen258 A m f
  set T : ℝ := S / (2 * (A.card : ℝ) ^ (m + 1)) with hTdef
  have hTpos : 0 < T := by
    rw [hTdef]
    positivity
  -- The "large" shifts (`|A'(s)|² ≥ T²`) carry at least half of `S`.
  have hlarge : (1 / 2 : ℝ) * (∑ s : Fin m → G, ((siftSetGen258 A s).card : ℝ) ^ 2)
      ≤ ∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => T ^ 2 ≤ ((siftSetGen258 A s).card : ℝ) ^ 2),
        ((siftSetGen258 A s).card : ℝ) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin m → G => T ^ 2 ≤ ((siftSetGen258 A s).card : ℝ) ^ 2)
      (fun s => ((siftSetGen258 A s).card : ℝ) ^ 2)
    rw [hsumh] at hsplit
    have hsub : Finset.univ.filter
          (fun s : Fin m → G => ¬ T ^ 2 ≤ ((siftSetGen258 A s).card : ℝ) ^ 2)
        ⊆ Finset.univ.filter
          (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ≤ T) := by
      intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨hs.1, ?_⟩
      have hnot : ((siftSetGen258 A s).card : ℝ) ^ 2 < T ^ 2 :=
        lt_of_not_ge hs.2
      by_contra hcon
      have hlt : T < ((siftSetGen258 A s).card : ℝ) := lt_of_not_ge hcon
      have hpow : T ^ 2 < (((siftSetGen258 A s).card : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hlt hTpos.le (by norm_num)
      linarith [hnot, hpow]
    have hsmall_le_not : (∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => ¬ T ^ 2 ≤ ((siftSetGen258 A s).card : ℝ) ^ 2),
        ((siftSetGen258 A s).card : ℝ) ^ 2)
        ≤ ∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ≤ T),
        ((siftSetGen258 A s).card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun s _ _ => by positivity)
    have hsmall_le : (∑ s ∈ Finset.univ.filter
          (fun s : Fin m → G => ¬ T ^ 2 ≤ ((siftSetGen258 A s).card : ℝ) ^ 2),
        ((siftSetGen258 A s).card : ℝ) ^ 2) ≤ S / 2 := by
      have hmed := sum_sq_siftSetGen_le_of_card_le258 A m hTpos.le
      have hTeq : T * (A.card : ℝ) ^ (m + 1) = S / 2 := by
        have hApowpos : (0 : ℝ) < (A.card : ℝ) ^ (m + 1) :=
          pow_pos hAcardpos _
        rw [hTdef]
        field_simp
      rw [hTeq] at hmed
      exact le_trans hsmall_le_not hmed
    rw [hsumh]
    linarith [hsplit, hsmall_le]
  -- Prop 4.1(iii) selection.
  obtain ⟨s, _hs, hHs, hWs⟩ := weighted_pigeonhole_ge241
    (Finset.univ : Finset (Fin m → G))
    (fun s : Fin m → G => ∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
    (fun s : Fin m → G => ((siftSetGen258 A s).card : ℝ) ^ 2)
    (fun s _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hf (a - b))
    (fun s _ => by positivity)
    (by rw [hsumh]; exact hSpos)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    hlarge
  rw [hsumg, hsumh] at hWs
  -- Size bound: `T ≤ |A'(s)|`.
  have hsize : T ≤ ((siftSetGen258 A s).card : ℝ) := by
    by_contra hcon
    have hlt : ((siftSetGen258 A s).card : ℝ) < T := lt_of_not_ge hcon
    have hpow : (((siftSetGen258 A s).card : ℝ)) ^ 2 < T ^ 2 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
    linarith [hHs, hpow]
  have hcardpos : (0 : ℝ) < ((siftSetGen258 A s).card : ℝ) :=
    lt_of_lt_of_le hTpos hsize
  refine ⟨s, hsize, ?_⟩
  rw [div_le_iff₀ (pow_pos hcardpos 2)]
  have hWs' : (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
      ≤ (2 * Wtot / S) * (((siftSetGen258 A s).card : ℝ) ^ 2) := by
    have heq : (Wtot / S) / (1 / 2 : ℝ) = 2 * Wtot / S := by
      field_simp
    rw [heq] at hWs
    exact hWs
  exact hWs'

/-- **Cross-multiplied form of KM Lemma 4.2 at general `k = m+1`**
(division-free): some tuple `s` satisfies
`S ≤ 2·|A|^{m+1}·|A'(s)|` and
`(Σ_{a,b∈A'(s)} f(a−b))·S ≤ 2·(Σ_x R_A⁻(x)^{m+1}·f(x))·|A'(s)|²`,
where `S = ∑_x R_A⁻(x)^{m+1}`. -/
theorem exists_sift_median_cross_gen258 (A : Finset G) (hA : A.Nonempty)
    (m : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Fin m → G,
      (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1))
        ≤ 2 * (A.card : ℝ) ^ (m + 1) * ((siftSetGen258 A s).card : ℝ)
      ∧ (∑ a ∈ siftSetGen258 A s, ∑ b ∈ siftSetGen258 A s, f (a - b))
          * (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1))
        ≤ 2 * (∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x)
          * (((siftSetGen258 A s).card : ℝ) ^ 2) := by
  classical
  obtain ⟨s, hsize, hweight⟩ := exists_sift_median_gen258 A hA m f hf
  set S : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) with hSdef
  set Wtot : ℝ := ∑ x : G, ((rMinus241 A x : ℝ)) ^ (m + 1) * f x with hWdef
  have hAcardpos : (0 : ℝ) < (A.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hA
  have hSpos : 0 < S := sum_pow_rMinus_pos258 A hA m
  have hdenpos : (0 : ℝ) < 2 * (A.card : ℝ) ^ (m + 1) := by positivity
  have hTpos : (0 : ℝ) < S / (2 * (A.card : ℝ) ^ (m + 1)) :=
    div_pos hSpos hdenpos
  have hcardpos : (0 : ℝ) < ((siftSetGen258 A s).card : ℝ) :=
    lt_of_lt_of_le hTpos hsize
  refine ⟨s, ?_, ?_⟩
  · have h := (div_le_iff₀ hdenpos).mp hsize
    have heq : ((siftSetGen258 A s).card : ℝ) * (2 * (A.card : ℝ) ^ (m + 1))
        = 2 * (A.card : ℝ) ^ (m + 1) * ((siftSetGen258 A s).card : ℝ) := by ring
    rw [heq] at h
    exact h
  · have h1 := (div_le_iff₀ (pow_pos hcardpos 2)).mp hweight
    have h2 := mul_le_mul_of_nonneg_right h1 hSpos.le
    have heq : (2 * Wtot / S) * (((siftSetGen258 A s).card : ℝ) ^ 2) * S
        = 2 * Wtot * (((siftSetGen258 A s).card : ℝ) ^ 2) := by
      field_simp
    rw [heq] at h2
    exact h2

/-- At `m = 1` the tuple sifted set is the single-shift sifted set of
Sub241: `A'(t) = siftSet241 A (t 0)` for `t : Fin 1 → G`. -/
theorem siftSetGen_one258 (A : Finset G) (t : Fin 1 → G) :
    siftSetGen258 A t = siftSet241 A (t 0) := by
  ext a
  simp only [mem_siftSetGen258, mem_siftSet241]
  constructor
  · rintro ⟨haA, h⟩
    exact ⟨haA, h 0⟩
  · rintro ⟨haA, h0⟩
    refine ⟨haA, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj]
    exact h0

/-- **`k = 2` recovery**: KM Lemma 4.2 at general `k`, specialized to
`m = 1`, is exactly `Sub258KmBlock.exists_sift_median256` (same size
and weight bounds, with `siftSet241 A s = A ∩ (A+s)`). -/
theorem exists_sift_median_one258 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : G,
      (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2) / (2 * (A.card : ℝ) ^ 2)
        ≤ ((siftSet241 A s).card : ℝ)
      ∧ (∑ a ∈ siftSet241 A s, ∑ b ∈ siftSet241 A s, f (a - b))
          / (((siftSet241 A s).card : ℝ) ^ 2)
        ≤ 2 * (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2 * f x)
          / (∑ x : G, ((rMinus241 A x : ℝ)) ^ 2) := by
  classical
  obtain ⟨t, hsize, hweight⟩ := exists_sift_median_gen258 A hA 1 f hf
  refine ⟨t 0, ?_, ?_⟩
  · simpa [siftSetGen_one258 A t] using hsize
  · simpa [siftSetGen_one258 A t] using hweight

end Erdos787Analytic.Sub266KmSpectral

#print axioms Erdos787Analytic.Sub266KmSpectral.siftSetGen_cons258
#print axioms Erdos787Analytic.Sub266KmSpectral.sum_card_siftSetGen258
#print axioms Erdos787Analytic.Sub266KmSpectral.count_siftGen258
#print axioms Erdos787Analytic.Sub266KmSpectral.sum_sift_weighted_gen258
#print axioms Erdos787Analytic.Sub266KmSpectral.sum_sq_siftSetGen258
#print axioms Erdos787Analytic.Sub266KmSpectral.sum_pow_rMinus_pos258
#print axioms Erdos787Analytic.Sub266KmSpectral.sum_sq_siftSetGen_le_of_card_le258
#print axioms Erdos787Analytic.Sub266KmSpectral.exists_sift_median_gen258
#print axioms Erdos787Analytic.Sub266KmSpectral.exists_sift_median_cross_gen258
#print axioms Erdos787Analytic.Sub266KmSpectral.exists_sift_median_one258
