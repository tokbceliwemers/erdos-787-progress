import Mathlib

/-!
# Sub491 (scratch): Suen / FKG form — Bernoulli product bound and its
fixed-size transfer, corrected

Scratch only: `C:\Temp\opencode\sub491_suen.lean` (+ `.md`).
Namespace `Sub491Suen`. Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub491_suen.lean`. No `sorry`.

## What is proved

For a finite graph (edges given by a relation `E`) on a finset `A`, `n = |A|`,
and the Bernoulli product measure (each vertex included independently with
probability `p`), formalized as finite sums over `A.powerset`:

1. **FKG** (`fkg491`, `fkg_anti491`, §1): for increasing (resp. decreasing)
   `f g`, `E[f]·E[g] ≤ E[f·g]`, by induction on the coordinate set.
2. **Suen/FKG Bernoulli lower bound** (§2): with `N` the number of ordered
   edges and `Ψ(U) = ∏_{edges e} 1{e ⊄ U}`,
   `bernExp_noEdge_ge491S : (1 - p^2)^N ≤ E_p[Ψ]`, hence
   `Real.exp (-2·N·p^2) ≤ E_p[Ψ]` when `p^2 ≤ 1/2`
   (`bernExp_noEdge_ge_exp491S`). No `Δ`/dependency hypothesis is needed for
   the product measure: FKG iteration gives the product directly.
3. **Monotonicity** (§3): `ratio` `a_j = #Good_j / C(n,j)` is decreasing in
   `j` (`ratio_succ_le491S`, `ratio_le_ratio_of_le491S`), by the
   `(j+1)·Good_{j+1} ≤ (n-j)·Good_j` double count.
4. **Transfer inequality** (§4, the correct form):
   `bernExp_noEdge_le_lower_add491S : E_p[Ψ] ≤ lowerTail(p,n,kf) + a_kf`,
   where `lowerTail` is the exact binomial lower tail
   `Σ_{j<kf} C(n,j) p^j (1-p)^(n-j)`. Consequently
   `a_kf ≥ exp(-2·N·p^2) - lowerTail`, and existence of a good `kf`-set
   follows **under the explicit hypothesis**
   `lowerTail < exp(-2·N·p^2)` (`exists_indep_of_lower_lt_exp491S`), or
   under the explicit crude Chernoff-type sufficient condition of §5
   (`exists_indep_of_explicit491S`).
5. **Sum-graph application** (§6): `exists_noPair_subset491_suen_v2` —
   the same conditional statement for `E a b ↔ a ≠ b ∧ a+b ∈ Y` on
   `A ⊆ ℤ`.

## What is *false* (and not claimed)

The suggested numeric route "take `K = kf^2`, `a_kf ≥ exp(-2μ_K) - exp(-cK)`,
then `log|A| ≥ 1000·kf^3` gives existence for arbitrary `A, Y`" is **false**:
positivity of `exp(-2μ_K) - exp(-cK)` requires `2μ_K ≲ cK`, i.e.
`K · density ≲ 1`, which is incompatible with `K ≫ kf` at density `≈ 1/2`.
Indeed no hypothesis depending only on `(n, kf, log n, density)` can work:
the parity (two-cliques) graph has density `≈ 1/2`, `μ = O(1)` at `kf = 3`,
`D_e ≤ 1/2`, yet independence number `2` for arbitrarily large `n`
(`parity_counterexample_suen`, §7; compare Sub530Janson). The Bernoulli
bound is true because FKG needs product measure; the parity obstruction is
a fixed-size phenomenon, and the transfer above isolates exactly the extra
hypothesis (lower tail beaten by the Bernoulli bound) that the parity and
complete graphs violate. The dense application therefore still needs a
pseudo-random input of pool/equidistribution type (Sub491Janson's
`PoolHyp491`); see the `.md`.
-/

namespace Erdos787Analytic.Sub532Suen

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## §1. Bernoulli expectation on finsets and FKG -/

/-- Bernoulli weight of `U ⊆ A`: `p^|U| (1-p)^(|A|-|U|)`. -/
def bernWeight491 (p : ℝ) (A U : Finset α) : ℝ :=
  p ^ U.card * (1 - p) ^ (A.card - U.card)

/-- Bernoulli expectation over subsets of `A` (finite sum). -/
def bernExp491 (p : ℝ) (A : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ U ∈ A.powerset, bernWeight491 p A U * f U

theorem bernWeight_nonneg491 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A U : Finset α) :
    0 ≤ bernWeight491 p A U :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Splitting the Bernoulli expectation at one coordinate `a ∉ A`. -/
theorem bernExp_insert491 {p : ℝ} {a : α} {A : Finset α} (ha : a ∉ A)
    (f : Finset α → ℝ) :
    bernExp491 p (insert a A) f
      = (1 - p) * bernExp491 p A f
        + p * bernExp491 p A (fun S => f (insert a S)) := by
  unfold bernExp491
  rw [Finset.sum_powerset_insert ha]
  have h1 : ∀ t ∈ A.powerset,
      bernWeight491 p (insert a A) t * f t
        = (1 - p) * (bernWeight491 p A t * f t) := by
    intro t ht
    have htA : t ⊆ A := Finset.mem_powerset.mp ht
    have htle : t.card ≤ A.card := Finset.card_le_card htA
    unfold bernWeight491
    rw [Finset.card_insert_of_notMem ha]
    have he : A.card + 1 - t.card = (A.card - t.card) + 1 := by omega
    rw [he, pow_succ]
    ring
  have h2 : ∀ t ∈ A.powerset,
      bernWeight491 p (insert a A) (insert a t) * f (insert a t)
        = p * (bernWeight491 p A t * f (insert a t)) := by
    intro t ht
    have htA : t ⊆ A := Finset.mem_powerset.mp ht
    have hat : a ∉ t := fun h => ha (htA h)
    unfold bernWeight491
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hat]
    have he : A.card + 1 - (t.card + 1) = A.card - t.card := by omega
    rw [he, pow_succ]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- Total Bernoulli weight is `1`. -/
theorem bernExp_const_one491 (p : ℝ) (A : Finset α) :
    bernExp491 p A (fun _ => 1) = 1 := by
  induction A using Finset.induction_on with
  | empty => simp [bernExp491, bernWeight491]
  | @insert a A ha ih =>
    rw [bernExp_insert491 ha, ih]
    ring

theorem bernExp_mono491 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α)
    {f g : Finset α → ℝ} (h : ∀ U, f U ≤ g U) :
    bernExp491 p A f ≤ bernExp491 p A g := by
  unfold bernExp491
  exact Finset.sum_le_sum fun U _ =>
    mul_le_mul_of_nonneg_left (h U) (bernWeight_nonneg491 hp0 hp1 A U)

theorem bernExp_nonneg491 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α)
    {f : Finset α → ℝ} (h : ∀ U, 0 ≤ f U) :
    0 ≤ bernExp491 p A f := by
  unfold bernExp491
  exact Finset.sum_nonneg fun U _ =>
    mul_nonneg (bernWeight_nonneg491 hp0 hp1 A U) (h U)

theorem bernExp_sub491 (p : ℝ) (A : Finset α) (f g : Finset α → ℝ) :
    bernExp491 p A (fun U => f U - g U)
      = bernExp491 p A f - bernExp491 p A g := by
  simp [bernExp491, mul_sub, Finset.sum_sub_distrib]

theorem bernExp_neg491 (p : ℝ) (A : Finset α) (f : Finset α → ℝ) :
    bernExp491 p A (fun U => -f U) = -bernExp491 p A f := by
  simp [bernExp491, mul_neg, Finset.sum_neg_distrib]

/-- `E[1{a ∈ U}] = p`. -/
theorem bernExp_mem491 {p : ℝ} {a : α} {A : Finset α} (ha : a ∈ A) :
    bernExp491 p A (fun U => if a ∈ U then (1 : ℝ) else 0) = p := by
  have hAeq : insert a (A.erase a) = A := Finset.insert_erase ha
  rw [← hAeq, bernExp_insert491 (Finset.notMem_erase a A)]
  have hz : bernExp491 p (A.erase a) (fun U => if a ∈ U then (1 : ℝ) else 0) = 0 := by
    unfold bernExp491
    apply Finset.sum_eq_zero
    intro U hU
    have hsub : U ⊆ A.erase a := Finset.mem_powerset.mp hU
    have haU : a ∉ U := fun h => (Finset.notMem_erase a A) (hsub h)
    simp [haU]
  have hfun : (fun S : Finset α => if a ∈ insert a S then (1 : ℝ) else 0)
      = fun _ => 1 := by
    funext S
    simp
  rw [hz, hfun, bernExp_const_one491]
  ring

/-- `E[1{a,b ∈ U}] = p^2` for `a ≠ b`, `a,b ∈ A`. -/
theorem bernExp_both_mem491 {p : ℝ} {a b : α} {A : Finset α}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    bernExp491 p A (fun U => if a ∈ U ∧ b ∈ U then (1 : ℝ) else 0) = p ^ 2 := by
  have hAeq : insert a (A.erase a) = A := Finset.insert_erase ha
  rw [← hAeq, bernExp_insert491 (Finset.notMem_erase a A)]
  have hz : bernExp491 p (A.erase a)
      (fun U => if a ∈ U ∧ b ∈ U then (1 : ℝ) else 0) = 0 := by
    unfold bernExp491
    apply Finset.sum_eq_zero
    intro U hU
    have hsub : U ⊆ A.erase a := Finset.mem_powerset.mp hU
    have haU : a ∉ U := fun h => (Finset.notMem_erase a A) (hsub h)
    simp [haU]
  have hba : b ≠ a := Ne.symm hab
  have hfun : (fun S : Finset α =>
        if a ∈ insert a S ∧ b ∈ insert a S then (1 : ℝ) else 0)
      = fun S => if b ∈ S then (1 : ℝ) else 0 := by
    funext S
    simp [Finset.mem_insert, hba]
  have hbmem : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
  rw [hz, hfun, bernExp_mem491 hbmem]
  ring

/-- `E[1{a,b ∉ both}] = 1 - p^2`. -/
theorem bernExp_not_both_mem491 {p : ℝ} {a b : α} {A : Finset α}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    bernExp491 p A (fun U => if a ∈ U ∧ b ∈ U then (0 : ℝ) else 1) = 1 - p ^ 2 := by
  have hfun : (fun U : Finset α => if a ∈ U ∧ b ∈ U then (0 : ℝ) else 1)
      = fun U => 1 - (if a ∈ U ∧ b ∈ U then (1 : ℝ) else 0) := by
    funext U
    by_cases h : a ∈ U ∧ b ∈ U <;> simp [h]
  rw [hfun, bernExp_sub491, bernExp_const_one491, bernExp_both_mem491 hab ha hb]

/-- **FKG inequality** for product Bernoulli measure on subsets of `A`:
increasing functions are positively correlated. Induction on coordinates. -/
theorem fkg491 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) :
    ∀ f g : Finset α → ℝ,
      (∀ U V : Finset α, U ⊆ V → f U ≤ f V) →
      (∀ U V : Finset α, U ⊆ V → g U ≤ g V) →
      bernExp491 p A f * bernExp491 p A g
        ≤ bernExp491 p A (fun U => f U * g U) := by
  induction A using Finset.induction_on with
  | empty =>
    intro f g _ _
    simp [bernExp491, bernWeight491]
  | @insert a A ha ih =>
    intro f g hf hg
    have hsubins : ∀ U V : Finset α, U ⊆ V → insert a U ⊆ insert a V := by
      intro U V hUV x hx
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact Finset.mem_insert_self _ V
      · exact Finset.mem_insert_of_mem (hUV hxU)
    have hf1 : ∀ U V : Finset α, U ⊆ V →
        f (insert a U) ≤ f (insert a V) :=
      fun U V hUV => hf _ _ (hsubins U V hUV)
    have hg1 : ∀ U V : Finset α, U ⊆ V →
        g (insert a U) ≤ g (insert a V) :=
      fun U V hUV => hg _ _ (hsubins U V hUV)
    have h0 := ih f g hf hg
    have h1 := ih (fun U => f (insert a U)) (fun U => g (insert a U)) hf1 hg1
    have hXle : bernExp491 p A f
        ≤ bernExp491 p A (fun U => f (insert a U)) :=
      bernExp_mono491 hp0 hp1 A (fun U => hf U (insert a U) (by
        intro x hx
        exact Finset.mem_insert_of_mem hx))
    have hYle : bernExp491 p A g
        ≤ bernExp491 p A (fun U => g (insert a U)) :=
      bernExp_mono491 hp0 hp1 A (fun U => hg U (insert a U) (by
        intro x hx
        exact Finset.mem_insert_of_mem hx))
    rw [bernExp_insert491 ha f, bernExp_insert491 ha g,
      bernExp_insert491 ha (fun U => f U * g U)]
    set X0 := bernExp491 p A f with hX0
    set X1 := bernExp491 p A (fun U => f (insert a U)) with hX1
    set Y0 := bernExp491 p A g with hY0
    set Y1 := bernExp491 p A (fun U => g (insert a U)) with hY1
    set E0 := bernExp491 p A (fun U => f U * g U) with hE0
    set E1 := bernExp491 p A (fun U => f (insert a U) * g (insert a U)) with hE1
    have h0w : (1 - p) * (X0 * Y0) ≤ (1 - p) * E0 :=
      mul_le_mul_of_nonneg_left h0 (by linarith)
    have h1w : p * (X1 * Y1) ≤ p * E1 :=
      mul_le_mul_of_nonneg_left h1 hp0
    have hdiff : 0 ≤ p * (1 - p) * (X1 - X0) * (Y1 - Y0) := by
      have h1 : 0 ≤ X1 - X0 := sub_nonneg.mpr hXle
      have h2 : 0 ≤ Y1 - Y0 := sub_nonneg.mpr hYle
      positivity
    have hid : (1 - p) * (X0 * Y0) + p * (X1 * Y1)
        = ((1 - p) * X0 + p * X1) * ((1 - p) * Y0 + p * Y1)
          + p * (1 - p) * (X1 - X0) * (Y1 - Y0) := by ring
    linarith

/-- FKG for decreasing functions (apply FKG to `-f, -g`). -/
theorem fkg_anti491 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α)
    {f g : Finset α → ℝ}
    (hf : ∀ U V : Finset α, U ⊆ V → f V ≤ f U)
    (hg : ∀ U V : Finset α, U ⊆ V → g V ≤ g U) :
    bernExp491 p A f * bernExp491 p A g
      ≤ bernExp491 p A (fun U => f U * g U) := by
  have h := fkg491 hp0 hp1 A (fun U => -f U) (fun U => -g U)
    (fun U V hUV => neg_le_neg (hf U V hUV))
    (fun U V hUV => neg_le_neg (hg U V hUV))
  simp only [bernExp_neg491, neg_mul_neg] at h
  exact h

/-- **Iterated FKG:** the expectation of a product of nonnegative decreasing
indicators is at least the product of the expectations. -/
theorem bernExp_prod_ge491 {ι : Type*} [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) (s : Finset ι)
    (φ : ι → Finset α → ℝ)
    (hanti : ∀ (i : ι) (U V : Finset α), U ⊆ V → φ i V ≤ φ i U)
    (hnonneg : ∀ i U, 0 ≤ φ i U) :
    (∏ i ∈ s, bernExp491 p A (φ i))
      ≤ bernExp491 p A (fun U => ∏ i ∈ s, φ i U) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [bernExp_const_one491]
  | @insert a s ha ih =>
    have hΨanti : ∀ U V : Finset α, U ⊆ V →
        (∏ i ∈ s, φ i V) ≤ ∏ i ∈ s, φ i U := by
      intro U V hUV
      exact Finset.prod_le_prod₀ (fun i _ => hnonneg i V)
        (fun i _ => hanti i U V hUV)
    have hΨnn : ∀ U, 0 ≤ ∏ i ∈ s, φ i U :=
      fun U => Finset.prod_nonneg fun i _ => hnonneg i U
    have hfkg := fkg_anti491 hp0 hp1 A (hanti a) hΨanti
    have hfun : (fun U => φ a U * ∏ i ∈ s, φ i U)
        = (fun U => ∏ i ∈ insert a s, φ i U) := by
      funext U
      rw [Finset.prod_insert ha]
    rw [Finset.prod_insert ha]
    calc bernExp491 p A (φ a) * ∏ i ∈ s, bernExp491 p A (φ i)
        ≤ bernExp491 p A (φ a) * bernExp491 p A (fun U => ∏ i ∈ s, φ i U) :=
          mul_le_mul_of_nonneg_left ih
            (bernExp_nonneg491 hp0 hp1 A (hnonneg a))
      _ ≤ bernExp491 p A (fun U => ∏ i ∈ insert a s, φ i U) := by
          rw [← hfun]
          exact hfkg

/-! ## §2. Graph events, Bernoulli lower bound (Suen form, Δ-free) -/

/-- `exp(-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub491 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : (1 : ℝ) + 2 * x ≤ Real.exp (2 * x) := by
    have h := Real.add_one_le_exp (2 * x)
    linarith
  have hpos : (0 : ℝ) < 1 + 2 * x := by linarith
  have h3 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h1
  have h4 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hx0 (show (0 : ℝ) ≤ 1 - 2 * x by linarith)]
  have h2 : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [show (-2 * x) = -(2 * x) by ring, Real.exp_neg]
  rw [h2]
  exact le_trans h3 h4

variable {E : α → α → Prop} [DecidableRel E]

/-- `S` is `E`-independent. -/
def Indep491S (E : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ E a b

instance decidablePredIndep491S (E : α → α → Prop) [DecidableRel E] :
    DecidablePred (Indep491S E) := by
  intro S
  unfold Indep491S
  infer_instance

/-- Independent `i`-subsets of `A`. -/
def Good491S (E : α → α → Prop) [DecidableRel E] (A : Finset α) (i : ℕ) :
    Finset (Finset α) :=
  (A.powersetCard i).filter (Indep491S E)

theorem mem_good491S {A : Finset α} {i : ℕ} {S : Finset α} :
    S ∈ Good491S E A i ↔ S ⊆ A ∧ S.card = i ∧ Indep491S E S := by
  simp [Good491S, Finset.mem_powersetCard, and_assoc]

/-- Ordered edges inside `A`. -/
def edgeOrd491S (E : α → α → Prop) [DecidableRel E] (A : Finset α) :
    Finset (α × α) :=
  (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ E e.1 e.2)

/-- Indicator (as a product over ordered edges) that `U` contains no edge. -/
def noEdgeInd491S (E : α → α → Prop) [DecidableRel E] (A U : Finset α) : ℝ :=
  ∏ e ∈ edgeOrd491S E A, (if e.1 ∈ U ∧ e.2 ∈ U then (0 : ℝ) else 1)

theorem noEdgeInd_eq_indep491S {A U : Finset α} (hU : U ⊆ A) :
    noEdgeInd491S E A U = if Indep491S E U then (1 : ℝ) else 0 := by
  unfold noEdgeInd491S
  by_cases hInd : Indep491S E U
  · rw [if_pos hInd]
    apply Finset.prod_eq_one
    intro e he
    obtain ⟨hmem, hne, hE⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp hmem
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hInd e.1 h1 e.2 h2 hne hE
  · rw [if_neg hInd]
    unfold Indep491S at hInd
    push_neg at hInd
    obtain ⟨a, haU, b, hbU, hab, hE⟩ := hInd
    apply Finset.prod_eq_zero (s := edgeOrd491S E A) (i := (a, b))
    · unfold edgeOrd491S
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU haU, hU hbU⟩, hab, hE⟩
    · simp [haU, hbU]

/-- **Bernoulli lower bound (product form):**
`(1-p^2)^N ≤ E_p[1{no edge}]`, `N = #ordered edges`. FKG iteration;
no dependency/`Δ` hypothesis is used. -/
theorem bernExp_noEdge_ge491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) :
    (1 - p ^ 2) ^ (edgeOrd491S E A).card
      ≤ bernExp491 p A (noEdgeInd491S E A) := by
  set s := edgeOrd491S E A with hs
  set φ : α × α → Finset α → ℝ :=
    fun e U => if e.1 ∈ U ∧ e.2 ∈ U then (0 : ℝ) else 1 with hφ
  have hanti : ∀ (e : α × α) (U V : Finset α), U ⊆ V → φ e V ≤ φ e U := by
    intro e U V hUV
    by_cases hV : e.1 ∈ V ∧ e.2 ∈ V
    · have hV0 : φ e V = 0 := by simp [hφ, hV]
      rw [hV0]
      simp only [hφ]
      split_ifs <;> norm_num
    · have hU : ¬ (e.1 ∈ U ∧ e.2 ∈ U) :=
        fun h => hV ⟨hUV h.1, hUV h.2⟩
      have hV1 : φ e V = 1 := by simp [hφ, hV]
      have hU1 : φ e U = 1 := by simp [hφ, hU]
      rw [hV1, hU1]
  have hnonneg : ∀ e U, 0 ≤ φ e U := by
    intro e U
    simp only [hφ]
    split_ifs <;> norm_num
  have hprod := bernExp_prod_ge491 hp0 hp1 A s φ hanti hnonneg
  have hconst : (∏ e ∈ s, bernExp491 p A (φ e)) = (1 - p ^ 2) ^ s.card := by
    rw [← Finset.prod_const (1 - p ^ 2)]
    apply Finset.prod_congr rfl
    intro e he
    obtain ⟨hmem, hne, -⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp hmem
    exact bernExp_not_both_mem491 hne he1 he2
  rw [hconst] at hprod
  exact hprod

/-- **Bernoulli lower bound (exponential form):**
`exp(-2·N·p^2) ≤ E_p[1{no edge}]` when `p^2 ≤ 1/2`. -/
theorem bernExp_noEdge_ge_exp491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp2 : p ^ 2 ≤ 1 / 2) (A : Finset α) :
    Real.exp (-2 * ((edgeOrd491S E A).card : ℝ) * p ^ 2)
      ≤ bernExp491 p A (noEdgeInd491S E A) := by
  have h1 : (Real.exp (-2 * p ^ 2)) ^ (edgeOrd491S E A).card
      ≤ (1 - p ^ 2) ^ (edgeOrd491S E A).card :=
    pow_le_pow_left₀ (Real.exp_nonneg _)
      (exp_neg_two_mul_le_one_sub491 (by positivity) hp2) _
  have h2 : (Real.exp (-2 * p ^ 2)) ^ (edgeOrd491S E A).card
      = Real.exp (-2 * ((edgeOrd491S E A).card : ℝ) * p ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact le_trans h1 (bernExp_noEdge_ge491S hp0 hp1 A)

/-! ## §3. Monotonicity of the fixed-size good ratios -/

/-- The double count `(j+1)·#Good_{j+1} ≤ (n-j)·#Good_j`. -/
theorem good_step491S (A : Finset α) (j : ℕ) (hj : j < A.card) :
    (j + 1) * (Good491S E A (j + 1)).card
      ≤ (A.card - j) * (Good491S E A j).card := by
  have hle : ((Good491S E A (j + 1)).sigma (fun T => T)).card
      ≤ ((Good491S E A j).sigma (fun S => A \ S)).card := by
    apply Finset.card_le_card_of_injOn (fun x => ⟨x.1.erase x.2, x.2⟩)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx ⊢
      obtain ⟨hxT, hxb⟩ := hx
      obtain ⟨hTsub, hTcard, hTindep⟩ := mem_good491S.mp hxT
      constructor
      · apply mem_good491S.mpr
        refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hTsub, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem hxb, hTcard]
          omega
        · intro a ha b hb hab
          exact hTindep a (Finset.mem_of_mem_erase ha) b
            (Finset.mem_of_mem_erase hb) hab
      · exact Finset.mem_sdiff.mpr ⟨hTsub hxb, Finset.notMem_erase x.2 x.1⟩
    · intro x hx y hy hEq
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hb : x.2 = y.2 := congrArg Sigma.snd hEq
      have herase : x.1.erase x.2 = y.1.erase y.2 := congrArg Sigma.fst hEq
      have hTx : x.1 = insert x.2 (x.1.erase x.2) := (Finset.insert_erase hx.2).symm
      have hTy : y.1 = insert y.2 (y.1.erase y.2) := (Finset.insert_erase hy.2).symm
      have hT : x.1 = y.1 := by rw [hTx, hTy, herase, hb]
      exact Sigma.ext hT (by rw [hb])
  rw [Finset.card_sigma, Finset.card_sigma] at hle
  have hleft : (∑ T ∈ Good491S E A (j + 1), T.card)
      = (j + 1) * (Good491S E A (j + 1)).card := by
    rw [Finset.sum_congr rfl (g := fun _ => j + 1)
      (fun T hT => (mem_good491S.mp hT).2.1)]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hright : (∑ S ∈ Good491S E A j, (A \ S).card)
      = (A.card - j) * (Good491S E A j).card := by
    have hterm : ∀ S ∈ Good491S E A j, (A \ S).card = A.card - j := by
      intro S hS
      obtain ⟨hSsub, hScard, -⟩ := mem_good491S.mp hS
      rw [Finset.card_sdiff_of_subset hSsub, hScard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hleft, hright] at hle
  exact hle

/-- Ratio of good `j`-sets among all `j`-subsets of `A`. -/
noncomputable def ratioGood491S (E : α → α → Prop) [DecidableRel E]
    (A : Finset α) (j : ℕ) : ℝ :=
  ((Good491S E A j).card : ℝ) / ((A.card.choose j : ℕ) : ℝ)

theorem ratioGood_nonneg491S (A : Finset α) (j : ℕ) :
    0 ≤ ratioGood491S E A j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ratioGood_le_one491S {A : Finset α} {j : ℕ} (hj : j ≤ A.card) :
    ratioGood491S E A j ≤ 1 := by
  have hCpos : (0 : ℝ) < ((A.card.choose j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hj
  rw [ratioGood491S, div_le_one hCpos]
  have hle : (Good491S E A j).card ≤ (A.powersetCard j).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Finset.card_powersetCard] at hle
  exact_mod_cast hle

theorem ratioGood_succ_le491S {A : Finset α} {j : ℕ} (hj : j < A.card) :
    ratioGood491S E A (j + 1) ≤ ratioGood491S E A j := by
  have hC1 : (0 : ℝ) < ((A.card.choose (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hj
  have hC2 : (0 : ℝ) < ((A.card.choose j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hj.le
  have hstepR : ((Good491S E A (j + 1)).card : ℝ) * ((j : ℝ) + 1)
      ≤ ((Good491S E A j).card : ℝ) * ((A.card : ℝ) - (j : ℝ)) := by
    have h := good_step491S (E := E) A j hj
    have hR : (((j + 1) * (Good491S E A (j + 1)).card : ℕ) : ℝ)
        ≤ (((A.card - j) * (Good491S E A j).card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hj.le] at hR
    calc ((Good491S E A (j + 1)).card : ℝ) * ((j : ℝ) + 1)
        = ((j : ℝ) + 1) * ((Good491S E A (j + 1)).card : ℝ) := by ring
      _ ≤ ((A.card : ℝ) - (j : ℝ)) * ((Good491S E A j).card : ℝ) := hR
      _ = ((Good491S E A j).card : ℝ) * ((A.card : ℝ) - (j : ℝ)) := by ring
  have hchooseR : ((A.card.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1)
      = ((A.card.choose j : ℕ) : ℝ) * ((A.card : ℝ) - (j : ℝ)) := by
    have h := Nat.choose_succ_right_eq A.card j
    have hR : (((A.card.choose (j + 1)) * (j + 1) : ℕ) : ℝ)
        = (((A.card.choose j) * (A.card - j) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub hj.le] at hR
    exact hR
  rw [ratioGood491S, ratioGood491S, div_le_div_iff₀ hC1 hC2]
  have hkey : (((Good491S E A (j + 1)).card : ℝ)
        * ((A.card.choose j : ℕ) : ℝ)) * ((j : ℝ) + 1)
      ≤ (((Good491S E A j).card : ℝ)
        * ((A.card.choose (j + 1) : ℕ) : ℝ)) * ((j : ℝ) + 1) := by
    calc (((Good491S E A (j + 1)).card : ℝ)
          * ((A.card.choose j : ℕ) : ℝ)) * ((j : ℝ) + 1)
        = (((Good491S E A (j + 1)).card : ℝ) * ((j : ℝ) + 1))
          * ((A.card.choose j : ℕ) : ℝ) := by ring
      _ ≤ (((Good491S E A j).card : ℝ) * ((A.card : ℝ) - (j : ℝ)))
          * ((A.card.choose j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hstepR hC2.le
      _ = ((Good491S E A j).card : ℝ)
          * (((A.card.choose j : ℕ) : ℝ) * ((A.card : ℝ) - (j : ℝ))) := by ring
      _ = ((Good491S E A j).card : ℝ)
          * (((A.card.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1)) := by
          rw [← hchooseR]
      _ = (((Good491S E A j).card : ℝ)
          * ((A.card.choose (j + 1) : ℕ) : ℝ)) * ((j : ℝ) + 1) := by ring
  exact le_of_mul_le_mul_right hkey (by positivity)

/-- `a_j ≤ a_kf` for `kf ≤ j ≤ n` (iterate the step). -/
theorem ratioGood_le_of_le491S {A : Finset α} {kf j : ℕ}
    (hkf : kf ≤ j) (hj : j ≤ A.card) :
    ratioGood491S E A j ≤ ratioGood491S E A kf := by
  have key : ∀ d : ℕ, kf + d ≤ A.card →
      ratioGood491S E A (kf + d) ≤ ratioGood491S E A kf := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hd' : kf + d ≤ A.card := by omega
      have hlt : kf + d < A.card := by omega
      have hstep := ratioGood_succ_le491S (E := E) hlt
      have heq : kf + (d + 1) = (kf + d) + 1 := by ring
      rw [heq]
      exact le_trans hstep (ih hd')
  have := key (j - kf) (by rw [Nat.add_sub_cancel' hkf]; exact hj)
  rwa [Nat.add_sub_cancel' hkf] at this

/-! ## §4. Binomial decomposition and the transfer inequality -/

/-- Binomial probability `C(n,j) p^j (1-p)^(n-j)`. -/
def binProb491S (p : ℝ) (n j : ℕ) : ℝ :=
  ((n.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Exact Bernoulli lower tail `P(Bin(n,p) < kf)`. -/
def lowerTail491S (p : ℝ) (n kf : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < kf), binProb491S p n j

theorem binProb_nonneg491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n j : ℕ) :
    0 ≤ binProb491S p n j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (by linarith) _)

/-- `Σ_j BinProb_j = 1`. -/
theorem sum_binProb491S (p : ℝ) (A : Finset α) :
    ∑ j ∈ Finset.range (A.card + 1), binProb491S p A.card j = 1 := by
  have h := bernExp_const_one491 p A
  unfold bernExp491 at h
  rw [Finset.sum_powerset] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  have hterm : ∀ U ∈ A.powersetCard j,
      bernWeight491 p A U * 1 = p ^ j * (1 - p) ^ (A.card - j) := by
    intro U hU
    have hcard : U.card = j := (Finset.mem_powersetCard.mp hU).2
    unfold bernWeight491
    rw [hcard]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul]
  unfold binProb491S
  ring

/-- Grouping the Bernoulli no-edge probability by `|U| = j`:
`E_p[Ψ] = Σ_j BinProb_j · a_j`. -/
theorem bernExp_noEdge_eq_sum491S {p : ℝ} (A : Finset α) :
    bernExp491 p A (noEdgeInd491S E A)
      = ∑ j ∈ Finset.range (A.card + 1),
          binProb491S p A.card j * ratioGood491S E A j := by
  unfold bernExp491
  rw [Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ A.card := by
    have := Finset.mem_range.mp hj
    omega
  have hCpos : (0 : ℝ) < ((A.card.choose j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hjle
  have hterm : ∀ U ∈ A.powersetCard j,
      bernWeight491 p A U * noEdgeInd491S E A U
        = (p ^ j * (1 - p) ^ (A.card - j))
          * (if Indep491S E U then (1 : ℝ) else 0) := by
    intro U hU
    obtain ⟨hUs, hUc⟩ := Finset.mem_powersetCard.mp hU
    unfold bernWeight491
    rw [hUc, noEdgeInd_eq_indep491S hUs]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_boole]
  have hGood : (A.powersetCard j).filter (Indep491S E) = Good491S E A j := rfl
  rw [hGood]
  unfold binProb491S ratioGood491S
  field_simp

/-- **Transfer inequality (correct form):**
`E_p[Ψ] ≤ lowerTail(p,n,kf) + a_kf`. -/
theorem bernExp_noEdge_le_lower_add491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A : Finset α} {kf : ℕ} (hkf : kf ≤ A.card) :
    bernExp491 p A (noEdgeInd491S E A)
      ≤ lowerTail491S p A.card kf + ratioGood491S E A kf := by
  rw [bernExp_noEdge_eq_sum491S]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (A.card + 1))
    (fun j => j < kf)
    (fun j => binProb491S p A.card j * ratioGood491S E A j)).symm
  rw [hpart]
  have hsmall : (∑ j ∈ (Finset.range (A.card + 1)).filter (fun j => j < kf),
        binProb491S p A.card j * ratioGood491S E A j)
      ≤ lowerTail491S p A.card kf := by
    unfold lowerTail491S
    apply Finset.sum_le_sum
    intro j hj
    have hjle : j ≤ A.card := by
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega
    have hle1 := ratioGood_le_one491S (E := E) hjle
    have hnn := ratioGood_nonneg491S (E := E) A j
    calc binProb491S p A.card j * ratioGood491S E A j
        ≤ binProb491S p A.card j * 1 :=
          mul_le_mul_of_nonneg_left hle1 (binProb_nonneg491S hp0 hp1 _ _)
      _ = binProb491S p A.card j := mul_one _
  have hlarge : (∑ j ∈ (Finset.range (A.card + 1)).filter (fun j => ¬ j < kf),
        binProb491S p A.card j * ratioGood491S E A j)
      ≤ ratioGood491S E A kf := by
    have hterm : ∀ j ∈ (Finset.range (A.card + 1)).filter (fun j => ¬ j < kf),
        binProb491S p A.card j * ratioGood491S E A j
          ≤ binProb491S p A.card j * ratioGood491S E A kf := by
      intro j hj
      obtain ⟨hjrange, hjkf⟩ := Finset.mem_filter.mp hj
      have hjle : j ≤ A.card := by
        have h1 := Finset.mem_range.mp hjrange
        omega
      exact mul_le_mul_of_nonneg_left
        (ratioGood_le_of_le491S (E := E) (by omega) hjle)
        (binProb_nonneg491S hp0 hp1 _ _)
    have hsumle : (∑ j ∈ (Finset.range (A.card + 1)).filter (fun j => ¬ j < kf),
          binProb491S p A.card j)
        ≤ ∑ j ∈ Finset.range (A.card + 1), binProb491S p A.card j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => binProb_nonneg491S hp0 hp1 _ _)
    rw [sum_binProb491S] at hsumle
    calc (∑ j ∈ (Finset.range (A.card + 1)).filter (fun j => ¬ j < kf),
          binProb491S p A.card j * ratioGood491S E A j)
        ≤ ∑ j ∈ (Finset.range (A.card + 1)).filter (fun j => ¬ j < kf),
          binProb491S p A.card j * ratioGood491S E A kf :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ (Finset.range (A.card + 1)).filter (fun j => ¬ j < kf),
          binProb491S p A.card j) * ratioGood491S E A kf := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ratioGood491S E A kf :=
          mul_le_mul_of_nonneg_right hsumle (ratioGood_nonneg491S A kf)
      _ = ratioGood491S E A kf := one_mul _
  linarith

/-- Rearranged: `exp(-2·N·p^2) - lowerTail ≤ a_kf`. -/
theorem exp_sub_lower_le_ratio491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp2 : p ^ 2 ≤ 1 / 2) {A : Finset α} {kf : ℕ} (hkf : kf ≤ A.card) :
    Real.exp (-2 * ((edgeOrd491S E A).card : ℝ) * p ^ 2)
        - lowerTail491S p A.card kf
      ≤ ratioGood491S E A kf := by
  have h1 := bernExp_noEdge_ge_exp491S (E := E) hp0 hp1 hp2 A
  have h2 := bernExp_noEdge_le_lower_add491S (E := E) hp0 hp1 hkf
  linarith

/-- **Existence under the explicit transfer hypothesis:**
if `lowerTail < exp(-2·N·p^2)` then a good `kf`-set exists. -/
theorem exists_indep_of_lower_lt_exp491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp2 : p ^ 2 ≤ 1 / 2) {A : Finset α} {kf : ℕ} (hkf : kf ≤ A.card)
    (hlt : lowerTail491S p A.card kf
        < Real.exp (-2 * ((edgeOrd491S E A).card : ℝ) * p ^ 2)) :
    ∃ U ⊆ A, U.card = kf ∧ Indep491S E U := by
  have hratio : 0 < ratioGood491S E A kf := by
    have h := exp_sub_lower_le_ratio491S (E := E) hp0 hp1 hp2 hkf
    linarith
  have hCpos : (0 : ℝ) < ((A.card.choose kf : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkf
  have hGpos : (0 : ℝ) < ((Good491S E A kf).card : ℝ) := by
    have hmul := mul_pos hratio hCpos
    unfold ratioGood491S at hmul
    rwa [div_mul_cancel₀ _ (ne_of_gt hCpos)] at hmul
  have hGnat : 0 < (Good491S E A kf).card := by exact_mod_cast hGpos
  obtain ⟨U, hU⟩ := Finset.card_pos.mp hGnat
  obtain ⟨hUsub, hUcard, hUindep⟩ := mem_good491S.mp hU
  exact ⟨U, hUsub, hUcard, hUindep⟩

/-! ## §5. Crude explicit lower-tail bound and existence corollary -/

/-- **Crude lower-tail bound:** if `1 ≤ n·p` and `2·kf ≤ n`, then
`lowerTail ≤ kf · (n·p)^kf · exp(-n·p/2)`. (Each term is bounded by
`(1-p)^(n-j) ≤ exp(-p(n-j)) ≤ exp(-np/2)` times `C(n,j)p^j ≤ (np)^kf`.) -/
theorem lowerTail_le491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n kf : ℕ} (hK : 1 ≤ (n : ℝ) * p) (hkf2 : 2 * kf ≤ n) :
    lowerTail491S p n kf
      ≤ (kf : ℝ) * ((n : ℝ) * p) ^ kf * Real.exp (-((n : ℝ) * p) / 2) := by
  have hkn : kf ≤ n := by omega
  have hkfR : (kf : ℝ) ≤ (n : ℝ) / 2 := by
    have h : (2 : ℝ) * (kf : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkf2
    linarith
  have hterm : ∀ j ∈ Finset.range kf,
      binProb491S p n j
        ≤ ((n : ℝ) * p) ^ kf * Real.exp (-((n : ℝ) * p) / 2) := by
    intro j hj
    have hjkf : j < kf := Finset.mem_range.mp hj
    have hjle : j ≤ n := le_trans hjkf.le hkn
    have hjR : (j : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hjkf.le
    -- C(n,j) p^j ≤ (n p)^j
    have hC : ((n.choose j : ℕ) : ℝ) * p ^ j ≤ ((n : ℝ) * p) ^ j := by
      have hch : ((n.choose j : ℕ) : ℝ) ≤ ((n : ℝ) ^ j) / (j.factorial : ℝ) := by
        have h := Nat.choose_le_pow_div (α := ℝ) j n
        push_cast at h ⊢
        exact h
      have hfact : (1 : ℝ) ≤ (j.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos j
      calc ((n.choose j : ℕ) : ℝ) * p ^ j
          ≤ (((n : ℝ) ^ j) / (j.factorial : ℝ)) * p ^ j :=
            mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 _)
        _ ≤ ((n : ℝ) ^ j) * p ^ j := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp0 _)
            exact div_le_self (pow_nonneg (Nat.cast_nonneg _) _) hfact
        _ = ((n : ℝ) * p) ^ j := by rw [mul_pow]
    -- (1-p)^(n-j) ≤ exp(-p(n-j))
    have hexp1 : (1 - p) ^ (n - j) ≤ Real.exp (-p * ((n - j : ℕ) : ℝ)) := by
      have h1p : 1 - p ≤ Real.exp (-p) := by
        have h := Real.add_one_le_exp (-p)
        linarith
      have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 - p by linarith) h1p (n - j)
      have heq : (Real.exp (-p)) ^ (n - j)
          = Real.exp (-p * ((n - j : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rwa [heq] at hpow
    -- (n p)^j ≤ (n p)^kf
    have hpowle : ((n : ℝ) * p) ^ j ≤ ((n : ℝ) * p) ^ kf :=
      pow_le_pow_right₀ hK hjkf.le
    -- exp(-p(n-j)) ≤ exp(-np/2)
    have hexp2 : Real.exp (-p * ((n - j : ℕ) : ℝ))
        ≤ Real.exp (-((n : ℝ) * p) / 2) := by
      apply Real.exp_le_exp.mpr
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) :=
        Nat.cast_sub hjle
      rw [hcast]
      have hge : (n : ℝ) * p / 2 ≤ p * ((n : ℝ) - (j : ℝ)) := by
        have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - (j : ℝ) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hp0
        have e : p * ((n : ℝ) / 2) = (n : ℝ) * p / 2 := by ring
        rw [e] at h2
        exact h2
      linarith
    unfold binProb491S
    calc ((n.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n - j)
        ≤ ((n : ℝ) * p) ^ j * Real.exp (-p * ((n - j : ℕ) : ℝ)) :=
          mul_le_mul hC hexp1 (pow_nonneg (by linarith) _)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) _)
      _ ≤ ((n : ℝ) * p) ^ kf * Real.exp (-((n : ℝ) * p) / 2) :=
          mul_le_mul hpowle hexp2 (Real.exp_nonneg _)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) _)
  have hsub : (Finset.range (n + 1)).filter (fun j => j < kf)
      ⊆ Finset.range kf := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have hsumrange : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < kf),
        binProb491S p n j)
      ≤ ∑ j ∈ Finset.range kf,
          ((n : ℝ) * p) ^ kf * Real.exp (-((n : ℝ) * p) / 2) := by
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => binProb_nonneg491S hp0 hp1 _ _)
  unfold lowerTail491S
  refine le_trans hsumrange ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnn : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  -- `kf • B = kf * B`, and the stated bound is `kf * (np)^kf * exp(...)`.
  ring_nf
  exact le_rfl

/-- **Existence under the explicit sufficient condition** (crude tail bound
beaten by the Bernoulli exponential bound). -/
theorem exists_indep_of_explicit491S {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp2 : p ^ 2 ≤ 1 / 2) {A : Finset α} {kf : ℕ} (hkf : kf ≤ A.card)
    (hK : 1 ≤ (A.card : ℝ) * p) (hkf2 : 2 * kf ≤ A.card)
    (hsmall : (kf : ℝ) * ((A.card : ℝ) * p) ^ kf
        * Real.exp (-((A.card : ℝ) * p) / 2)
      < Real.exp (-2 * ((edgeOrd491S E A).card : ℝ) * p ^ 2)) :
    ∃ U ⊆ A, U.card = kf ∧ Indep491S E U := by
  apply exists_indep_of_lower_lt_exp491S hp0 hp1 hp2 hkf
  exact lt_of_le_of_lt (lowerTail_le491S hp0 hp1 hK hkf2) hsmall

/-! ## §6. Sum-graph application on `A ⊆ ℤ` -/

/-- Sum-graph edge relation: `a ≠ b` and `a + b ∈ Y`. -/
def edgeZ491S (Y : Finset ℤ) (a b : ℤ) : Prop := a ≠ b ∧ a + b ∈ Y

instance (Y : Finset ℤ) : DecidableRel (edgeZ491S Y) :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a + b ∈ Y))

theorem indep_edgeZ491S_iff (Y : Finset ℤ) (S : Finset ℤ) :
    Indep491S (edgeZ491S Y) S
      ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Y := by
  constructor
  · intro h a ha b hb hab hsum
    exact h a ha b hb hab ⟨hab, hsum⟩
  · intro h a ha b hb hab hedge
    exact h a ha b hb hab hedge.2

/-- **Application v2 (conditional Suen/FKG form):** existence of a
`kf`-subset of `A ⊆ ℤ` with no `Y`-pair, under the explicit transfer
hypothesis `lowerTail < exp(-2·N·p^2)`. This hypothesis is *not* implied
by `log|A|` large alone (§7); in the dense case it must be supplied by
additional pseudo-randomness, or replaced by the pool hypothesis. -/
theorem exists_noPair_subset491_suen_v2 (A Y : Finset ℤ) (kf : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp2 : p ^ 2 ≤ 1 / 2) (hkf : kf ≤ A.card)
    (hlt : lowerTail491S p A.card kf
      < Real.exp (-2 * ((edgeOrd491S (edgeZ491S Y) A).card : ℝ) * p ^ 2)) :
    ∃ U ⊆ A, U.card = kf ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y := by
  obtain ⟨U, hUsub, hUcard, hUindep⟩ :=
    exists_indep_of_lower_lt_exp491S (E := edgeZ491S Y) hp0 hp1 hp2 hkf hlt
  exact ⟨U, hUsub, hUcard, (indep_edgeZ491S_iff Y U).mp hUindep⟩

/-- **Application v2, explicit sufficient condition** (with the crude
lower-tail bound of §5 built in). -/
theorem exists_noPair_subset491_suen_v2_explicit (A Y : Finset ℤ) (kf : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp2 : p ^ 2 ≤ 1 / 2)
    (hkf : kf ≤ A.card) (hK : 1 ≤ (A.card : ℝ) * p) (hkf2 : 2 * kf ≤ A.card)
    (hsmall : (kf : ℝ) * ((A.card : ℝ) * p) ^ kf
        * Real.exp (-((A.card : ℝ) * p) / 2)
      < Real.exp (-2 * ((edgeOrd491S (edgeZ491S Y) A).card : ℝ) * p ^ 2)) :
    ∃ U ⊆ A, U.card = kf ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y := by
  obtain ⟨U, hUsub, hUcard, hUindep⟩ :=
    exists_indep_of_explicit491S (E := edgeZ491S Y) hp0 hp1 hp2 hkf hK hkf2 hsmall
  exact ⟨U, hUsub, hUcard, (indep_edgeZ491S_iff Y U).mp hUindep⟩

/-! ## §7. Parity counterexample: size alone cannot suffice -/

/-- **Parity obstruction:** for `Y` = evens on `A = range (2m)` (ℕ sum
graph, two cliques), every pair-free set has size `≤ 2`, for every `m`.
Hence no statement of the form "`log|A| ≥ C·kf^3` (plus density/`Δ` bounds
of the usual size) ⇒ ∃ pair-free `kf`-set" can hold for fixed-size subsets:
at `kf = 3` the conclusion fails for arbitrarily large `|A|`, although the
density is `≈ 1/2` and `μ = 3(m-1)/(2m-1) = O(1)`. The Bernoulli bound of
§2 is unaffected (it needs product measure); what fails is the transfer
without the extra hypothesis of §4–§5. -/
theorem indep_parity_card_le_two491S {m : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Finset.range (2 * m))
    (hI : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      a + b ∉ (Finset.range (2 * m)).image (fun i => 2 * i)) :
    U.card ≤ 2 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, ha, b, hb, hab, hpar⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := U) (t := Finset.range 2)
      (f := fun a : ℕ => a % 2)
      (by rw [Finset.card_range]; omega)
      (by
        intro x _
        exact Finset.mem_coe.mpr
          (Finset.mem_range.mpr (Nat.mod_lt x (by norm_num))))
  have hpar' : a % 2 = b % 2 := hpar
  have ha2 : a < 2 * m := Finset.mem_range.mp (hU ha)
  have hb2 : b < 2 * m := Finset.mem_range.mp (hU hb)
  have hsum : a + b ∈ (Finset.range (2 * m)).image (fun i => 2 * i) :=
    Finset.mem_image.mpr ⟨(a + b) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  exact hI a ha b hb hab hsum

/-- Parity counterexample at `kf = 3`, for every `m`: no pair-free
`3`-subset of `range (2m)` for `Y` = evens, however large `m` (i.e.
however large `log|A|`). -/
theorem parity_counterexample491S (m : ℕ) :
    ¬ ∃ U ⊆ Finset.range (2 * m), U.card = 3 ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
        a + b ∉ (Finset.range (2 * m)).image (fun i => 2 * i) := by
  rintro ⟨U, hU, hcard, hI⟩
  have hle := indep_parity_card_le_two491S hU hI
  omega

#print axioms fkg491
#print axioms fkg_anti491
#print axioms bernExp_prod_ge491
#print axioms bernExp_noEdge_ge491S
#print axioms bernExp_noEdge_ge_exp491S
#print axioms good_step491S
#print axioms ratioGood_succ_le491S
#print axioms bernExp_noEdge_le_lower_add491S
#print axioms exists_indep_of_lower_lt_exp491S
#print axioms lowerTail_le491S
#print axioms exists_indep_of_explicit491S
#print axioms exists_noPair_subset491_suen_v2
#print axioms exists_noPair_subset491_suen_v2_explicit
#print axioms parity_counterexample491S

end Erdos787Analytic.Sub532Suen
