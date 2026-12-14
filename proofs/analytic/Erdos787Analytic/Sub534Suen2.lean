import Mathlib

/-!
# Sub491 (scratch, second Suen file): FKG Bernoulli bound is true;
# fixed-size transfer is false — parity/complete counterexamples in ℤ

Scratch only: `C:\Temp\opencode\sub491_suen2.lean` (+ `.md`).
Namespace `Sub491Suen2`. Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub491_suen2.lean`. No `sorry`.

Prior scratch checked (read in full):

* `C:\Temp\opencode\sub491_suen.lean` (`Sub491Suen`, agent A′): FKG for the
  product Bernoulli measure, `bernExp_noEdge_ge_exp491S`, monotonicity of the
  fixed-size good ratios, the exact transfer inequality
  `E_p[Ψ] ≤ lowerTail + a_kf`, and an ℕ parity counterexample. §§1–2 below are
  that FKG/product core, trimmed and renamed (`491S → 4912`); §§3–4 are new:
  the counterexamples transported to the ℤ sum-graph form in which the
  downstream application is stated, plus the refutation of the
  `Janson491` interface of `sub491_equid.lean`.
* `C:\Temp\opencode\sub491_janson.lean` (`Sub491Janson`, agent A): the correct
  replacement under a pool hypothesis (`PoolHyp491`,
  `exists_noPair_subset491`, `janson491_exp_z` with constant `12`). The pool
  hypothesis is restated in §5 below and shown to *fail* for the parity
  family at `S = {0,1}`; its sufficiency is that file's theorem, quoted in
  the `.md`, not reproved here.
* `C:\Temp\opencode\sub491_equid.lean` (`Sub491Equid`, Sub528): the interface
  `Janson491` — `μ + Δ/2 + 1 ≤ k·log(|Ã|/k) ⇒ ∃` good `k`-set, with
  `μ = C(k,2)·yPair/C(|Ã|,2)` and `Δ = k⁴/|Ã|`. §4 below proves
  `¬ Janson4912`, the same statement: it is false as stated.

## Verdict

1. **Bernoulli (product measure): true, Δ-free.** For ordered edge count `N`,
   `exp(-2·N·p²) ≤ E_p[Ψ]` when `p² ≤ 1/2`
   (`bernExp_noEdge_ge_exp4912`), via FKG iteration
   (`bernExp_noEdge_ge4912`: `(1-p²)^N ≤ E_p[Ψ]`, no dependency hypothesis).
2. **Fixed-size subsets: the analogous bound is false, at arbitrary scale,
   with `μ, Δ` bounded — in ℤ.** For `Ã = {0,…,2m−1} ⊆ ℤ` and
   `Y = {0,2,…,4m−2}` (evens), same-parity pairs sum into `Y`, so every
   pair-free set has size `≤ 2` (`indep_parityZ_card_le_two4912`), for every
   `m`, at `kf = 3`, while `μ ≤ 3` (trivially `yPair ≤ C(|Ã|,2)`, §4;
   informally `μ = 3(m−1)/(2m−1) ≤ 3/2`), `Δslot = 81/|Ã| ≤ 1` for large
   `m`, density `≤ 1` (informally `(m−1)/(2m−1) < 1/2`), max degree
   `= m−1`. The complete graph (`Y = {0,…,4m−1}`) refutes even `kf = 2`
   (`no_good_completeZ4912`).
3. **Consequences (all formalized):**
   * `(T)` is false: `not_forall_T4912` — no implication of the form
     `kf·log(|Ã|/kf) ≥ kf²/2 + kf³ ⇒ ∃` good set holds for all `(Ã,Y,kf)`.
   * The `363·kf` log-threshold form is false:
     `not_forall_log363_4912`.
   * `Janson491` (the `sub491_equid` interface, verbatim shape) is false:
     `not_janson4912`.
   * No bound `exp(−C·(μ+Δ)) ≤ P_unif(Z=0)` depending only on bounded
     `(μ, Δslot, dens)` can hold for fixed-size subsets, for any constant
     `C`: `no_exp_lower_bound_of_mu_delta4912` (parity family, `kf = 3`).
4. **What is needed instead:** a pseudo-random hypothesis excluding parity
   type structure — e.g. the pool-expansion hypothesis of
   `Sub491Janson.PoolHyp491` (sufficiency proved there), which fails here
   at `S = {0,1}` (`not_poolHyp_parity4912`). Degree/density/`Δ` bounds
   alone do not imply it.

The mechanism: Suen/FKG is a product-measure statement. On the parity
family the Bernoulli probability is still positive
(`bernExp_parity_pos4912`: `E_p[Ψ] ≥ exp(−2Np²) > 0`, the mass coming from
`|U| ≤ 2`), while the fixed-size probability at `kf = 3` is `0`
(`ratioGood_parity_eq_zero4912`). The exact transfer inequality
`E_p[Ψ] ≤ lowerTail + a_kf` of `Sub491Suen` shows the missing hypothesis
is `lowerTail < E_p[Ψ]`; at density `≈ 1/2` that hypothesis is the whole
content and is false here.
-/

namespace Erdos787Analytic.Sub534Suen2

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## §1. Bernoulli expectation and FKG (trimmed from `Sub491Suen` §1) -/

/-- Bernoulli weight of `U ⊆ A`: `p^|U| (1-p)^(|A|-|U|)`. -/
def bernWeight4912 (p : ℝ) (A U : Finset α) : ℝ :=
  p ^ U.card * (1 - p) ^ (A.card - U.card)

/-- Bernoulli expectation over subsets of `A` (finite sum). -/
def bernExp4912 (p : ℝ) (A : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ U ∈ A.powerset, bernWeight4912 p A U * f U

theorem bernWeight_nonneg4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A U : Finset α) :
    0 ≤ bernWeight4912 p A U :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Splitting the Bernoulli expectation at one coordinate `a ∉ A`. -/
theorem bernExp_insert4912 {p : ℝ} {a : α} {A : Finset α} (ha : a ∉ A)
    (f : Finset α → ℝ) :
    bernExp4912 p (insert a A) f
      = (1 - p) * bernExp4912 p A f
        + p * bernExp4912 p A (fun S => f (insert a S)) := by
  unfold bernExp4912
  rw [Finset.sum_powerset_insert ha]
  have h1 : ∀ t ∈ A.powerset,
      bernWeight4912 p (insert a A) t * f t
        = (1 - p) * (bernWeight4912 p A t * f t) := by
    intro t ht
    have htA : t ⊆ A := Finset.mem_powerset.mp ht
    have htle : t.card ≤ A.card := Finset.card_le_card htA
    unfold bernWeight4912
    rw [Finset.card_insert_of_notMem ha]
    have he : A.card + 1 - t.card = (A.card - t.card) + 1 := by omega
    rw [he, pow_succ]
    ring
  have h2 : ∀ t ∈ A.powerset,
      bernWeight4912 p (insert a A) (insert a t) * f (insert a t)
        = p * (bernWeight4912 p A t * f (insert a t)) := by
    intro t ht
    have htA : t ⊆ A := Finset.mem_powerset.mp ht
    have hat : a ∉ t := fun h => ha (htA h)
    unfold bernWeight4912
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hat]
    have he : A.card + 1 - (t.card + 1) = A.card - t.card := by omega
    rw [he, pow_succ]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- Total Bernoulli weight is `1`. -/
theorem bernExp_const_one4912 (p : ℝ) (A : Finset α) :
    bernExp4912 p A (fun _ => 1) = 1 := by
  induction A using Finset.induction_on with
  | empty => simp [bernExp4912, bernWeight4912]
  | @insert a A ha ih =>
    rw [bernExp_insert4912 ha, ih]
    ring

theorem bernExp_mono4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α)
    {f g : Finset α → ℝ} (h : ∀ U, f U ≤ g U) :
    bernExp4912 p A f ≤ bernExp4912 p A g := by
  unfold bernExp4912
  exact Finset.sum_le_sum fun U _ =>
    mul_le_mul_of_nonneg_left (h U) (bernWeight_nonneg4912 hp0 hp1 A U)

theorem bernExp_nonneg4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α)
    {f : Finset α → ℝ} (h : ∀ U, 0 ≤ f U) :
    0 ≤ bernExp4912 p A f := by
  unfold bernExp4912
  exact Finset.sum_nonneg fun U _ =>
    mul_nonneg (bernWeight_nonneg4912 hp0 hp1 A U) (h U)

theorem bernExp_sub4912 (p : ℝ) (A : Finset α) (f g : Finset α → ℝ) :
    bernExp4912 p A (fun U => f U - g U)
      = bernExp4912 p A f - bernExp4912 p A g := by
  simp [bernExp4912, mul_sub, Finset.sum_sub_distrib]

theorem bernExp_neg4912 (p : ℝ) (A : Finset α) (f : Finset α → ℝ) :
    bernExp4912 p A (fun U => -f U) = -bernExp4912 p A f := by
  simp [bernExp4912, mul_neg, Finset.sum_neg_distrib]

/-- `E[1{a ∈ U}] = p`. -/
theorem bernExp_mem4912 {p : ℝ} {a : α} {A : Finset α} (ha : a ∈ A) :
    bernExp4912 p A (fun U => if a ∈ U then (1 : ℝ) else 0) = p := by
  have hAeq : insert a (A.erase a) = A := Finset.insert_erase ha
  rw [← hAeq, bernExp_insert4912 (Finset.notMem_erase a A)]
  have hz : bernExp4912 p (A.erase a) (fun U => if a ∈ U then (1 : ℝ) else 0) = 0 := by
    unfold bernExp4912
    apply Finset.sum_eq_zero
    intro U hU
    have hsub : U ⊆ A.erase a := Finset.mem_powerset.mp hU
    have haU : a ∉ U := fun h => (Finset.notMem_erase a A) (hsub h)
    simp [haU]
  have hfun : (fun S : Finset α => if a ∈ insert a S then (1 : ℝ) else 0)
      = fun _ => 1 := by
    funext S
    simp
  rw [hz, hfun, bernExp_const_one4912]
  ring

/-- `E[1{a,b ∈ U}] = p^2` for `a ≠ b`, `a,b ∈ A`. -/
theorem bernExp_both_mem4912 {p : ℝ} {a b : α} {A : Finset α}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    bernExp4912 p A (fun U => if a ∈ U ∧ b ∈ U then (1 : ℝ) else 0) = p ^ 2 := by
  have hAeq : insert a (A.erase a) = A := Finset.insert_erase ha
  rw [← hAeq, bernExp_insert4912 (Finset.notMem_erase a A)]
  have hz : bernExp4912 p (A.erase a)
      (fun U => if a ∈ U ∧ b ∈ U then (1 : ℝ) else 0) = 0 := by
    unfold bernExp4912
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
  rw [hz, hfun, bernExp_mem4912 hbmem]
  ring

/-- `E[1{a,b ∉ both}] = 1 - p^2`. -/
theorem bernExp_not_both_mem4912 {p : ℝ} {a b : α} {A : Finset α}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    bernExp4912 p A (fun U => if a ∈ U ∧ b ∈ U then (0 : ℝ) else 1) = 1 - p ^ 2 := by
  have hfun : (fun U : Finset α => if a ∈ U ∧ b ∈ U then (0 : ℝ) else 1)
      = fun U => 1 - (if a ∈ U ∧ b ∈ U then (1 : ℝ) else 0) := by
    funext U
    by_cases h : a ∈ U ∧ b ∈ U <;> simp [h]
  rw [hfun, bernExp_sub4912, bernExp_const_one4912, bernExp_both_mem4912 hab ha hb]

/-- **FKG inequality** for product Bernoulli measure on subsets of `A`:
increasing functions are positively correlated. Induction on coordinates. -/
theorem fkg4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) :
    ∀ f g : Finset α → ℝ,
      (∀ U V : Finset α, U ⊆ V → f U ≤ f V) →
      (∀ U V : Finset α, U ⊆ V → g U ≤ g V) →
      bernExp4912 p A f * bernExp4912 p A g
        ≤ bernExp4912 p A (fun U => f U * g U) := by
  induction A using Finset.induction_on with
  | empty =>
    intro f g _ _
    simp [bernExp4912, bernWeight4912]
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
    have hXle : bernExp4912 p A f
        ≤ bernExp4912 p A (fun U => f (insert a U)) :=
      bernExp_mono4912 hp0 hp1 A (fun U => hf U (insert a U) (by
        intro x hx
        exact Finset.mem_insert_of_mem hx))
    have hYle : bernExp4912 p A g
        ≤ bernExp4912 p A (fun U => g (insert a U)) :=
      bernExp_mono4912 hp0 hp1 A (fun U => hg U (insert a U) (by
        intro x hx
        exact Finset.mem_insert_of_mem hx))
    rw [bernExp_insert4912 ha f, bernExp_insert4912 ha g,
      bernExp_insert4912 ha (fun U => f U * g U)]
    set X0 := bernExp4912 p A f with hX0
    set X1 := bernExp4912 p A (fun U => f (insert a U)) with hX1
    set Y0 := bernExp4912 p A g with hY0
    set Y1 := bernExp4912 p A (fun U => g (insert a U)) with hY1
    set E0 := bernExp4912 p A (fun U => f U * g U) with hE0
    set E1 := bernExp4912 p A (fun U => f (insert a U) * g (insert a U)) with hE1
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
theorem fkg_anti4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α)
    {f g : Finset α → ℝ}
    (hf : ∀ U V : Finset α, U ⊆ V → f V ≤ f U)
    (hg : ∀ U V : Finset α, U ⊆ V → g V ≤ g U) :
    bernExp4912 p A f * bernExp4912 p A g
      ≤ bernExp4912 p A (fun U => f U * g U) := by
  have h := fkg4912 hp0 hp1 A (fun U => -f U) (fun U => -g U)
    (fun U V hUV => neg_le_neg (hf U V hUV))
    (fun U V hUV => neg_le_neg (hg U V hUV))
  simp only [bernExp_neg4912, neg_mul_neg] at h
  exact h

/-- **Iterated FKG:** the expectation of a product of nonnegative decreasing
indicators is at least the product of the expectations. -/
theorem bernExp_prod_ge4912 {ι : Type*} [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) (s : Finset ι)
    (φ : ι → Finset α → ℝ)
    (hanti : ∀ (i : ι) (U V : Finset α), U ⊆ V → φ i V ≤ φ i U)
    (hnonneg : ∀ i U, 0 ≤ φ i U) :
    (∏ i ∈ s, bernExp4912 p A (φ i))
      ≤ bernExp4912 p A (fun U => ∏ i ∈ s, φ i U) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [bernExp_const_one4912]
  | @insert a s ha ih =>
    have hΨanti : ∀ U V : Finset α, U ⊆ V →
        (∏ i ∈ s, φ i V) ≤ ∏ i ∈ s, φ i U := by
      intro U V hUV
      exact Finset.prod_le_prod₀ (fun i _ => hnonneg i V)
        (fun i _ => hanti i U V hUV)
    have hfkg := fkg_anti4912 hp0 hp1 A (hanti a) hΨanti
    have hfun : (fun U => φ a U * ∏ i ∈ s, φ i U)
        = (fun U => ∏ i ∈ insert a s, φ i U) := by
      funext U
      rw [Finset.prod_insert ha]
    rw [Finset.prod_insert ha]
    calc bernExp4912 p A (φ a) * ∏ i ∈ s, bernExp4912 p A (φ i)
        ≤ bernExp4912 p A (φ a) * bernExp4912 p A (fun U => ∏ i ∈ s, φ i U) :=
          mul_le_mul_of_nonneg_left ih
            (bernExp_nonneg4912 hp0 hp1 A (hnonneg a))
      _ ≤ bernExp4912 p A (fun U => ∏ i ∈ insert a s, φ i U) := by
          rw [← hfun]
          exact hfkg

/-! ## §2. Bernoulli lower bound (product form; the correct Suen lower bound) -/

/-- `exp(-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub4912 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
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
def Indep4912 (E : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ E a b

instance decidablePredIndep4912 (E : α → α → Prop) [DecidableRel E] :
    DecidablePred (Indep4912 E) := by
  intro S
  unfold Indep4912
  infer_instance

/-- Independent `i`-subsets of `A`. -/
def Good4912 (E : α → α → Prop) [DecidableRel E] (A : Finset α) (i : ℕ) :
    Finset (Finset α) :=
  (A.powersetCard i).filter (Indep4912 E)

theorem mem_good4912 {A : Finset α} {i : ℕ} {S : Finset α} :
    S ∈ Good4912 E A i ↔ S ⊆ A ∧ S.card = i ∧ Indep4912 E S := by
  simp [Good4912, Finset.mem_powersetCard, and_assoc]

/-- Ordered edges inside `A`. -/
def edgeOrd4912 (E : α → α → Prop) [DecidableRel E] (A : Finset α) :
    Finset (α × α) :=
  (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ E e.1 e.2)

/-- Indicator (as a product over ordered edges) that `U` contains no edge. -/
def noEdgeInd4912 (E : α → α → Prop) [DecidableRel E] (A U : Finset α) : ℝ :=
  ∏ e ∈ edgeOrd4912 E A, (if e.1 ∈ U ∧ e.2 ∈ U then (0 : ℝ) else 1)

theorem noEdgeInd_eq_indep4912 {A U : Finset α} (hU : U ⊆ A) :
    noEdgeInd4912 E A U = if Indep4912 E U then (1 : ℝ) else 0 := by
  unfold noEdgeInd4912
  by_cases hInd : Indep4912 E U
  · rw [if_pos hInd]
    apply Finset.prod_eq_one
    intro e he
    obtain ⟨hmem, hne, hE⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp hmem
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hInd e.1 h1 e.2 h2 hne hE
  · rw [if_neg hInd]
    unfold Indep4912 at hInd
    push_neg at hInd
    obtain ⟨a, haU, b, hbU, hab, hE⟩ := hInd
    apply Finset.prod_eq_zero (s := edgeOrd4912 E A) (i := (a, b))
    · unfold edgeOrd4912
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU haU, hU hbU⟩, hab, hE⟩
    · simp [haU, hbU]

/-- **Bernoulli lower bound (product form):**
`(1-p^2)^N ≤ E_p[1{no edge}]`, `N = #ordered edges`. FKG iteration;
no dependency/`Δ` hypothesis is used (any `exp(-μ_B - Δ_B/2)` weakening
with `Δ_B ≥ 0` follows). -/
theorem bernExp_noEdge_ge4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) :
    (1 - p ^ 2) ^ (edgeOrd4912 E A).card
      ≤ bernExp4912 p A (noEdgeInd4912 E A) := by
  set s := edgeOrd4912 E A with hs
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
  have hprod := bernExp_prod_ge4912 hp0 hp1 A s φ hanti hnonneg
  have hconst : (∏ e ∈ s, bernExp4912 p A (φ e)) = (1 - p ^ 2) ^ s.card := by
    rw [← Finset.prod_const (1 - p ^ 2)]
    apply Finset.prod_congr rfl
    intro e he
    obtain ⟨hmem, hne, -⟩ := Finset.mem_filter.mp he
    obtain ⟨he1, he2⟩ := Finset.mem_product.mp hmem
    exact bernExp_not_both_mem4912 hne he1 he2
  rw [hconst] at hprod
  exact hprod

/-- **Bernoulli lower bound (exponential form):**
`exp(-2·N·p^2) ≤ E_p[1{no edge}]` when `p^2 ≤ 1/2`. -/
theorem bernExp_noEdge_ge_exp4912 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp2 : p ^ 2 ≤ 1 / 2) (A : Finset α) :
    Real.exp (-2 * ((edgeOrd4912 E A).card : ℝ) * p ^ 2)
      ≤ bernExp4912 p A (noEdgeInd4912 E A) := by
  have h1 : (Real.exp (-2 * p ^ 2)) ^ (edgeOrd4912 E A).card
      ≤ (1 - p ^ 2) ^ (edgeOrd4912 E A).card :=
    pow_le_pow_left₀ (Real.exp_nonneg _)
      (exp_neg_two_mul_le_one_sub4912 (by positivity) hp2) _
  have h2 : (Real.exp (-2 * p ^ 2)) ^ (edgeOrd4912 E A).card
      = Real.exp (-2 * ((edgeOrd4912 E A).card : ℝ) * p ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact le_trans h1 (bernExp_noEdge_ge4912 hp0 hp1 A)

/-! ## §3. ℤ sum graph; parity and complete counterexamples -/

/-- Sum-graph edge relation: `a ≠ b` and `a + b ∈ Y`. -/
def edgeZ4912 (Y : Finset ℤ) (a b : ℤ) : Prop := a ≠ b ∧ a + b ∈ Y

instance (Y : Finset ℤ) : DecidableRel (edgeZ4912 Y) :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a + b ∈ Y))

theorem indep_edgeZ4912_iff (Y : Finset ℤ) (S : Finset ℤ) :
    Indep4912 (edgeZ4912 Y) S
      ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Y := by
  constructor
  · intro h a ha b hb hab hsum
    exact h a ha b hb hab ⟨hab, hsum⟩
  · intro h a ha b hb hab hedge
    exact h a ha b hb hab hedge.2

/-- Parity host `Ã = {0, …, 2m−1} ⊆ ℤ`. -/
def parityA4912 (m : ℕ) : Finset ℤ :=
  (Finset.range (2 * m)).image (fun i : ℕ => (i : ℤ))

/-- Parity `Y`: evens `{0, 2, …, 4m−2}` (all sums of two elements of
`parityA4912 m` of the same parity, and no odd number). -/
def parityY4912 (m : ℕ) : Finset ℤ :=
  (Finset.range (2 * m)).image (fun i : ℕ => 2 * (i : ℤ))

/-- Complete `Y`: every sum of two elements of `parityA4912 m` lies in it. -/
def completeY4912 (m : ℕ) : Finset ℤ :=
  (Finset.range (4 * m)).image (fun i : ℕ => (i : ℤ))

theorem mem_parityA4912 {m : ℕ} {a : ℤ} :
    a ∈ parityA4912 m ↔ ∃ i : ℕ, i < 2 * m ∧ a = (i : ℤ) := by
  unfold parityA4912
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

theorem card_parityA4912 (m : ℕ) : (parityA4912 m).card = 2 * m := by
  have hinj : Function.Injective (fun i : ℕ => (i : ℤ)) := by
    intro a b h
    simpa using h
  unfold parityA4912
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- **Parity independence bound (ℤ):** with `Y` = evens on
`Ã = {0,…,2m−1}`, every pair-free set has size `≤ 2`, for every `m`.
(Same-parity elements sum to an even number in `Y`.) -/
theorem indep_parityZ_card_le_two4912 {m : ℕ} {U : Finset ℤ}
    (hU : U ⊆ parityA4912 m)
    (hI : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ parityY4912 m) :
    U.card ≤ 2 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, ha, b, hb, hab, hpar⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := U) (t := Finset.range 2)
      (f := fun a : ℤ => a.natAbs % 2)
      (by rw [Finset.card_range]; omega)
      (by
        intro x _
        exact Finset.mem_coe.mpr
          (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))))
  obtain ⟨x, hxlt, rfl⟩ := mem_parityA4912.mp (hU ha)
  obtain ⟨y, hylt, rfl⟩ := mem_parityA4912.mp (hU hb)
  have hpar' : x % 2 = y % 2 := by
    simpa using hpar
  have hsum : ((x : ℤ) + (y : ℤ)) ∈ parityY4912 m := by
    unfold parityY4912
    refine Finset.mem_image.mpr ⟨(x + y) / 2, Finset.mem_range.mpr (by omega), ?_⟩
    have hnat : 2 * ((x + y) / 2) = x + y := by omega
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hnat
    push_cast at hcast
    exact hcast
  exact hI (x : ℤ) ha (y : ℤ) hb hab hsum

/-- **Parity: no good `k`-set for any `k ≥ 3`, any `m`.** -/
theorem no_good_parityZ4912 {m k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ U ⊆ parityA4912 m, U.card = k ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ parityY4912 m := by
  rintro ⟨U, hU, hcard, hI⟩
  have hle := indep_parityZ_card_le_two4912 hU hI
  omega

/-- **Complete graph: no good `k`-set for any `k ≥ 2`, any `m`.** -/
theorem no_good_completeZ4912 {m k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ U ⊆ parityA4912 m, U.card = k ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ completeY4912 m := by
  rintro ⟨U, hU, hcard, hI⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  obtain ⟨x, hxlt, rfl⟩ := mem_parityA4912.mp (hU ha)
  obtain ⟨y, hylt, rfl⟩ := mem_parityA4912.mp (hU hb)
  have hsum : ((x : ℤ) + (y : ℤ)) ∈ completeY4912 m := by
    unfold completeY4912
    refine Finset.mem_image.mpr ⟨x + y, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast
    ring
  exact hI (x : ℤ) ha (y : ℤ) hb hab hsum

/-- Large scale: `log |parityA m| > 1089 = 363·3` once `m > exp(1089)`. -/
theorem log_parityA_large4912 {m : ℕ} (hm : Real.exp 1089 < (m : ℝ)) :
    1089 < Real.log ((parityA4912 m).card : ℝ) := by
  rw [card_parityA4912]
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hm.le
  have hlt : Real.exp 1089 < ((2 * m : ℕ) : ℝ) := by
    push_cast
    linarith [hm]
  have h := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at h

/-- Large scale, divided form: `3·log(|parityA m|/3) > 100`
(in fact `> 3·1088`) once `m > exp(1089)`. -/
theorem three_mul_log_div_large4912 {m : ℕ} (hm : Real.exp 1089 < (m : ℝ)) :
    100 < 3 * Real.log (((parityA4912 m).card : ℝ) / 3) := by
  have hstep : Real.exp 1088 < Real.exp 1089 * (2 / 3 : ℝ) := by
    have heq : Real.exp (1089 : ℝ) = Real.exp 1088 * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    rw [heq]
    have h1 : (1 : ℝ) < Real.exp 1 * (2 / 3) := by
      have h := Real.exp_one_gt_two
      linarith
    calc Real.exp 1088 = Real.exp 1088 * 1 := by ring
      _ < Real.exp 1088 * (Real.exp 1 * (2 / 3)) :=
          mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = (Real.exp 1088 * Real.exp 1) * (2 / 3) := by ring
  have hlt : Real.exp 1088 < ((parityA4912 m).card : ℝ) / 3 := by
    rw [card_parityA4912]
    push_cast
    have h2 : Real.exp 1089 * (2 / 3 : ℝ) < (m : ℝ) * (2 / 3) :=
      mul_lt_mul_of_pos_right hm (by norm_num)
    linarith [hstep, h2]
  have hlog : (1088 : ℝ) < Real.log (((parityA4912 m).card : ℝ) / 3) := by
    have h := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at h
  linarith

/-- **`(T)` is false:** there is no theorem of the form
"`kf·log(|Ã|/kf) ≥ kf²/2 + kf³ ⇒ ∃` good `kf`-set" for arbitrary
`(Ã, Y, kf)` — the parity family at `kf = 3` satisfies the hypothesis
with enormous room and has no good `3`-set. -/
theorem not_forall_T4912 :
    ¬ ∀ (Ã Y : Finset ℤ) (kf : ℕ), 2 ≤ kf → kf ≤ Ã.card →
      (kf : ℝ) ^ 2 / 2 + (kf : ℝ) ^ 3
        ≤ (kf : ℝ) * Real.log ((Ã.card : ℝ) / (kf : ℝ)) →
      ∃ U ⊆ Ã, U.card = kf ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y := by
  intro h
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp 1089)
  have hm2 : 2 < m := by
    have h2 : (2 : ℝ) < (m : ℝ) := by
      calc (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
        _ < Real.exp 1089 := Real.exp_lt_exp.mpr (by norm_num)
        _ < (m : ℝ) := hm
    exact_mod_cast h2
  have hkfcard : 3 ≤ (parityA4912 m).card := by
    rw [card_parityA4912]; omega
  have hcond : (3 : ℝ) ^ 2 / 2 + (3 : ℝ) ^ 3
      ≤ (3 : ℝ) * Real.log (((parityA4912 m).card : ℝ) / 3) := by
    have hbig := three_mul_log_div_large4912 hm
    norm_num at hbig ⊢
    linarith
  obtain ⟨U, hU, hcard, hI⟩ :=
    h (parityA4912 m) (parityY4912 m) 3 (by norm_num) hkfcard hcond
  exact no_good_parityZ4912 (by norm_num) ⟨U, hU, hcard, hI⟩

/-- **Log-threshold form is false:** "`log|Ã| ≥ 363·kf ⇒ ∃` good set"
fails for arbitrary `(Ã, Y)` at `kf = 3`, however large `|Ã|`. -/
theorem not_forall_log363_4912 :
    ¬ ∀ (Ã Y : Finset ℤ) (kf : ℕ), 2 ≤ kf →
      363 * (kf : ℝ) ≤ Real.log ((Ã.card : ℝ)) →
      ∃ U ⊆ Ã, U.card = kf ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y := by
  intro h
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp 1089)
  have hlog := log_parityA_large4912 hm
  obtain ⟨U, hU, hcard, hI⟩ :=
    h (parityA4912 m) (parityY4912 m) 3 (by norm_num) (by
      have hcast : (363 : ℝ) * ((3 : ℕ) : ℝ) = 1089 := by norm_num
      rw [hcast]
      exact hlog.le)
  exact no_good_parityZ4912 (by norm_num) ⟨U, hU, hcard, hI⟩

/-- Bernoulli positivity on the parity family (contrast with §4):
`E_p[Ψ] ≥ exp(−2Np²) > 0` by §2, although the fixed-size probability
at `kf = 3` is `0`. -/
theorem bernExp_parity_pos4912 {m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp2 : p ^ 2 ≤ 1 / 2) :
    0 < bernExp4912 p (parityA4912 m)
      (noEdgeInd4912 (edgeZ4912 (parityY4912 m)) (parityA4912 m)) :=
  lt_of_lt_of_le (Real.exp_pos _)
    (bernExp_noEdge_ge_exp4912 (E := edgeZ4912 (parityY4912 m)) hp0 hp1 hp2 _)

/-! ## §4. `μ`, `Δslot`, density; `Janson491` is false; no exp bound -/

/-- Unordered distinct `Y`-edges of `Ã` (same as `Sub491Equid.yEdge491`). -/
def yEdge4912 (Ã Y : Finset ℤ) : Finset (ℤ × ℤ) :=
  (Ã ×ˢ Ã).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 ∈ Y)

/-- `yPair` (real cast). -/
noncomputable def yPair4912 (Ã Y : Finset ℤ) : ℝ :=
  ((yEdge4912 Ã Y).card : ℝ)

/-- `μ = C(k,2)·yPair/C(|Ã|,2)` (expected #`Y`-pairs in a uniform
`k`-subset; cf. `Sub491Janson.expected_z491`). -/
noncomputable def mu4912 (Ã Y : Finset ℤ) (k : ℕ) : ℝ :=
  ((k.choose 2 : ℕ) : ℝ) * yPair4912 Ã Y / ((Ã.card.choose 2 : ℕ) : ℝ)

/-- The `Δ` slot of the `Sub491Equid.Janson491` interface: `k⁴/|Ã|`. -/
noncomputable def deltaSlot4912 (Ã : Finset ℤ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 4 / (Ã.card : ℝ)

/-- Pair density `yPair/C(|Ã|,2)`. -/
noncomputable def dens4912 (Ã Y : Finset ℤ) : ℝ :=
  yPair4912 Ã Y / ((Ã.card.choose 2 : ℕ) : ℝ)

/-- **`Janson491` verbatim in shape** (`Sub491Equid`, §2 there):
`μ + Δ/2 + 1 ≤ k·log(|Ã|/k) ⇒ ∃` good `k`-set. -/
def Janson4912 : Prop :=
  ∀ (Ã Y : Finset ℤ) (k : ℕ), 2 ≤ k → k ≤ Ã.card →
    mu4912 Ã Y k + deltaSlot4912 Ã k / 2 + 1
      ≤ (k : ℝ) * Real.log ((Ã.card : ℝ) / (k : ℝ)) →
    ∃ U ⊆ Ã, U.card = k ∧ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a + b ∉ Y

/-- Fixed-size good ratio for the `Y`-sum graph. -/
noncomputable def ratioGoodZ4912 (Ã Y : Finset ℤ) (k : ℕ) : ℝ :=
  ((Good4912 (edgeZ4912 Y) Ã k).card : ℝ) / ((Ã.card.choose k : ℕ) : ℝ)

/-- `|yEdge| ≤ C(|Ã|,2)`: inject `(a,b) ↦ {a,b}` into `Ã.powersetCard 2`. -/
theorem yEdge_card_le4912 (Ã Y : Finset ℤ) :
    (yEdge4912 Ã Y).card ≤ Ã.card.choose 2 := by
  classical
  have hle : (yEdge4912 Ã Y).card ≤ (Ã.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (f := fun p : ℤ × ℤ => ({p.1, p.2} : Finset ℤ))
    · intro p hp
      rw [Finset.mem_coe, yEdge4912, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hlt, _hsum⟩ := hp
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp1
      · exact hp2
    · intro p hp q hq hpq
      rw [Finset.mem_coe, yEdge4912, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨_hp1, _hp2⟩, hplt, _⟩ := hp
      obtain ⟨⟨_hq1, _hq2⟩, hqlt, _⟩ := hq
      have hpq' : ({p.1, p.2} : Finset ℤ) = ({q.1, q.2} : Finset ℤ) := hpq
      have hmem1 : p.1 ∈ ({q.1, q.2} : Finset ℤ) := by
        rw [← hpq']
        simp
      have hmem2 : p.2 ∈ ({q.1, q.2} : Finset ℤ) := by
        rw [← hpq']
        simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exfalso; omega
      · exact Prod.ext h1 h2
      · exfalso; omega
      · exfalso; omega
  rwa [Finset.card_powersetCard] at hle

/-- `μ ≤ k²` (trivial `yPair ≤ C(|Ã|,2)`; at `k = 3`: `μ ≤ 9`, in
particular `μ = O(kf)` with `kf = 3` fixed). -/
theorem mu_le_sq4912 {Ã Y : Finset ℤ} {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Ã.card) :
    mu4912 Ã Y k ≤ (k : ℝ) ^ 2 := by
  have hCnpos : (0 : ℝ) < ((Ã.card.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hk2 hkn)
  have hy : yPair4912 Ã Y ≤ ((Ã.card.choose 2 : ℕ) : ℝ) := by
    unfold yPair4912
    exact_mod_cast yEdge_card_le4912 Ã Y
  have hCk : ((k.choose 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := Nat.choose_le_pow_div (α := ℝ) 2 k
    norm_num at h ⊢
    linarith
  have hstep : ((k.choose 2 : ℕ) : ℝ) * yPair4912 Ã Y
      ≤ ((k.choose 2 : ℕ) : ℝ) * ((Ã.card.choose 2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  unfold mu4912
  rw [div_le_iff₀ hCnpos]
  calc ((k.choose 2 : ℕ) : ℝ) * yPair4912 Ã Y
      ≤ ((k.choose 2 : ℕ) : ℝ) * ((Ã.card.choose 2 : ℕ) : ℝ) := hstep
    _ ≤ (k : ℝ) ^ 2 * ((Ã.card.choose 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hCk (Nat.cast_nonneg _)

/-- Density `≤ 1` (trivial bound, valid for every `(Ã, Y)`). -/
theorem dens_le_one4912 {Ã Y : Finset ℤ} (hcard : 2 ≤ Ã.card) :
    dens4912 Ã Y ≤ 1 := by
  have hCnpos : (0 : ℝ) < ((Ã.card.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hcard
  unfold dens4912
  rw [div_le_one hCnpos]
  unfold yPair4912
  exact_mod_cast yEdge_card_le4912 Ã Y

/-- `Δslot = 3⁴/|parityA m| ≤ 1` once `41 ≤ m`. -/
theorem deltaSlot_parity_le_one4912 {m : ℕ} (hm : 41 ≤ m) :
    deltaSlot4912 (parityA4912 m) 3 ≤ 1 := by
  have hpos : (0 : ℝ) < ((parityA4912 m).card : ℝ) := by
    rw [card_parityA4912]
    exact_mod_cast (by omega : 0 < 2 * m)
  unfold deltaSlot4912
  rw [div_le_one hpos, card_parityA4912]
  have hR : (41 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  norm_num
  linarith

/-- Fixed-size good ratio on the parity family at `k = 3` is `0`. -/
theorem ratioGood_parity_eq_zero4912 (m : ℕ) :
    ratioGoodZ4912 (parityA4912 m) (parityY4912 m) 3 = 0 := by
  have hGood : Good4912 (edgeZ4912 (parityY4912 m)) (parityA4912 m) 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro U hU
    obtain ⟨hUsub, hUcard, hUindep⟩ := mem_good4912.mp hU
    have hI := (indep_edgeZ4912_iff _ _).mp hUindep
    have hle := indep_parityZ_card_le_two4912 hUsub hI
    omega
  unfold ratioGoodZ4912
  rw [hGood]
  simp

/-- **`Janson491` is false** (the interface as stated in
`sub491_equid.lean` §2): the parity family at `k = 3` has
`μ ≤ 9`, `Δslot ≤ 1`, and `3·log(|Ã|/3) > 100 ≥ μ + Δ/2 + 1`, but no
good `3`-set. -/
theorem not_janson4912 : ¬ Janson4912 := by
  intro hJ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (Real.exp 1089) 41)
  have hmexp : Real.exp 1089 < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hm
  have hm41R : (41 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm41 : 41 ≤ m := by exact_mod_cast hm41R.le
  have hm2 : 2 < m := by omega
  have hkcard : 3 ≤ (parityA4912 m).card := by
    rw [card_parityA4912]; omega
  have hmu : mu4912 (parityA4912 m) (parityY4912 m) 3 ≤ 9 := by
    have h := mu_le_sq4912 (Ã := parityA4912 m) (Y := parityY4912 m)
      (k := 3) (by norm_num) hkcard
    norm_num at h ⊢
    exact h
  have hdelta := deltaSlot_parity_le_one4912 hm41
  have hbig := three_mul_log_div_large4912 hmexp
  have hcond : mu4912 (parityA4912 m) (parityY4912 m) 3
      + deltaSlot4912 (parityA4912 m) 3 / 2 + 1
      ≤ (3 : ℝ) * Real.log (((parityA4912 m).card : ℝ) / 3) := by
    push_cast at hbig ⊢
    linarith
  obtain ⟨U, hU, hcard, hI⟩ :=
    hJ (parityA4912 m) (parityY4912 m) 3 (by norm_num) hkcard hcond
  exact no_good_parityZ4912 (by norm_num) ⟨U, hU, hcard, hI⟩

/-- **No Janson-type exponential bound from `(μ, Δ, dens)` alone:**
for every constant `C`, the statement
"`μ ≤ 9`, `Δslot ≤ 1`, `dens ≤ 1` (at `k = 3`) ⇒
`exp(−C(μ+Δslot)) ≤ P_unif(no Y-pair)`" is false — refuted by the
parity family, where the left side is positive and the right side is
`0`. (Informally the parity parameters are even better:
`μ = 3(m−1)/(2m−1) ≤ 3/2`, `dens = (m−1)/(2m−1) < 1/2`,
`Δslot = 81/(2m) → 0`, max degree `m−1`; the formal bounds above are
what is needed.) -/
theorem no_exp_lower_bound_of_mu_delta4912 (C : ℝ) :
    ¬ ∀ (Ã Y : Finset ℤ),
      mu4912 Ã Y 3 ≤ 9 → deltaSlot4912 Ã 3 ≤ 1 → dens4912 Ã Y ≤ 1 →
      Real.exp (-C * (mu4912 Ã Y 3 + deltaSlot4912 Ã 3))
        ≤ ratioGoodZ4912 Ã Y 3 := by
  intro h
  obtain ⟨m, hm⟩ := exists_nat_gt (max (Real.exp 1089) 41)
  have hm41R : (41 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm41 : 41 ≤ m := by exact_mod_cast hm41R.le
  have hkcard : 3 ≤ (parityA4912 m).card := by
    rw [card_parityA4912]; omega
  have hmu : mu4912 (parityA4912 m) (parityY4912 m) 3 ≤ 9 := by
    have h := mu_le_sq4912 (Ã := parityA4912 m) (Y := parityY4912 m)
      (k := 3) (by norm_num) hkcard
    norm_num at h ⊢
    exact h
  have hdelta := deltaSlot_parity_le_one4912 hm41
  have hdens := dens_le_one4912 (Ã := parityA4912 m) (Y := parityY4912 m) (by
    rw [card_parityA4912]; omega)
  have hle := h (parityA4912 m) (parityY4912 m) hmu hdelta hdens
  rw [ratioGood_parity_eq_zero4912] at hle
  exact absurd hle (not_le.mpr (Real.exp_pos _))

/-! ## §5. Pool hypothesis: restated, and fails for parity at `S = {0,1}` -/

/-- The pool of common non-neighbours of `S` in `A` (outside `S`);
restated from `Sub491Janson.Pool491`. -/
def Pool4912 (E : α → α → Prop) [DecidableRel E] (A S : Finset α) : Finset α :=
  A.filter (fun b => b ∉ S ∧ ∀ a ∈ S, ¬ E a b)

theorem mem_pool4912 {A S : Finset α} {b : α} :
    b ∈ Pool4912 E A S ↔ b ∈ A ∧ b ∉ S ∧ ∀ a ∈ S, ¬ E a b := by
  simp [Pool4912]

/-- **Pool hypothesis** (restated from `Sub491Janson.PoolHyp491`):
every independent `i`-set (`i < k`) has pool size at least
`n·α^i − i`. Sufficiency (`pool + 2k ≤ n·α^k ⇒ ∃` good `k`-set) is
`Sub491Janson.exists_noPair_subset491`; it is the pseudo-random input
that excludes parity/complete graphs. -/
def PoolHyp4912 (E : α → α → Prop) [DecidableRel E] (A : Finset α) (α₀ : ℝ)
    (k : ℕ) : Prop :=
  ∀ i, i < k → ∀ S ∈ Good4912 E A i,
    (A.card : ℝ) * α₀ ^ i ≤ (Pool4912 E A S).card + (i : ℝ)

theorem one_notMem_parityY4912 {m : ℕ} : (1 : ℤ) ∉ parityY4912 m := by
  unfold parityY4912
  rw [Finset.mem_image]
  rintro ⟨i, -, hi⟩
  omega

/-- The pool of the independent pair `{0,1}` in the parity family is
empty: every other `b ∈ Ã` shares parity with `0` or with `1`, hence
forms a `Y`-edge with it. -/
theorem pool_parity_pair01_empty4912 {m : ℕ} :
    Pool4912 (edgeZ4912 (parityY4912 m)) (parityA4912 m) {0, 1} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  obtain ⟨hbA, hbnot, hbnon⟩ := mem_pool4912.mp hb
  obtain ⟨i, hilt, rfl⟩ := mem_parityA4912.mp hbA
  rcases Nat.even_or_odd i with hpar | hpar
  · -- `i` even: edge from `0` (unless `b = 0 ∈ S`, excluded).
    obtain ⟨j, hj⟩ := hpar
    have hb0 : (0 : ℤ) ≠ (i : ℤ) := by
      intro h0
      apply hbnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      rw [← h0]
    have hsum : (0 : ℤ) + (i : ℤ) ∈ parityY4912 m := by
      unfold parityY4912
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      have hnat : 2 * j = i := by omega
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hnat
      push_cast at hcast
      simpa using hcast
    exact hbnon 0 (by simp) ⟨hb0, hsum⟩
  · -- `i` odd: edge from `1` (unless `b = 1 ∈ S`, excluded).
    obtain ⟨j, hj⟩ := hpar
    have hb1 : (1 : ℤ) ≠ (i : ℤ) := by
      intro h1
      apply hbnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right
      rw [← h1]
    have hsum : (1 : ℤ) + (i : ℤ) ∈ parityY4912 m := by
      unfold parityY4912
      refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hnat : 2 * (j + 1) = 1 + i := by omega
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hnat
      push_cast at hcast
      exact hcast
    exact hbnon 1 (by simp) ⟨hb1, hsum⟩

/-- **Pool hypothesis fails for parity** (at `α = 1/2`, `k = 3`, already
at the independent pair `{0,1}` with empty pool). Hence no discharge of
`PoolHyp4912` from size/density/`Δ` data alone is possible; the
hypothesis genuinely excludes this family, as it must. -/
theorem not_poolHyp_parity4912 {m : ℕ} (hm : 5 ≤ m) :
    ¬ PoolHyp4912 (edgeZ4912 (parityY4912 m)) (parityA4912 m) (1 / 2) 3 := by
  intro hpool
  have hSsub : ({0, 1} : Finset ℤ) ⊆ parityA4912 m := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_parityA4912.mpr ⟨0, by omega, by simp⟩
    · exact mem_parityA4912.mpr ⟨1, by omega, by simp⟩
  have hSindep : Indep4912 (edgeZ4912 (parityY4912 m)) {0, 1} := by
    rw [indep_edgeZ4912_iff]
    intro a ha b hb hab hsum
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact one_notMem_parityY4912 (m := m) hsum
    · refine one_notMem_parityY4912 (m := m) ?_
      rwa [add_comm] at hsum
    · exact hab rfl
  have hGood : ({0, 1} : Finset ℤ)
      ∈ Good4912 (edgeZ4912 (parityY4912 m)) (parityA4912 m) 2 :=
    mem_good4912.mpr ⟨hSsub, Finset.card_pair (by norm_num), hSindep⟩
  have h := hpool 2 (by norm_num) _ hGood
  rw [pool_parity_pair01_empty4912, card_parityA4912] at h
  simp only [Finset.card_empty, Nat.cast_zero, zero_add] at h
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast at h
  norm_num at h
  linarith

#print axioms fkg4912
#print axioms bernExp_noEdge_ge4912
#print axioms bernExp_noEdge_ge_exp4912
#print axioms bernExp_parity_pos4912
#print axioms indep_parityZ_card_le_two4912
#print axioms no_good_parityZ4912
#print axioms no_good_completeZ4912
#print axioms not_forall_T4912
#print axioms not_forall_log363_4912
#print axioms not_janson4912
#print axioms no_exp_lower_bound_of_mu_delta4912
#print axioms not_poolHyp_parity4912

end Erdos787Analytic.Sub534Suen2
