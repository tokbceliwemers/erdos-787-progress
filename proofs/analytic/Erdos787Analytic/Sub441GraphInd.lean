import Erdos787Analytic.Sub435Gram435
import Erdos787Analytic.Sub436Prefix435
import Erdos787Analytic.ConditionedGraphPair

/-!
Sub438: graph induction modulo Sub435Gram435.weighted_pivot.

Scratch formalisation.  The transport of expectations over the full
dependent product `∀ i, X i` to expectations over a pivot coordinate,
a full "others" copy and a sink coordinate is proved here directly
(`uniformExpect_update_eq`, `uniformExpect_update_update_eq`), using
`Equiv.piSplitAt`.  The pivot index type used with `weighted_pivot` is
the full copy `fun t : Fin k => X t` (so `m = k`); coordinates that the
integrand ignores are integrated out by the update lemmas.
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub441GraphInd

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## Generic uniform-expectation transport -/

theorem uniformExpect_congr {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a = g a) :
    weightedExpect uniformWeight f = weightedExpect uniformWeight g := by
  congr 1
  funext a
  exact h a

theorem uniformExpect_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Φ : β → ℝ) :
    weightedExpect uniformWeight (fun a => Φ (e a)) =
      weightedExpect uniformWeight Φ := by
  have hcard : (Fintype.card α : ℝ) = (Fintype.card β : ℝ) := by
    exact_mod_cast Fintype.card_congr e
  unfold weightedExpect uniformWeight
  rw [← Equiv.sum_comp e (fun b => (1 / (Fintype.card β : ℝ)) * Φ b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [hcard]

theorem uniformExpect_prod_fwd {α β : Type*} [Fintype α] [Fintype β]
    (Φ : α → β → ℝ) :
    weightedExpect uniformWeight (fun ab : α × β => Φ ab.1 ab.2) =
      weightedExpect uniformWeight
        (fun a => weightedExpect uniformWeight (fun b => Φ a b)) := by
  unfold weightedExpect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [uniformWeight_prod_eq_hetero]
  ring

theorem weightedExpect_sum438 {α ι : Type*} [Fintype α] (μ : α → ℝ)
    (s : Finset ι) (f : ι → α → ℝ) :
    weightedExpect μ (fun a => ∑ i ∈ s, f i a) =
      ∑ i ∈ s, weightedExpect μ (f i) := by
  unfold weightedExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Splitting a dependent product at one coordinate, via `piSplitAt`. -/
theorem uniformExpect_split {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (l : Fin k) (Φ : (∀ i, X i) → ℝ) :
    weightedExpect uniformWeight Φ =
      weightedExpect uniformWeight
        (fun rest : ∀ j : { j // j ≠ l }, X j =>
          weightedExpect uniformWeight
            (fun x : X l => Φ ((Equiv.piSplitAt l X).symm (x, rest)))) := by
  have h := uniformExpect_comp_equiv (Equiv.piSplitAt l X).symm Φ
  refine h.symm.trans ?_
  refine (uniformExpect_prod_fwd
    (fun x rest => Φ ((Equiv.piSplitAt l X).symm (x, rest)))).trans ?_
  exact weightedExpect_swap uniformWeight uniformWeight _

/-- Expectation over a full assignment equals expectation over the same
    assignment with coordinate `l` resampled independently. -/
theorem uniformExpect_update_eq {k : ℕ} {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (l : Fin k)
    (Φ : (∀ i, X i) → ℝ) :
    weightedExpect uniformWeight Φ =
      weightedExpect uniformWeight (fun z =>
        weightedExpect uniformWeight (fun x : X l => Φ (Function.update z l x))) := by
  have hmerge_self : ∀ (x : X l) (rest : ∀ j : { j // j ≠ l }, X j),
      (Equiv.piSplitAt l X).symm (x, rest) l = x := by
    intro x rest
    rw [Equiv.piSplitAt_symm_apply]
    simp
  have hmerge_ne : ∀ {j : Fin k} (hj : j ≠ l) (x : X l)
      (rest : ∀ j : { j // j ≠ l }, X j),
      (Equiv.piSplitAt l X).symm (x, rest) j = rest ⟨j, hj⟩ := by
    intro j hj x rest
    rw [Equiv.piSplitAt_symm_apply]
    simp [hj]
  have hmerge_update : ∀ (x0 x : X l) (rest : ∀ j : { j // j ≠ l }, X j),
      Function.update ((Equiv.piSplitAt l X).symm (x0, rest)) l x =
        (Equiv.piSplitAt l X).symm (x, rest) := by
    intro x0 x rest
    funext i
    by_cases hi : i = l
    · subst hi
      rw [Function.update_self, hmerge_self]
    · rw [Function.update_of_ne hi, hmerge_ne hi, hmerge_ne hi]
  calc
    weightedExpect uniformWeight Φ =
        weightedExpect uniformWeight (fun rest : ∀ j : { j // j ≠ l }, X j =>
          weightedExpect uniformWeight
            (fun x : X l => Φ ((Equiv.piSplitAt l X).symm (x, rest)))) :=
      uniformExpect_split l Φ
    _ = weightedExpect uniformWeight (fun z =>
          weightedExpect uniformWeight
            (fun x : X l => Φ (Function.update z l x))) := by
      rw [uniformExpect_split l
        (fun z => weightedExpect uniformWeight
          (fun x : X l => Φ (Function.update z l x)))]
      apply uniformExpect_congr
      intro rest
      rw [← weightedExpect_const (uniformWeight (Ω := X l))
        uniformWeight_sum_eq_one
        (weightedExpect uniformWeight
          (fun x : X l => Φ ((Equiv.piSplitAt l X).symm (x, rest))))]
      apply uniformExpect_congr
      intro x0
      congr 1
      funext x
      rw [hmerge_update]

/-- Two-coordinate version: resample pivot `l` and sink `j0` independently.
    (No distinctness hypothesis is needed for the identity itself.) -/
theorem uniformExpect_update_update_eq {k : ℕ} {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (l j0 : Fin k)
    (Φ : (∀ i, X i) → ℝ) :
    weightedExpect uniformWeight Φ =
      weightedExpect uniformWeight (fun z =>
        weightedExpect uniformWeight (fun x : X l =>
          weightedExpect uniformWeight
            (fun y : X j0 => Φ (Function.update (Function.update z l x) j0 y)))) := by
  let Φ' : (∀ i, X i) → ℝ :=
    fun w => weightedExpect uniformWeight (fun y => Φ (Function.update w j0 y))
  calc
    weightedExpect uniformWeight Φ = weightedExpect uniformWeight Φ' :=
      uniformExpect_update_eq j0 Φ
    _ = weightedExpect uniformWeight (fun z =>
          weightedExpect uniformWeight (fun x : X l =>
            weightedExpect uniformWeight
              (fun y : X j0 =>
                Φ (Function.update (Function.update z l x) j0 y)))) :=
      uniformExpect_update_eq l Φ'

/-! ## The induced-subgraph product and its basic facts -/

/-- Product over ordered pairs `i < j` in `I`, written with `1` off the
    oriented pairs.  `Zval438 Fij I` is `Z_I` (with `2^{-|I|}` written
    as `((2:ℝ)^|I|)⁻¹` in the main theorem). -/
def pairProd438 {k : ℕ} {X : Fin k → Type*} (Fij : ∀ i j, X i → X j → ℝ)
    (I : Finset (Fin k)) (w : ∀ i, X i) : ℝ :=
  ∏ i ∈ I, ∏ j ∈ I, if i < j then Fij i j (w i) (w j) else 1

def Zval438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (Fij : ∀ i j, X i → X j → ℝ) (I : Finset (Fin k)) : ℝ :=
  weightedExpect uniformWeight (fun w => pairProd438 Fij I w)

/-- Product of the edges incident to `l` inside `A`, one factor per
    `i ∈ A \ {l}`. -/
def incProd438 {k : ℕ} {X : Fin k → Type*} (Fij : ∀ i j, X i → X j → ℝ)
    (A : Finset (Fin k)) (l : Fin k) (w : ∀ i, X i) : ℝ :=
  ∏ i ∈ A.erase l,
    if i < l then Fij i l (w i) (w l) else Fij l i (w l) (w i)

theorem pairFactor_bounds438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (w : ∀ i, X i) (i j : Fin k) :
    0 ≤ (if i < j then Fij i j (w i) (w j) else 1) ∧
      (if i < j then Fij i j (w i) (w j) else 1) ≤ B := by
  split_ifs with h
  · exact hFB i j h _ _
  · constructor
    · norm_num
    · exact hB

theorem prod_bounds438 {ι : Type*} (s : Finset ι) (g : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ B) :
    0 ≤ ∏ i ∈ s, g i ∧ ∏ i ∈ s, g i ≤ B ^ s.card := by
  refine ⟨Finset.prod_nonneg (fun i hi => (h i hi).1), ?_⟩
  refine (Finset.prod_le_prod₀ (fun i hi => (h i hi).1)
    (fun i hi => (h i hi).2)).trans_eq ?_
  simp

theorem pairProd_bounds438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (I : Finset (Fin k)) (w : ∀ i, X i) :
    0 ≤ pairProd438 Fij I w ∧ pairProd438 Fij I w ≤ B ^ (k * k) := by
  have hcard : I.card ≤ k := by
    have h := Finset.card_le_univ I
    simpa using h
  refine ⟨?_, ?_⟩
  · unfold pairProd438
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j _
    exact (pairFactor_bounds438 hB hFB w i j).1
  · calc
      pairProd438 Fij I w ≤ ∏ i ∈ I, ∏ _j ∈ I, B := by
        unfold pairProd438
        apply Finset.prod_le_prod₀
        · intro i _
          apply Finset.prod_nonneg
          intro j _
          exact (pairFactor_bounds438 hB hFB w i j).1
        · intro i _
          apply Finset.prod_le_prod₀
          · intro j _
            exact (pairFactor_bounds438 hB hFB w i j).1
          · intro j _
            exact (pairFactor_bounds438 hB hFB w i j).2
      _ = B ^ (I.card * I.card) := by
        simp [Finset.prod_const, ← pow_mul]
      _ ≤ B ^ (k * k) :=
        pow_le_pow_right₀ hB (Nat.mul_le_mul hcard hcard)

theorem pairProd_congr438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {I : Finset (Fin k)} {w w' : ∀ i, X i}
    (h : ∀ i ∈ I, w i = w' i) :
    pairProd438 Fij I w = pairProd438 Fij I w' := by
  unfold pairProd438
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  rw [h i hi, h j hj]

theorem incProd_congr438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {A : Finset (Fin k)} {l : Fin k}
    (hl : l ∈ A) {w w' : ∀ i, X i} (h : ∀ i ∈ A, w i = w' i) :
    incProd438 Fij A l w = incProd438 Fij A l w' := by
  unfold incProd438
  apply Finset.prod_congr rfl
  intro i hi
  have hiA : i ∈ A := Finset.mem_of_mem_erase hi
  rw [h i hiA, h l hl]

/-- Inserting one index splits off exactly the edges incident to it. -/
theorem pairProd_insert438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {a : Fin k} {C : Finset (Fin k)}
    (ha : a ∉ C) (w : ∀ i, X i) :
    pairProd438 Fij (insert a C) w =
      pairProd438 Fij C w * ∏ i ∈ C,
        (if i < a then Fij i a (w i) (w a) else Fij a i (w a) (w i)) := by
  have hrow : ∀ i ∈ C,
      (∏ j ∈ insert a C, if i < j then Fij i j (w i) (w j) else 1) =
        (if i < a then Fij i a (w i) (w a) else 1) *
          ∏ j ∈ C, if i < j then Fij i j (w i) (w j) else 1 := by
    intro i _
    rw [Finset.prod_insert ha]
  have hrowa :
      (∏ j ∈ insert a C, if a < j then Fij a j (w a) (w j) else 1) =
        ∏ j ∈ C, if a < j then Fij a j (w a) (w j) else 1 := by
    rw [Finset.prod_insert ha]
    simp
  have hedge : ∀ i ∈ C,
      (if i < a then Fij i a (w i) (w a) else Fij a i (w a) (w i)) =
        (if a < i then Fij a i (w a) (w i) else 1) *
          (if i < a then Fij i a (w i) (w a) else 1) := by
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    by_cases h : i < a
    · simp [h, not_lt.mpr h.le]
    · have hai : a < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hia)
      simp [h, hai]
  unfold pairProd438
  rw [Finset.prod_insert ha, hrowa]
  rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib,
    Finset.prod_congr rfl hedge, Finset.prod_mul_distrib]
  ring

theorem pairProd_insert_max438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {a : Fin k} {C : Finset (Fin k)}
    (ha : a ∉ C) (hmax : ∀ i ∈ C, i < a) (w : ∀ i, X i) :
    pairProd438 Fij (insert a C) w =
      pairProd438 Fij C w * ∏ i ∈ C, Fij i a (w i) (w a) := by
  rw [pairProd_insert438 ha]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [hmax i hi]

theorem pairProd_eq_erase_mul_inc438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {A : Finset (Fin k)} {l : Fin k}
    (hl : l ∈ A) (w : ∀ i, X i) :
    pairProd438 Fij A w =
      pairProd438 Fij (A.erase l) w * incProd438 Fij A l w := by
  conv_lhs => rw [← Finset.insert_erase hl]
  rw [pairProd_insert438 (Finset.notMem_erase l A)]
  rfl

theorem incProd_bounds438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    {A : Finset (Fin k)} {l : Fin k} (w : ∀ i, X i) :
    0 ≤ incProd438 Fij A l w ∧ incProd438 Fij A l w ≤ B ^ k := by
  have hfact : ∀ i ∈ A.erase l,
      0 ≤ (if i < l then Fij i l (w i) (w l) else Fij l i (w l) (w i)) ∧
        (if i < l then Fij i l (w i) (w l) else Fij l i (w l) (w i)) ≤ B := by
    intro i hi
    have hne : i ≠ l := Finset.ne_of_mem_erase hi
    by_cases h : i < l
    · simp only [if_pos h]
      exact hFB i l h _ _
    · have hli : l < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      simp only [if_neg h]
      exact hFB l i hli _ _
  have hcard : (A.erase l).card ≤ k := by
    have h := Finset.card_le_univ (A.erase l)
    simpa using h
  unfold incProd438
  obtain ⟨h0, hle⟩ := prod_bounds438 (A.erase l)
    (fun i => if i < l then Fij i l (w i) (w l) else Fij l i (w l) (w i)) B hfact
  exact ⟨h0, hle.trans (pow_le_pow_right₀ hB hcard)⟩

/-! ## Telescoping over a finset in a linear order -/

theorem prod_sub_one_eq_sum438 {α : Type*} [LinearOrder α] [DecidableEq α]
    (s : Finset α) (G : α → ℝ) :
    ∏ i ∈ s, G i - 1 =
      ∑ l ∈ s, (∏ i ∈ s.filter (· < l), G i) * (G l - 1) := by
  refine Finset.induction_on_max s ?_ ?_
  · simp
  · intro a t ha ih
    have ha_not : a ∉ t := fun h => lt_irrefl a (ha a h)
    have hfilter_a : (insert a t).filter (· < a) = t := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    have hfilter_l : ∀ l ∈ t, (insert a t).filter (· < l) = t.filter (· < l) := by
      intro l hl
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (not_lt.mpr (ha l hl).le)
        · exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨Or.inr hx, h⟩
    have hsum : (∑ l ∈ t,
          (∏ i ∈ (insert a t).filter (· < l), G i) * (G l - 1)) =
        ∑ l ∈ t, (∏ i ∈ t.filter (· < l), G i) * (G l - 1) :=
      Finset.sum_congr rfl (fun l hl => by rw [hfilter_l l hl])
    rw [Finset.prod_insert ha_not, Finset.sum_insert ha_not, hfilter_a, hsum]
    linear_combination ih

/-! ## The constant-one kernel and the `G = 2^(1/(2k))` power identities -/

theorem sum_prod_uniformWeight438 {α : Type*} [Fintype α] [Nonempty α]
    (n : ℕ) :
    ∑ xs : Fin n → α, ∏ i, uniformWeight (Ω := α) (xs i) = 1 := by
  have h : ∀ xs : Fin n → α,
      (∏ i, uniformWeight (Ω := α) (xs i)) = uniformWeight (Ω := Fin n → α) xs :=
    fun xs => (uniformWeight_fin_fun_eq_prod n xs).symm
  simp_rw [h]
  exact uniformWeight_sum_eq_one

theorem uniformGridRawMoment_const_one438 {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (r s : ℕ) :
    uniformGridRawMoment r s ((fun _ _ => (1 : ℝ)) : α → β → ℝ) = 1 := by
  unfold uniformGridRawMoment
  have hinner : ∀ ys : Fin s → β,
      weightedExpect (fun xs : Fin r → α => ∏ i, uniformWeight (Ω := α) (xs i))
        (fun xs => ∏ i : Fin r, ∏ _b : Fin s, (1 : ℝ)) = 1 := by
    intro ys
    rw [show (fun xs : Fin r → α => ∏ i : Fin r, ∏ _b : Fin s, (1 : ℝ)) =
      fun _ => (1 : ℝ) from by funext xs; simp]
    exact weightedExpect_const _ (sum_prod_uniformWeight438 r) 1
  rw [show (fun ys : Fin s → β =>
        weightedExpect (fun xs : Fin r → α => ∏ i, uniformWeight (Ω := α) (xs i))
          (fun xs => ∏ i : Fin r, ∏ b : Fin s,
            ((fun _ _ => (1 : ℝ)) : α → β → ℝ) (xs i) (ys b))) =
      fun _ => (1 : ℝ) from by funext ys; exact hinner ys]
  exact weightedExpect_const _ (sum_prod_uniformWeight438 s) 1

theorem G438_pow_eq {k p : ℕ} (hk : 0 < k) :
    ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ ((2 * k) * (k * p)) = (2 : ℝ) ^ (k * p) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ((2 * k) * (k * p)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) (k * p)]
  congr 1
  push_cast
  field_simp

theorem G438_pow_le {k : ℕ} (hk : 0 < k) :
    ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ k ≤ 2 := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hexp : ((2 * (k : ℝ))⁻¹) * (k : ℝ) = (1 : ℝ) / 2 := by field_simp
  calc
    ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ k =
        (2 : ℝ) ^ (((2 * (k : ℝ))⁻¹) * (k : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by rw [hexp]
    _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

theorem one_le_G438_pow {k : ℕ} :
    (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * (k : ℝ))⁻¹) := by
  apply Real.one_le_rpow (by norm_num)
  positivity

/-! ## Tilt bounds: `q0 = Q0 / M`, `q1` = incident product -/

theorem two_pow_le_four_pow438 (k : ℕ) :
    (2 : ℝ) ^ k ≤ (4 : ℝ) ^ (k * k) := by
  have hle : k ≤ 2 * (k * k) := by
    have h := Nat.le_mul_self k
    omega
  calc
    (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * (k * k)) :=
      pow_le_pow_right₀ (by norm_num) hle
    _ = (4 : ℝ) ^ (k * k) := by
      rw [pow_mul]
      norm_num

theorem q0_bounds438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {B M : ℝ} (hB : 1 ≤ B)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    {A : Finset (Fin k)} {l : Fin k}
    (hMpos : 0 < M) (hMge : ((2 : ℝ) ^ A.card)⁻¹ ≤ M)
    (z : ∀ i, X i) :
    0 ≤ pairProd438 Fij (A.erase l) z / M ∧
      pairProd438 Fij (A.erase l) z / M ≤ ((4 * B) ^ k) ^ k := by
  obtain ⟨hp0, hpB⟩ := pairProd_bounds438 hB hFB (A.erase l) z
  have hcardA : A.card ≤ k := by
    have h := Finset.card_le_univ A
    simpa using h
  have hMinv : M⁻¹ ≤ (2 : ℝ) ^ k := by
    calc
      M⁻¹ ≤ (((2 : ℝ) ^ A.card)⁻¹)⁻¹ :=
        (inv_le_inv₀ hMpos (by positivity)).mpr hMge
      _ = (2 : ℝ) ^ A.card := inv_inv _
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hcardA
  constructor
  · exact div_nonneg hp0 hMpos.le
  · calc
      pairProd438 Fij (A.erase l) z / M =
          pairProd438 Fij (A.erase l) z * M⁻¹ := div_eq_mul_inv _ _
      _ ≤ B ^ (k * k) * (2 : ℝ) ^ k :=
        mul_le_mul hpB hMinv (inv_nonneg.mpr hMpos.le) (by positivity)
      _ = (2 : ℝ) ^ k * B ^ (k * k) := mul_comm _ _
      _ ≤ (4 : ℝ) ^ (k * k) * B ^ (k * k) :=
        mul_le_mul_of_nonneg_right (two_pow_le_four_pow438 k) (by positivity)
      _ = ((4 * B) ^ k) ^ k := by
        rw [← pow_mul, mul_pow]

theorem q1_bounds438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    {A : Finset (Fin k)} {l : Fin k} (x : X l) (z : ∀ i, X i) :
    0 ≤ incProd438 Fij A l (Function.update z l x) ∧
      incProd438 Fij A l (Function.update z l x) ≤ (4 * B) ^ k := by
  obtain ⟨h0, hle⟩ := incProd_bounds438 hB hFB (A := A) (l := l)
    (Function.update z l x)
  refine ⟨h0, hle.trans ?_⟩
  apply pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ B)
  linarith

theorem q0_mean_le438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {B M : ℝ} (hB : 1 ≤ B)
    {A : Finset (Fin k)} {l : Fin k}
    (hMpos : 0 < M) (hMge : ((2 : ℝ) ^ A.card)⁻¹ ≤ M)
    (hCupper : Zval438 Fij (A.erase l) ≤ (2 : ℝ) ^ (A.erase l).card)
    (hClower : ((2 : ℝ) ^ (A.erase l).card)⁻¹ ≤ Zval438 Fij (A.erase l)) :
    weightedExpect uniformWeight
        (fun z => pairProd438 Fij (A.erase l) z / M) ≤ (4 * B) ^ k := by
  have hC0 : 0 ≤ Zval438 Fij (A.erase l) :=
    le_trans (by positivity) hClower
  have heq : weightedExpect uniformWeight
        (fun z => pairProd438 Fij (A.erase l) z / M) =
      Zval438 Fij (A.erase l) / M := by
    unfold Zval438
    rw [show (fun z => pairProd438 Fij (A.erase l) z / M) =
      (fun z => pairProd438 Fij (A.erase l) z * M⁻¹) from
        funext fun z => div_eq_mul_inv _ _]
    rw [weightedExpect_mul_right_const, div_eq_mul_inv]
  rw [heq]
  have hcardA : A.card ≤ k := by
    have h := Finset.card_le_univ A
    simpa using h
  have hcardC : (A.erase l).card ≤ A.card := Finset.card_le_card (Finset.erase_subset l A)
  calc
    Zval438 Fij (A.erase l) / M ≤
        (2 : ℝ) ^ (A.erase l).card / ((2 : ℝ) ^ A.card)⁻¹ := by
      gcongr
    _ = (2 : ℝ) ^ ((A.erase l).card + A.card) := by
      rw [div_inv_eq_mul, ← pow_add]
    _ ≤ (2 : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (4 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    _ ≤ (4 * B) ^ k := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith

/-- The normalisation `E_z [q0 · E_x q1] = 1`: the edges of `A` split
    into those not incident to `l` (in `q0`) and those incident to `l`
    (in `q1`), and `E_x` over an independent pivot copy is the update
    transport. -/
theorem q0_q1_norm438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {M : ℝ} (hMne : M ≠ 0)
    {A : Finset (Fin k)} {l : Fin k} (hl : l ∈ A)
    (hMeq : M = Zval438 Fij A) :
    weightedExpect uniformWeight
        (fun z => (pairProd438 Fij (A.erase l) z / M) *
          weightedExpect uniformWeight
            (fun x : X l => incProd438 Fij A l (Function.update z l x))) = 1 := by
  have hpoint : ∀ (z : ∀ i, X i) (x : X l),
      pairProd438 Fij A (Function.update z l x) / M =
        (pairProd438 Fij (A.erase l) z / M) *
          incProd438 Fij A l (Function.update z l x) := by
    intro z x
    have hCeq : pairProd438 Fij (A.erase l) (Function.update z l x) =
        pairProd438 Fij (A.erase l) z := by
      apply pairProd_congr438
      intro i hi
      have hne : i ≠ l := Finset.ne_of_mem_erase hi
      exact Function.update_of_ne hne x z
    rw [pairProd_eq_erase_mul_inc438 hl, hCeq]
    ring
  calc
    weightedExpect uniformWeight
        (fun z => (pairProd438 Fij (A.erase l) z / M) *
          weightedExpect uniformWeight
            (fun x : X l => incProd438 Fij A l (Function.update z l x))) =
        weightedExpect uniformWeight (fun z =>
          weightedExpect uniformWeight
            (fun x : X l => pairProd438 Fij A (Function.update z l x) / M)) := by
      apply uniformExpect_congr
      intro z
      rw [← weightedExpect_mul_left_const]
      apply congrArg
      funext x
      rw [hpoint z x]
    _ = weightedExpect uniformWeight (fun w => pairProd438 Fij A w / M) :=
      (uniformExpect_update_eq l (fun w => pairProd438 Fij A w / M)).symm
    _ = Zval438 Fij A / M := by
      unfold Zval438
      rw [show (fun w => pairProd438 Fij A w / M) =
        (fun w => pairProd438 Fij A w * M⁻¹) from
          funext fun w => div_eq_mul_inv _ _]
      rw [weightedExpect_mul_right_const, div_eq_mul_inv]
    _ = 1 := by rw [← hMeq]; exact div_self hMne

/-- The full product `∏ t : Fin k, K t (z t) y` with `K t = F_{t,j0}` on
    `A ∩ {· < l}` and `1` elsewhere is the telescoping "earlier" product. -/
theorem prod_K_eq_early438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {A : Finset (Fin k)} {l j0 : Fin k}
    (z : ∀ i, X i) (y : X j0) :
    (∏ t : Fin k,
      if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1) =
      ∏ i ∈ A.filter (· < l), Fij i j0 (z i) y := by
  calc
    (∏ t : Fin k, if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1) =
        ∏ t ∈ Finset.univ.filter (fun t => t ∈ A ∧ t < l), Fij t j0 (z t) y :=
      (Finset.prod_filter _ _).symm
    _ = ∏ i ∈ A.filter (· < l), Fij i j0 (z i) y := by
      congr 1
      ext t
      simp

/-! ## Term transport to the `weighted_pivot` expression -/

theorem term_transport438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {M : ℝ}
    {A : Finset (Fin k)} {l j0 : Fin k}
    (hl : l ∈ A) (hlj : l < j0) (hj0 : j0 ∉ A) :
    weightedExpect uniformWeight
        (fun w => (pairProd438 Fij A w / M) *
          ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
            (Fij l j0 (w l) (w j0) - 1))) =
      weightedExpect uniformWeight
        (fun z => (pairProd438 Fij (A.erase l) z / M) *
          weightedExpect uniformWeight
            (fun x : X l => incProd438 Fij A l (Function.update z l x) *
              Sub435Gram435.term (fun t : Fin k => X t)
                (fun u y => Fij l j0 u y - 1)
                (fun t (zt : X t) y =>
                  if t ∈ A ∧ t < l then Fij t j0 zt y else 1) x z)) := by
  have hljne : l ≠ j0 := ne_of_lt hlj
  have hpoint : ∀ (z : ∀ i, X i) (x : X l) (y : X j0),
      (pairProd438 Fij A (Function.update (Function.update z l x) j0 y) / M) *
          ((∏ i ∈ A.filter (· < l),
              Fij i j0 ((Function.update (Function.update z l x) j0 y) i)
                ((Function.update (Function.update z l x) j0 y) j0)) *
            (Fij l j0 ((Function.update (Function.update z l x) j0 y) l)
              ((Function.update (Function.update z l x) j0 y) j0) - 1)) =
        (pairProd438 Fij (A.erase l) z / M) *
          (incProd438 Fij A l (Function.update z l x) *
            ((Fij l j0 x y - 1) *
              ∏ t : Fin k, if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1)) := by
    intro z x y
    have hne_of_memA : ∀ i ∈ A, i ≠ j0 := by
      intro i hi h
      exact hj0 (h ▸ hi)
    have hrecon_l : (Function.update (Function.update z l x) j0 y) l = x := by
      rw [Function.update_of_ne hljne, Function.update_self]
    have hrecon_j0 : (Function.update (Function.update z l x) j0 y) j0 = y :=
      Function.update_self _ _ _
    have hagreeC : ∀ i ∈ A.erase l,
        (Function.update (Function.update z l x) j0 y) i = z i := by
      intro i hi
      have hne_l : i ≠ l := Finset.ne_of_mem_erase hi
      have hne_j0 : i ≠ j0 := hne_of_memA i (Finset.mem_of_mem_erase hi)
      rw [Function.update_of_ne hne_j0, Function.update_of_ne hne_l]
    have hagreeA : ∀ i ∈ A,
        (Function.update (Function.update z l x) j0 y) i =
          (Function.update z l x) i := by
      intro i hi
      by_cases h : i = l
      · subst h
        rw [hrecon_l, Function.update_self]
      · have hne_j0 : i ≠ j0 := hne_of_memA i hi
        rw [Function.update_of_ne hne_j0, Function.update_of_ne h]
    have hpairC : pairProd438 Fij (A.erase l)
          (Function.update (Function.update z l x) j0 y) =
        pairProd438 Fij (A.erase l) z :=
      pairProd_congr438 hagreeC
    have hinc : incProd438 Fij A l
          (Function.update (Function.update z l x) j0 y) =
        incProd438 Fij A l (Function.update z l x) :=
      incProd_congr438 hl hagreeA
    have hearly : (∏ i ∈ A.filter (· < l),
          Fij i j0 ((Function.update (Function.update z l x) j0 y) i)
            ((Function.update (Function.update z l x) j0 y) j0)) =
        ∏ t : Fin k, if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1 := by
      rw [prod_K_eq_early438 z y]
      apply Finset.prod_congr rfl
      intro i hi
      have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
      rw [hagreeA i hiA, hrecon_j0, Function.update_of_ne]
      exact ne_of_lt (Finset.mem_filter.mp hi).2
    rw [pairProd_eq_erase_mul_inc438 hl, hpairC, hinc, hearly,
      hrecon_l, hrecon_j0]
    ring
  calc
    weightedExpect uniformWeight
        (fun w => (pairProd438 Fij A w / M) *
          ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
            (Fij l j0 (w l) (w j0) - 1))) =
        weightedExpect uniformWeight (fun z =>
          weightedExpect uniformWeight (fun x : X l =>
            weightedExpect uniformWeight (fun y : X j0 =>
              (pairProd438 Fij A (Function.update (Function.update z l x) j0 y) / M) *
                ((∏ i ∈ A.filter (· < l),
                    Fij i j0 ((Function.update (Function.update z l x) j0 y) i)
                      ((Function.update (Function.update z l x) j0 y) j0)) *
                  (Fij l j0 ((Function.update (Function.update z l x) j0 y) l)
                    ((Function.update (Function.update z l x) j0 y) j0) - 1))))) :=
      uniformExpect_update_update_eq l j0 _
    _ = weightedExpect uniformWeight
          (fun z => (pairProd438 Fij (A.erase l) z / M) *
            weightedExpect uniformWeight
              (fun x : X l => incProd438 Fij A l (Function.update z l x) *
                Sub435Gram435.term (fun t : Fin k => X t)
                  (fun u y => Fij l j0 u y - 1)
                  (fun t (zt : X t) y =>
                    if t ∈ A ∧ t < l then Fij t j0 zt y else 1) x z)) := by
      apply uniformExpect_congr
      intro z
      have hx : ∀ x : X l,
          weightedExpect uniformWeight (fun y : X j0 =>
            (pairProd438 Fij A (Function.update (Function.update z l x) j0 y) / M) *
              ((∏ i ∈ A.filter (· < l),
                  Fij i j0 ((Function.update (Function.update z l x) j0 y) i)
                    ((Function.update (Function.update z l x) j0 y) j0)) *
                (Fij l j0 ((Function.update (Function.update z l x) j0 y) l)
                  ((Function.update (Function.update z l x) j0 y) j0) - 1))) =
            (pairProd438 Fij (A.erase l) z / M) *
              (incProd438 Fij A l (Function.update z l x) *
                Sub435Gram435.term (fun t : Fin k => X t)
                  (fun u y => Fij l j0 u y - 1)
                  (fun t (zt : X t) y =>
                    if t ∈ A ∧ t < l then Fij t j0 zt y else 1) x z) := by
        intro x
        calc
          weightedExpect uniformWeight (fun y : X j0 =>
              (pairProd438 Fij A (Function.update (Function.update z l x) j0 y) / M) *
                ((∏ i ∈ A.filter (· < l),
                    Fij i j0 ((Function.update (Function.update z l x) j0 y) i)
                      ((Function.update (Function.update z l x) j0 y) j0)) *
                  (Fij l j0 ((Function.update (Function.update z l x) j0 y) l)
                    ((Function.update (Function.update z l x) j0 y) j0) - 1))) =
              weightedExpect uniformWeight (fun y : X j0 =>
                (pairProd438 Fij (A.erase l) z / M) *
                  (incProd438 Fij A l (Function.update z l x) *
                    ((Fij l j0 x y - 1) *
                      ∏ t : Fin k,
                        if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1))) :=
            uniformExpect_congr (fun y => hpoint z x y)
          _ = ((pairProd438 Fij (A.erase l) z / M) *
                incProd438 Fij A l (Function.update z l x)) *
              weightedExpect uniformWeight (fun y : X j0 =>
                (Fij l j0 x y - 1) *
                  ∏ t : Fin k,
                    if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1) := by
            rw [show (fun y : X j0 => (pairProd438 Fij (A.erase l) z / M) *
                  (incProd438 Fij A l (Function.update z l x) *
                    ((Fij l j0 x y - 1) *
                      ∏ t : Fin k,
                        if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1))) =
                (fun y : X j0 => ((pairProd438 Fij (A.erase l) z / M) *
                    incProd438 Fij A l (Function.update z l x)) *
                  ((Fij l j0 x y - 1) *
                    ∏ t : Fin k,
                      if t ∈ A ∧ t < l then Fij t j0 (z t) y else 1)) from
                funext fun y => by ring]
            exact weightedExpect_mul_left _ _ _
          _ = (pairProd438 Fij (A.erase l) z / M) *
                (incProd438 Fij A l (Function.update z l x) *
                  Sub435Gram435.term (fun t : Fin k => X t)
                    (fun u y => Fij l j0 u y - 1)
                    (fun t (zt : X t) y =>
                      if t ∈ A ∧ t < l then Fij t j0 zt y else 1) x z) := by
            rw [mul_assoc]
            rfl
      calc
        weightedExpect uniformWeight (fun x : X l =>
            weightedExpect uniformWeight (fun y : X j0 =>
              (pairProd438 Fij A (Function.update (Function.update z l x) j0 y) / M) *
                ((∏ i ∈ A.filter (· < l),
                    Fij i j0 ((Function.update (Function.update z l x) j0 y) i)
                      ((Function.update (Function.update z l x) j0 y) j0)) *
                  (Fij l j0 ((Function.update (Function.update z l x) j0 y) l)
                    ((Function.update (Function.update z l x) j0 y) j0) - 1)))) =
            weightedExpect uniformWeight (fun x : X l =>
              (pairProd438 Fij (A.erase l) z / M) *
                (incProd438 Fij A l (Function.update z l x) *
                  Sub435Gram435.term (fun t : Fin k => X t)
                    (fun u y => Fij l j0 u y - 1)
                    (fun t (zt : X t) y =>
                      if t ∈ A ∧ t < l then Fij t j0 zt y else 1) x z)) :=
          uniformExpect_congr hx
        _ = (pairProd438 Fij (A.erase l) z / M) *
              weightedExpect uniformWeight
                (fun x : X l => incProd438 Fij A l (Function.update z l x) *
                  Sub435Gram435.term (fun t : Fin k => X t)
                    (fun u y => Fij l j0 u y - 1)
                    (fun t (zt : X t) y =>
                      if t ∈ A ∧ t < l then Fij t j0 zt y else 1) x z) :=
          weightedExpect_mul_left _ _ _

/-! ## One telescoping term, via `Sub435Gram435.weighted_pivot` -/

theorem pivot_term_abs_le438 {k : ℕ} {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {B M : ℝ} {p : ℕ}
    (hB : 1 ≤ B) (hk : 0 < k) (hp : 0 < p) (he : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (hrow : ∀ i j, i < j → ∀ x,
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (Fij i j x))
    (hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1)) (Fij i j) ≤
        (2 : ℝ) ^ (p + 1))
    (hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p) (Fij i j) ≤ (2 : ℝ) ^ (k * p))
    {A : Finset (Fin k)} {l j0 : Fin k}
    (hl : l ∈ A) (hj0 : j0 ∉ A) (hmax : ∀ i ∈ A, i < j0)
    (hMpos : 0 < M) (hMge : ((2 : ℝ) ^ A.card)⁻¹ ≤ M)
    (hMeq : M = Zval438 Fij A)
    (hCbounds : ((2 : ℝ) ^ (A.erase l).card)⁻¹ ≤ Zval438 Fij (A.erase l) ∧
      Zval438 Fij (A.erase l) ≤ (2 : ℝ) ^ (A.erase l).card) :
    |weightedExpect uniformWeight
        (fun w => (pairProd438 Fij A w / M) *
          ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
            (Fij l j0 (w l) (w j0) - 1)))| ≤ 1 / (2 * (k : ℝ)) := by
  have hlj : l < j0 := hmax l hl
  rw [term_transport438 hl hlj hj0]
  have hKnonneg : ∀ (t : Fin k) (zt : X t) (y : X j0),
      0 ≤ (if t ∈ A ∧ t < l then Fij t j0 zt y else 1) := by
    intro t zt y
    split_ifs with h
    · exact (hFB t j0 (hmax t h.1) zt y).1
    · norm_num
  have hgrid : ∀ t : Fin k,
      uniformGridRawMoment (2 * k) (k * p)
          (fun zt y => if t ∈ A ∧ t < l then Fij t j0 zt y else 1) ≤
        ((2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) ^ ((2 * k) * (k * p)) := by
    intro t
    by_cases ht : t ∈ A ∧ t < l
    · have hKeq : (fun zt y => if t ∈ A ∧ t < l then Fij t j0 zt y else (1 : ℝ)) =
          Fij t j0 := by
        funext zt y
        simp [ht]
      rw [hKeq, G438_pow_eq hk]
      exact hG2k t j0 (hmax t ht.1)
    · have hKeq : (fun zt y => if t ∈ A ∧ t < l then Fij t j0 zt y else (1 : ℝ)) =
          (fun _ _ => (1 : ℝ)) := by
        funext zt y
        simp [ht]
      rw [hKeq, G438_pow_eq hk, uniformGridRawMoment_const_one438]
      exact one_le_pow₀ (by norm_num)
  have hL1 : (1 : ℝ) ≤ (4 * B) ^ k := one_le_pow₀ (by linarith)
  exact Sub435Gram435.weighted_pivot (Z := fun t : Fin k => X t)
    (F := Fij l j0)
    (K := fun t (zt : X t) y => if t ∈ A ∧ t < l then Fij t j0 zt y else 1)
    (q₀ := fun z => pairProd438 Fij (A.erase l) z / M)
    (q₁ := fun x z => incProd438 Fij A l (Function.update z l x))
    (G := (2 : ℝ) ^ ((2 * (k : ℝ))⁻¹)) (L := (4 * B) ^ k)
    hk le_rfl hp he one_le_G438_pow (G438_pow_le hk) hL1 hpL
    (fun x y => (hFB l j0 hlj x y).1) hKnonneg
    (fun x => hrow l j0 hlj x) (hC2 l j0 hlj) hgrid
    (fun z => q0_bounds438 hB hFB hMpos hMge z)
    (fun x z => q1_bounds438 hB hFB x z)
    (q0_mean_le438 hB hMpos hMge hCbounds.2 hCbounds.1)
    (q0_q1_norm438 hMpos.ne' hl hMeq)

/-! ## Base case and the two-sided graph induction -/

theorem pairProd_eq_one_of_card_le_one438 {k : ℕ} {X : Fin k → Type*}
    {Fij : ∀ i j, X i → X j → ℝ} {I : Finset (Fin k)} (hcard : I.card ≤ 1)
    (w : ∀ i, X i) :
    pairProd438 Fij I w = 1 := by
  unfold pairProd438
  apply Finset.prod_eq_one
  intro i hi
  apply Finset.prod_eq_one
  intro j hj
  have hnot : ¬ i < j := by
    intro hij
    have hsub : ({i, j} : Finset (Fin k)) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (ne_of_lt hij)] at h2
    omega
  simp [hnot]

/-- The graph induction of the handoff §2, with `Z_I` written as
    `Zval438 Fij I` and `2^{-|I|}` as `((2:ℝ)^|I|)⁻¹`.  The hypotheses
    `(Row)`, `(C2)`, `(G2k)` are required only for `i < j`; the kernels
    are required to lie in `[0, B]` for `i < j`. -/
theorem two_sided438 {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)]
    {Fij : ∀ i j, X i → X j → ℝ} {B : ℝ} {p : ℕ}
    (hB : 1 ≤ B) (hp2 : 2 ≤ p) (heven : Even p)
    (hpL : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hFB : ∀ i j, i < j → ∀ x y, 0 ≤ Fij i j x y ∧ Fij i j x y ≤ B)
    (hrow : ∀ i j, i < j → ∀ x,
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight (Fij i j x))
    (hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1)) (Fij i j) ≤
        (2 : ℝ) ^ (p + 1))
    (hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p) (Fij i j) ≤ (2 : ℝ) ^ (k * p)) :
    ∀ I : Finset (Fin k),
      ((2 : ℝ) ^ I.card)⁻¹ ≤ Zval438 Fij I ∧
        Zval438 Fij I ≤ (2 : ℝ) ^ I.card := by
  have aux : ∀ n : ℕ, ∀ I : Finset (Fin k), I.card = n →
      ((2 : ℝ) ^ I.card)⁻¹ ≤ Zval438 Fij I ∧
        Zval438 Fij I ≤ (2 : ℝ) ^ I.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hcard
      by_cases hsmall : I.card ≤ 1
      · have hZ1 : Zval438 Fij I = 1 := by
          unfold Zval438
          rw [uniformExpect_congr
            (fun w => pairProd_eq_one_of_card_le_one438 hsmall w)]
          exact weightedExpect_const _ uniformWeight_sum_eq_one 1
        rw [hZ1]
        constructor
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        · exact one_le_pow₀ (by norm_num)
      · have hIpos : 0 < I.card := by omega
        have hIne : I.Nonempty := Finset.card_pos.mp hIpos
        set j0 := I.max' hIne with hj0def
        have hj0mem : j0 ∈ I := by
          rw [hj0def]
          exact Finset.max'_mem I hIne
        have hmaxI : ∀ i ∈ I, i ≤ j0 := by
          intro i hi
          rw [hj0def]
          exact Finset.le_max' I i hi
        set A := I.erase j0 with hAdef
        have hj0notA : j0 ∉ A := by
          rw [hAdef]
          exact Finset.notMem_erase j0 I
        have hmaxA : ∀ i ∈ A, i < j0 := by
          intro i hi
          have hiI : i ∈ I := by
            rw [hAdef] at hi
            exact Finset.mem_of_mem_erase hi
          have hine : i ≠ j0 := by
            rw [hAdef] at hi
            exact Finset.ne_of_mem_erase hi
          exact lt_of_le_of_ne (hmaxI i hiI) hine
        have hAcard1 : A.card + 1 = I.card := by
          rw [hAdef, Finset.card_erase_of_mem hj0mem]
          omega
        have hcardA_lt : A.card < n := by omega
        have hA := ih A.card hcardA_lt A rfl
        have hMpos : 0 < Zval438 Fij A :=
          lt_of_lt_of_le (by positivity) hA.1
        have hMne : Zval438 Fij A ≠ 0 := hMpos.ne'
        have hcardI_le_k : I.card ≤ k := by
          have h := Finset.card_le_univ I
          simpa using h
        have hcardA_le_k : A.card ≤ k := le_trans (by omega) hcardI_le_k
        have hk0 : 0 < k := by omega
        have hp0 : 0 < p := by omega
        have hpoint : ∀ w : ∀ i, X i,
            pairProd438 Fij I w = pairProd438 Fij A w +
              ∑ l ∈ A, pairProd438 Fij A w *
                ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                  (Fij l j0 (w l) (w j0) - 1)) := by
          intro w
          have hIeq : I = insert j0 A := by
            rw [hAdef]
            exact (Finset.insert_erase hj0mem).symm
          have hfac : pairProd438 Fij I w =
              pairProd438 Fij A w * ∏ i ∈ A, Fij i j0 (w i) (w j0) := by
            rw [hIeq]
            exact pairProd_insert_max438 hj0notA hmaxA w
          have htele := prod_sub_one_eq_sum438 A (fun i => Fij i j0 (w i) (w j0))
          calc
            pairProd438 Fij I w =
                pairProd438 Fij A w * ∏ i ∈ A, Fij i j0 (w i) (w j0) := hfac
            _ = pairProd438 Fij A w *
                  (1 + ∑ l ∈ A, (∏ i ∈ A.filter (· < l),
                    Fij i j0 (w i) (w j0)) * (Fij l j0 (w l) (w j0) - 1)) := by
              rw [← htele]
              ring
            _ = pairProd438 Fij A w +
                  ∑ l ∈ A, pairProd438 Fij A w *
                    ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                      (Fij l j0 (w l) (w j0) - 1)) := by
              rw [mul_add, mul_one, Finset.mul_sum]
        have hZeq : Zval438 Fij I = Zval438 Fij A +
            ∑ l ∈ A, weightedExpect uniformWeight
              (fun w => pairProd438 Fij A w *
                ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                  (Fij l j0 (w l) (w j0) - 1))) := by
          unfold Zval438
          rw [uniformExpect_congr hpoint, weightedExpect_add,
            weightedExpect_sum438]
        have hterm : ∀ l ∈ A,
            |weightedExpect uniformWeight
              (fun w => pairProd438 Fij A w *
                ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                  (Fij l j0 (w l) (w j0) - 1)))| ≤
              Zval438 Fij A / (2 * (k : ℝ)) := by
          intro l hl
          have hcardC_lt : (A.erase l).card < n :=
            lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset l A))
              hcardA_lt
          have hC := ih _ hcardC_lt (A.erase l) rfl
          have hpiv := pivot_term_abs_le438 hB hk0 hp0 heven hpL hFB hrow
            hC2 hG2k hl hj0notA hmaxA hMpos hA.1 rfl hC
          have hconv : weightedExpect uniformWeight
                (fun w => pairProd438 Fij A w *
                  ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                    (Fij l j0 (w l) (w j0) - 1))) =
              Zval438 Fij A * weightedExpect uniformWeight
                (fun w => (pairProd438 Fij A w / Zval438 Fij A) *
                  ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                    (Fij l j0 (w l) (w j0) - 1))) := by
            calc
              weightedExpect uniformWeight
                  (fun w => pairProd438 Fij A w *
                    ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                      (Fij l j0 (w l) (w j0) - 1))) =
                  weightedExpect uniformWeight
                    (fun w => Zval438 Fij A *
                      ((pairProd438 Fij A w / Zval438 Fij A) *
                        ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                          (Fij l j0 (w l) (w j0) - 1)))) :=
                uniformExpect_congr (fun w => by field_simp)
              _ = Zval438 Fij A * weightedExpect uniformWeight
                    (fun w => (pairProd438 Fij A w / Zval438 Fij A) *
                      ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                        (Fij l j0 (w l) (w j0) - 1))) :=
                weightedExpect_mul_left _ _ _
          rw [hconv, abs_mul, abs_of_pos hMpos]
          calc
            Zval438 Fij A * |weightedExpect uniformWeight
                (fun w => (pairProd438 Fij A w / Zval438 Fij A) *
                  ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                    (Fij l j0 (w l) (w j0) - 1)))| ≤
                Zval438 Fij A * (1 / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hpiv hMpos.le
            _ = Zval438 Fij A / (2 * (k : ℝ)) := by ring
        have hdiff : |Zval438 Fij I - Zval438 Fij A| ≤ Zval438 Fij A / 2 := by
          have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
          rw [hZeq]
          calc
            |(Zval438 Fij A +
                ∑ l ∈ A, weightedExpect uniformWeight
                  (fun w => pairProd438 Fij A w *
                    ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                      (Fij l j0 (w l) (w j0) - 1)))) - Zval438 Fij A| =
                |∑ l ∈ A, weightedExpect uniformWeight
                  (fun w => pairProd438 Fij A w *
                    ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                      (Fij l j0 (w l) (w j0) - 1)))| := by simp
            _ ≤ ∑ l ∈ A, |weightedExpect uniformWeight
                  (fun w => pairProd438 Fij A w *
                    ((∏ i ∈ A.filter (· < l), Fij i j0 (w i) (w j0)) *
                      (Fij l j0 (w l) (w j0) - 1)))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _l ∈ A, Zval438 Fij A / (2 * (k : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = (A.card : ℝ) * (Zval438 Fij A / (2 * (k : ℝ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (k : ℝ) * (Zval438 Fij A / (2 * (k : ℝ))) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact_mod_cast hcardA_le_k
            _ = Zval438 Fij A / 2 := by field_simp
        have hcardI_eq : I.card = A.card + 1 := hAcard1.symm
        rw [hcardI_eq, pow_succ]
        have habs := abs_le.mp hdiff
        have hinv : (((2 : ℝ) ^ A.card) * 2)⁻¹ =
            ((2 : ℝ) ^ A.card)⁻¹ / 2 := by
          rw [mul_inv]
          ring
        rw [hinv]
        constructor
        · linarith [hA.1, habs.1]
        · have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ A.card := by positivity
          linarith [hA.2, habs.2, hpow0]
  exact fun I => aux I.card I rfl

#print axioms two_sided438

end
end Erdos787Analytic.Sub441GraphInd
