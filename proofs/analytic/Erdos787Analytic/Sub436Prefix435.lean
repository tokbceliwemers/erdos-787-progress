import Erdos787Analytic.ConditionedGraphPair

/- Uncentred grid to a large common neighborhood, without a layer split. -/
open Erdos787Analytic
open Classical

namespace Erdos787Analytic.Sub436Prefix435
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {s r R : ℕ}

def common (F : X → Y → ℝ) (xs : Fin r → X) : ℝ :=
  weightedExpect uniformWeight (fun y => ∏ i, F (xs i) y)

theorem grid (s r : ℕ) (F : X → Y → ℝ) :
    uniformGridRawMoment r s F =
      weightedExpect uniformWeight (fun xs : Fin r → X => common F xs ^ s) := by
  rw [uniformGridRawMoment_transpose,uniformGridRawMoment_eq_source_block]
  rfl

omit [Fintype X] in
theorem cons_common (F : X → Y → ℝ) (xs : Fin r → X) (x : X) :
    common F (Fin.cons (α:=fun _ => X) x xs) = weightedExpect uniformWeight
      (fun y => F x y * ∏ i, F (xs i) y) := by
  simp [common,Fin.prod_univ_succ]

omit [Fintype Y] in
theorem uniform_split (H : (Fin (r+1) → X) → ℝ) :
    weightedExpect uniformWeight H =
      weightedExpect uniformWeight (fun xs : Fin r → X =>
        weightedExpect uniformWeight (fun x : X => H (Fin.cons (α:=fun _ => X) x xs))) := by
  let e := Fin.consEquiv (n:=r) (fun _ => X)
  unfold weightedExpect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro xs _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change uniformWeight (e (x,xs)) * H (e (x,xs)) =
    uniformWeight xs * (uniformWeight x * H (e (x,xs)))
  rw [← mul_assoc, mul_comm (uniformWeight xs), ← uniformWeight_prod_eq_hetero]
  unfold uniformWeight
  rw [Fintype.card_congr e]

theorem small_prefix [Nonempty X] {B : ℝ} (F : X → Y → ℝ)
    (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ B)
    (xs : Fin r → X) (ht : B * common F xs < 1) (s : ℕ) :
    weightedExpect uniformWeight (fun x : X =>
      common F (Fin.cons (α:=fun _ => X) x xs)^s) ≤ 1 := by
  have hh (x : X) : common F (Fin.cons (α:=fun _ => X) x xs)^s ≤ 1 := by
    rw [cons_common]
    have hn (y : Y) : 0 ≤ ∏ i, F (xs i) y :=
      Finset.prod_nonneg fun i _ => (hF _ _).1
    apply pow_le_one₀
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg _)
        (mul_nonneg (hF _ _).1 (hn y))
    apply le_trans _ ht.le
    unfold common
    rw [← weightedExpect_mul_left_const]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hF x y).2 (hn y)) (uniformWeight_nonneg _)
  apply le_trans _ (le_of_eq (uniformWeight_sum_eq_one (Ω:=X)))
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (uniformWeight_nonneg _) (hh x)

theorem high_prefix [Nonempty X] [Nonempty Y]
    (F : X → Y → ℝ) {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ B)
    (hgrid : (1+L)^R < uniformGridRawMoment R s F) :
    ∃ r < R, ∃ xs : Fin r → X, 1 ≤ B * common F xs ∧
      L < weightedExpect uniformWeight (fun x : X =>
        (common F (Fin.cons (α:=fun _ => X) x xs) / common F xs)^s) := by
  by_contra! h
  have hstep (r : ℕ) (hr : r < R) (xs : Fin r → X) :
      weightedExpect uniformWeight (fun x : X =>
        common F (Fin.cons (α:=fun _ => X) x xs)^s) ≤ 1 + L * common F xs ^ s := by
    rcases lt_or_ge (B * common F xs) 1 with ht|ht
    · have hnn : 0 ≤ common F xs := Finset.sum_nonneg fun y _ =>
        mul_nonneg (uniformWeight_nonneg _) (Finset.prod_nonneg fun i _ => (hF _ _).1)
      exact (small_prefix F hF xs ht s).trans (le_add_of_nonneg_right (by positivity))
    have ha := h r hr xs ht
    have hc : 0 < common F xs := pos_of_mul_pos_right (by linarith : 0 < B * common F xs) hB.le
    simp only [weightedExpect,div_pow,← mul_div_assoc,← Finset.sum_div] at ha
    exact ((div_le_iff₀ (pow_pos hc s)).mp ha).trans (le_add_of_nonneg_left (by norm_num))
  have hi (r : ℕ) (hr : r ≤ R) :
      weightedExpect uniformWeight (fun xs : Fin r → X => common F xs ^ s) ≤ (1+L)^r := by
    induction r with
    | zero =>
      have hc (xs : Fin 0 → X) : common F xs = 1 := by
        simpa [common,weightedExpect] using (uniformWeight_sum_eq_one (Ω:=Y))
      simp only [hc,one_pow,pow_zero,weightedExpect_const _ uniformWeight_sum_eq_one]
      exact le_rfl
    | succ r ih =>
      rw [uniform_split]
      calc
        _ ≤ weightedExpect uniformWeight (fun xs : Fin r → X => 1 + L * common F xs^s) :=
          Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hstep r hr xs)
            (uniformWeight_nonneg _)
        _ ≤ 1+L*(1+L)^r := by
          rw [weightedExpect_add,weightedExpect_const _ uniformWeight_sum_eq_one,
            weightedExpect_mul_left_const]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (by omega)) hL)
        _ ≤ _ := by
          have hp : (1:ℝ) ≤ (1+L)^r := one_le_pow₀ (by linarith)
          rw [pow_succ]; linarith
  rw [grid] at hgrid
  exact (not_lt_of_ge (hi R le_rfl)) hgrid

def box (E : X → Y → Prop) (xs : Fin r → X) : Finset Y :=
  Finset.univ.filter fun y => ∀ i, E (xs i) y

def normalized (E : X → Y → Prop) (B : ℝ) (x : X) (y : Y) : ℝ :=
  if E x y then B else 0

def rowOn (F : X → Y → ℝ) (T : Finset Y) (x : X) :=
  (∑ y ∈ T, F x y) / (T.card : ℝ)

omit [Fintype X] in
theorem weight_box (E : X → Y → Prop) (B : ℝ) (xs : Fin r → X) (g : Y → ℝ) :
    weightedExpect uniformWeight (fun y => g y * ∏ i, normalized E B (xs i) y) =
      B^r / (Fintype.card Y : ℝ) * ∑ y ∈ box E xs, g y := by
  unfold weightedExpect box normalized
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only
  rw [Finset.prod_ite_zero (p:=fun i => E (xs i) y) (f:=fun _ => B)]
  simp only [Finset.mem_univ,forall_const,Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, uniformWeight]
  split <;> ring

omit [Fintype X] in
theorem common_box (E : X → Y → Prop) (B : ℝ) (xs : Fin r → X) :
    common (normalized E B) xs = B^r / (Fintype.card Y : ℝ) * ((box E xs).card:ℝ) := by
  simpa [common] using weight_box E B xs (fun _ => 1)

theorem grid_to_set [Nonempty X] [Nonempty Y]
    (E : X → Y → Prop) {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    (hgrid : (1+L)^R < uniformGridRawMoment R s (normalized E B)) :
    ∃ r < R, ∃ xs : Fin r → X,
      (Fintype.card Y:ℝ) ≤ B^(r+1) * ((box E xs).card:ℝ) ∧
      L < weightedExpect uniformWeight (fun x => (rowOn (normalized E B) (box E xs) x)^s) := by
  have hF (x : X) (y : Y) : 0 ≤ normalized E B x y ∧ normalized E B x y ≤ B := by
    unfold normalized; split <;> simp [hB.le]
  obtain ⟨r,hr,xs,hsize,hm⟩ := high_prefix _ hB hL hF hgrid
  have hy : (0:ℝ) < Fintype.card Y := by positivity
  have hc : 0 < B^r / (Fintype.card Y : ℝ) := by positivity
  refine ⟨r,hr,xs,?_,?_⟩
  · rw [common_box] at hsize
    rw [pow_succ]
    field_simp at hsize
    nlinarith only [hsize]
  · have he (x : X) :
        common (normalized E B) (Fin.cons (α:=fun _ => X) x xs) / common (normalized E B) xs =
        rowOn (normalized E B) (box E xs) x := by
      rw [cons_common,common_box,weight_box]
      exact mul_div_mul_left _ _ hc.ne'
    simp_rw [he] at hm
    exact hm

#print axioms grid_to_set

#print axioms high_prefix
end
end Erdos787Analytic.Sub436Prefix435
