import Erdos787Analytic.Sub427Drop425

/- Synchronize the bad-deletion events under the uniform (r+1)-clique
   law. A single witness works at all positions at once. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425 Erdos787Analytic.Sub427Drop425
open Erdos787Analytic.Sub31ZModConfig Erdos787Analytic.Sub38ExtensionEnergy
open Classical

namespace Erdos787Analytic.Sub428Delete425
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {r k d : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {f : ℤ → ZMod N}

def del (x : Fin (r+1) → ZMod N) (i : Fin (r+1)) : Fin r → ZMod N :=
  fun l => x (i.succAbove l)

def Q (S : Finset (ZMod N)) (r : ℕ) := goodTuples (midpointGoodPred S) r

theorem mem_extension {x : Fin (r+1) → ZMod N} (hx : x ∈ Q S (r+1)) (i : Fin (r+1)) :
    x i ∈ extSet38 S r (del x i) := by
  obtain ⟨hs,hp⟩ := mem_goodTuples_midpointGoodPred hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs _,fun a => ?_⟩
  unfold del
  rcases lt_or_gt_of_ne (i.succAbove_ne a) with h|h
  · exact hp _ _ h
  · rw [add_comm]; exact hp _ _ h

theorem delete_count (A : Finset (Fin r → ZMod N)) (i : Fin (r+1)) :
    (((Q S (r+1)).filter (fun x => del x i ∈ A)).card:ℝ) ≤
    ∑ y ∈ A, e S y := by
  let W := A.sigma (fun y => extSet38 S r y)
  let code := fun x : Fin (r+1) → ZMod N => (⟨del x i,x i⟩ : Σ _ : Fin r → ZMod N, ZMod N)
  have hc : ((Q S (r+1)).filter (fun x => del x i ∈ A)).card ≤ W.card := by
    refine Finset.card_le_card_of_injOn code ?_ ?_
    · intro x hx
      obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sigma.mpr ⟨ha,mem_extension hx i⟩
    · intro x _ y _ hxy
      have hh : del x i = del y i := congrArg Sigma.fst hxy
      have hi : x i = y i := congrArg (fun w : Σ _ : Fin r → ZMod N, ZMod N => w.2) hxy
      funext a
      by_cases h : a = i
      · rwa [h]
      · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
        exact congrFun hh b
  have hh : (W.card:ℝ) = ∑ y ∈ A, e S y := by
    unfold W e
    rw [Finset.card_sigma, Nat.cast_sum]
  rw [← hh]
  exact_mod_cast hc

def thin (S : Finset (ZMod N)) (r : ℕ) (u : ℝ) :=
  (Q S r).filter (fun y => e S y < u * mu S r)

theorem thin_mass (hs : 0 < S.card) (r : ℕ) {u : ℝ} (hn : 0 ≤ u) :
    (∑ y ∈ thin S r u, e S y) ≤ u * q S (r+1) := by
  have hu : ∀ y ∈ thin S r u, e S y ≤ u * mu S r :=
    fun y hy => (Finset.mem_filter.mp hy).2.le
  calc
      _ ≤ ∑ _y ∈ thin S r u, u * mu S r := Finset.sum_le_sum hu
      _ ≤ ∑ _y ∈ Q S r, u * mu S r := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => mul_nonneg hn (mu_pos hs _).le)
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        change q S r * (u * mu S r) = _
        rw [mul_left_comm, mu, mul_div_cancel₀ _ (q_pos hs r).ne']

def big (S : Finset (ZMod N)) (r : ℕ) (v : ℝ) :=
  (Q S (r+1)).filter (fun x => v * mu S r ≤ e S x)

theorem big_count (hs : 0 < S.card) {v u : ℝ} (hv : 0 < v)
    (hd : mu S (r+1) < u * v * mu S r) :
    ((big S r v).card:ℝ) < u * q S (r+1) := by
  refine lt_of_mul_lt_mul_right ?_ (mul_pos hv (mu_pos hs r)).le
  rw [mu, div_lt_iff₀ (q_pos hs _)] at hd
  calc
    _ = ∑ _x ∈ big S r v, v * mu S r := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ big S r v, e S x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ Q S (r+1), e S x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ => by unfold e; positivity)
    _ = q S (r+2) := sum_e S (r+1)
    _ < _ := by linarith only [hd]

def invalid (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) (u : ℝ) :=
  thin S r u ∪ rich k S r

theorem invalid_mass (hs : 0 < S.card) {u : ℝ} (hu : 0 ≤ u)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r) :
    (∑ y ∈ invalid k S r u, e S y) ≤ (u + δ k S) * q S (r+1) := by
  have h : (∑ y ∈ thin S r u ∪ rich k S r, e S y) + (∑ y ∈ thin S r u ∩ rich k S r, e S y) = (∑ y ∈ thin S r u, e S y) + (∑ y ∈ rich k S r, e S y) := Finset.sum_union_inter
  have hnn : 0 ≤ ∑ y ∈ thin S r u ∩ rich k S r, e S y :=
    Finset.sum_nonneg fun _ _ => by unfold e; positivity
  unfold invalid
  linarith only [h,hnn,small_rich_mass hs hd,thin_mass hs r hu]

theorem small_delta
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) :
    (1+2*(k:ℝ)) * δ k (X''.image f) ≤ 1/2 := by
  have hk : (256:ℝ) ≤ k :=
    le_trans (by norm_num) (Sub215FourierPair.hk88_of_threshold215 ht.1).1
  have hh := (budget_floor ht).2
  let B := budget k (X''.image f)
  have hlo : (k:ℝ) ≤ B := hh
  have he : (k:ℝ) / 6 ≤ Real.exp (B / 6) := by
    linarith [Real.add_one_le_exp (B / 6)]
  have he' : (k:ℝ)^2 / 36 ≤ Real.exp (B / 3) := by
    rw [show B/3 = B/6 + B/6 by ring,Real.exp_add]
    linarith only [pow_le_pow_left₀ (by positivity) he 2]
  unfold δ
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  change 1 + 2 * (k:ℝ) ≤ 1/2 * Real.exp (B/3)
  nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-256) (Nat.cast_nonneg (α:=ℝ) k)]

def allBad (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :=
  Finset.univ.biUnion (fun i : Fin (r+1) =>
    (Q S (r+1)).filter (fun x => del x i ∈ invalid k S r (δ k S)))

theorem bad_count (hs : 0 < S.card)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r) :
    ((allBad k S r).card:ℝ) ≤ ((r:ℝ)+1) * (2 * δ k S * q S (r+1)) := by
  let W := fun i : Fin (r+1) =>
    (Q S (r+1)).filter (fun x => del x i ∈ invalid k S r (δ k S))
  have hcard : (allBad k S r).card ≤ ∑ i, (W i).card := Finset.card_biUnion_le
  have hbound := invalid_mass hs (u := δ k S) (Real.exp_pos _).le hd
  rw [← two_mul] at hbound
  calc
    _ ≤ ((∑ i, (W i).card : ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _i : Fin (r+1), 2 * δ k S * q S (r+1) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => (delete_count _ i).trans hbound
    _ = _ := by simp [Finset.sum_const]

/-- At the drop there is a clique whose every single-coordinate deletion
    has a large but internally very sparse common neighbourhood. -/
theorem simultaneous (hs : 0 < S.card)
    (hsmall : (1+2*(k:ℝ)) * δ k S ≤ 1/2) (hr : r+1 < k)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r) :
    ∃ x ∈ Q S (r+1), e S x < δ k S ^ 2 * mu S r ∧
      ∀ i : Fin (r+1), δ k S * mu S r ≤ e S (del x i) ∧
        p S (del x i) < δ k S * e S (del x i)^2 := by
  have hb := bad_count hs hd
  have hδ : 0 < δ k S := Real.exp_pos _
  have hq := q_pos hs (r+1)
  have hd' : mu S (r+1) < δ k S * (δ k S ^ 2) * mu S r := by
    rw [show δ k S * (δ k S ^ 2) = Real.exp (-budget k S) by rw [← δ_cube]; ring]
    exact hd
  have hb' := big_count hs (by positivity : 0 < δ k S ^ 2) hd'
  have hr' : (r:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hr.le
  have hsmall' : (1+2*((r:ℝ)+1)) * δ k S ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans hsmall
  let A := big S r (δ k S ^ 2) ∪ allBad k S r
  have hU : (A.card:ℝ) < q S (r+1) := by
    have hu : (A.card:ℝ) ≤ ((big S r (δ k S ^ 2)).card:ℝ) + ((allBad k S r).card:ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith only [hu,hb,hb',mul_le_mul_of_nonneg_right hsmall' hq.le,hq]
  have hns : ¬ Q S (r+1) ⊆ A := by
    intro h
    apply (not_le.mpr hU)
    unfold q
    exact_mod_cast Finset.card_le_card h
  obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp hns
  refine ⟨x,hx,?_,?_⟩
  · exact lt_of_not_ge fun h => hxa (Finset.mem_union.mpr
      (Or.inl (Finset.mem_filter.mpr ⟨hx,h⟩)))
  · intro i
    have hy := delete_good hx i
    have hn : del x i ∉ invalid k S r (δ k S) := by
      intro hi
      apply hxa
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩))
    exact ⟨le_of_not_gt (fun h => hn (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hy,h⟩)))),
      lt_of_not_ge (fun h => hn (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hy,h⟩))))⟩

theorem allbut {x : Fin (r+1) → ZMod N} {i : Fin (r+1)} {a : ZMod N} :
    a ∈ extSet38 S r (del x i) ↔ a ∈ S ∧ ∀ j, j ≠ i → ∃ z ∈ S, x j + a = z + z := by
  constructor
  · intro h
    obtain ⟨_,ha,hp⟩ := Finset.mem_filter.mp h
    refine ⟨ha,fun j hj => ?_⟩
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact hp l
  · rintro ⟨ha,hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,fun l => hp _ (i.succAbove_ne l)⟩

theorem common (S : Finset (ZMod N)) (x : Fin (r+1) → ZMod N)
    (i j : Fin (r+1)) (hij : i ≠ j) :
    extSet38 S r (del x i) ∩ extSet38 S r (del x j) = extSet38 S (r+1) x := by
  ext a
  rw [Finset.mem_inter,allbut,allbut]
  constructor
  · rintro ⟨⟨ha,hi⟩,_,hj⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,fun l => ?_⟩
    by_cases h : l = i
    · exact hj l (h.symm ▸ hij)
    · exact hi l h
  · intro h
    obtain ⟨_,ha,hp⟩ := Finset.mem_filter.mp h
    exact ⟨⟨ha,fun l _ => hp l⟩,ha,fun l _ => hp l⟩

theorem injective_of_gap {x : Fin (r+1) → ZMod N}
    (hgap : ∀ i : Fin (r+1), e S x < e S (del x i)) : Function.Injective x := by
  intro i j hx
  by_contra hij
  have hh : extSet38 S r (del x i) ⊆ extSet38 S (r+1) x := by
    intro a ha
    obtain ⟨ha,hp⟩ := allbut.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,fun l => ?_⟩
    by_cases h : l = i
    · rw [h,hx]; exact hp j (Ne.symm hij)
    · exact hp l h
  apply (not_le.mpr (hgap i))
  unfold e
  exact_mod_cast Finset.card_le_card hh

theorem sqrt_size {C : ℝ} (hs : 0 < S.card) (hB : 0 ≤ budget k S)
    (hc : Critical C k S r) :
    Real.sqrt (S.card:ℝ) ≤ δ k S * mu S r := by
  obtain ⟨hr,_,hlo,_⟩ := hc
  have hr' : (r:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hr.le
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn : (0:ℝ) < S.card := by exact_mod_cast hs
  have he : (k:ℝ) * budget k S = Real.log (S.card:ℝ)/2 := by
    unfold budget
    field_simp
  have hh : (Real.log (S.card:ℝ))/2 ≤ -(budget k S / 3) + -((r:ℝ)*budget k S) +
      Real.log (S.card:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hr' hB,he,hB]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlo (show 0 ≤ δ k S from (Real.exp_pos _).le))
  have hsqrt : Real.sqrt (S.card:ℝ) = Real.exp (Real.log (S.card:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn]
    congr 1; ring
  rw [hsqrt]
  have h := Real.exp_le_exp.mpr hh
  rw [Real.exp_add,Real.exp_add,Real.exp_log hn,mul_assoc] at h
  exact h

def Pattern (k : ℕ) (S : Finset (ZMod N)) (x : Fin (r+1) → ZMod N) : Prop :=
  x ∈ Q S (r+1) ∧ Function.Injective x ∧
  ∀ i : Fin (r+1), Real.sqrt (S.card:ℝ) ≤ e S (del x i) ∧
    p S (del x i) < δ k S * e S (del x i)^2 ∧ e S x < δ k S * e S (del x i)

theorem pattern_of {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) r)
    {x : Fin (r+1) → ZMod N} (hx : x ∈ Q (X''.image f) (r+1))
    (hx0 : e (X''.image f) x < δ k (X''.image f) ^ 2 * mu (X''.image f) r)
    (hx1 : ∀ i : Fin (r+1), δ k (X''.image f) * mu (X''.image f) r ≤ e (X''.image f) (del x i) ∧
        p (X''.image f) (del x i) < δ k (X''.image f) * e (X''.image f) (del x i)^2) :
    Pattern k (X''.image f) x := by
  let S := X''.image f
  have hs := Sub414WeightedRge2.prod_S_pos413 ht
  have hsm := small_delta ht
  have hδ : 0 < δ k S := Real.exp_pos _
  have hδ1 : δ k S ≤ 1 := by
    have hm : 0 ≤ 2*(k:ℝ) * δ k S := by positivity
    change (1+2*(k:ℝ)) * δ k S ≤ 1/2 at hsm
    linarith only [hm,hsm]
  have hgap : ∀ i, e S x < δ k S * e S (del x i) := by
    intro i
    have hb : e S x < δ k S ^ 2 * mu S r := hx0
    rw [sq,mul_assoc] at hb
    exact hb.trans_le (mul_le_mul_of_nonneg_left (hx1 i).1 hδ.le)
  have hi := injective_of_gap (S := S) (x := x)
    (fun i => (hgap i).trans_le (mul_le_of_le_one_left (by unfold e; positivity) hδ1))
  have hB := (Nat.cast_nonneg (α:=ℝ) k).trans (budget_floor ht).2
  exact ⟨hx,hi,fun i =>
    ⟨(sqrt_size hs hB hc).trans (hx1 i).1,(hx1 i).2,hgap i⟩⟩

theorem pattern_exists {C : ℝ} (hC : 0 ≤ C)
    (hKM : Sub302KmAssembly.KMInput230le265 C)
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) :
    ∃ r : ℕ, Critical C k (X''.image f) r ∧
      ∃ x : Fin (r+1) → ZMod N, Pattern k (X''.image f) x := by
  obtain ⟨r,hc,hd,_⟩ := critical_exists hC hKM ht
  have hs := Sub414WeightedRge2.prod_S_pos413 ht
  have hsm := small_delta ht
  obtain ⟨x,hx,hx0,hx1⟩ := simultaneous hs hsm hc.1 hd
  exact ⟨r,hc,x,pattern_of ht hc hx hx0 hx1⟩

def exceptions (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :=
  (Q S (r+1)).filter (fun x => ¬Pattern k S x)

theorem prevalence {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) r)
    (hd : mu (X''.image f) (r+1) < Real.exp (-budget k (X''.image f)) * mu (X''.image f) r) :
    ((exceptions k (X''.image f) r).card:ℝ) <
      (1+2*((r:ℝ)+1)) * δ k (X''.image f) * q (X''.image f) (r+1) := by
  let S := X''.image f
  have hs := Sub414WeightedRge2.prod_S_pos413 ht
  have hδ : 0 < δ k S := Real.exp_pos _
  have hb := bad_count hs hd
  have hd' : mu S (r+1) < δ k S * (δ k S ^ 2) * mu S r := by
    rw [show δ k S * (δ k S ^ 2) = Real.exp (-budget k S) by rw [← δ_cube]; ring]
    exact hd
  have hb' := big_count hs (by positivity : 0 < δ k S ^ 2) hd'
  have hsub : exceptions k S r ⊆ big S r (δ k S ^ 2) ∪ allBad k S r := by
    intro x hx
    obtain ⟨hx,hnot⟩ := Finset.mem_filter.mp hx
    by_contra hn
    apply hnot
    refine pattern_of ht hc hx ?_ ?_
    · exact lt_of_not_ge (fun h => hn (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hx,h⟩))))
    intro i
    have hy := delete_good hx i
    have hni : del x i ∉ invalid k S r (δ k S) := by
      intro hi
      apply hn
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩))
    exact ⟨le_of_not_gt (fun h => hni (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hy,h⟩)))),
      lt_of_not_ge (fun h => hni (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hy,h⟩))))⟩
  have hu : ((exceptions k S r).card:ℝ) ≤
      ((big S r (δ k S ^ 2)).card:ℝ) + ((allBad k S r).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change ((allBad k S r).card:ℝ) ≤ ((r:ℝ)+1) * (2 * δ k S * q S (r+1)) at hb
  change ((exceptions k S r).card:ℝ) < (1+2*((r:ℝ)+1)) * δ k S * q S (r+1)
  linarith only [hu,hb,hb']

/-- OPEN target. Any one of the ways of escaping Pattern counts here. -/
def Escape (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f →
    ∀ r : ℕ, Critical C k (X''.image f) r →
      let S := X''.image f
      (1+2*((r:ℝ)+1)) * δ k S * q S (r+1) ≤ ((exceptions k S r).card:ℝ)

theorem rescue_of_escape {C : ℝ} (hh : Escape C k) : Rescue C k := by
  intro N _ X Y Y0 Xp X'' d f ht r hc
  left
  exact le_of_not_gt fun hd => (not_le.mpr (prevalence ht hc hd)) (hh ht r hc)

#print axioms common
#print axioms pattern_exists
#print axioms prevalence
#print axioms rescue_of_escape
end
end Erdos787Analytic.Sub428Delete425
