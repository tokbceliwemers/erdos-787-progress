import Erdos787Analytic.Sub428Delete425

/- Rooted clique counts: at a mean drop, almost every ordered clique has
   the same sharp drop over every proper face, simultaneously. This is
   a necessary condition, not an unconditional exclusion of the drop. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425
open Erdos787Analytic.Sub427Drop425 Erdos787Analytic.Sub428Delete425
open Classical

namespace Erdos787Analytic.Sub431Faces429
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {r k d : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {f : ℤ → ZMod N}

/-- For any observation of a tuple, the number of tuples having value y. -/
def F {ι α : Type} [DecidableEq α] (T : Finset ι) (π : ι → α) (y : α) : ℝ :=
  ((T.filter fun x => π x = y).card : ℝ)

theorem sum_F {ι α : Type} [DecidableEq α] [Fintype α] (T : Finset ι) (π : ι → α) :
    ∑ y, F T π y = (T.card : ℝ) := by
  simpa [F] using Finset.sum_fiberwise T π (fun _ => (1:ℝ))

theorem sum_bad {ι α : Type} [DecidableEq α] [Fintype α] (T : Finset ι) (π : ι → α)
    (P : α → Prop) [DecidablePred P] :
    ((T.filter fun x => ¬ P (π x)).card:ℝ) =
      ∑ y, if P y then 0 else F T π y := by
  rw [← sum_F (T.filter fun x => ¬ P (π x)) π]
  apply Finset.sum_congr rfl
  intro y _
  unfold F
  rw [Finset.filter_filter]
  by_cases h : P y
  · rw [ite_eq_left h]
    have hn : (T.filter fun x => ¬P (π x) ∧ π x = y) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun hx => hx.2.1 (hx.2.2.symm ▸ h)
    rw [hn]; simp
  · rw [ite_eq_right h]
    congr 2
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun hx => ⟨hx.1,hx.2.2⟩
    · exact fun hx => ⟨hx.1,fun hp => h (hx.2 ▸ hp),hx.2⟩

/-- A and D are the masses one level below and above the middle mass B.
No division by a potentially empty fibre. -/
def Gap (u v A B D : ℝ) : Prop := u * A ≤ B ∧ D < v * B

/-- No independence or symmetry assumed: even the three observation maps
    can be different. The application below restricts to the same face. -/
theorem one_face {α : Type} [DecidableEq α] [Fintype α]
    (a : (Fin r → ZMod N) → α) (b : (Fin (r+1) → ZMod N) → α)
    (c : (Fin (r+2) → ZMod N) → α)
    (hs : 0 < S.card)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r) :
    (((Q S (r+1)).filter fun x =>
       ¬ Gap (δ k S * mu S r) (δ k S ^ 2 * mu S r)
         (F (Q S r) a (b x)) (F (Q S (r+1)) b (b x)) (F (Q S (r+2)) c (b x))).card:ℝ)
       < 2 * δ k S * q S (r+1) := by
  let u := δ k S * mu S r
  let v := δ k S ^ 2 * mu S r
  let A := F (Q S r) a
  let B := F (Q S (r+1)) b
  let D := F (Q S (r+2)) c
  let P := fun y => Gap u v (A y) (B y) (D y)
  have hδ : 0 < δ k S := Real.exp_pos _
  have hu : 0 < u := mul_pos hδ (mu_pos hs _)
  have hv : 0 < v := mul_pos (pow_pos hδ 2) (mu_pos hs _)
  have hA : ∑ y, A y = q S r := sum_F _ _
  have hD : ∑ y, D y = q S (r+2) := sum_F _ _
  have hU : u * q S r = δ k S * q S (r+1) := by
    unfold u mu
    rw [mul_assoc,div_mul_cancel₀ _ (q_pos hs r).ne']
  have hV : q S (r+2) < v * (δ k S * q S (r+1)) := by
    have hd' : mu S (r+1) < v * δ k S := by
      rw [← δ_cube] at hd
      unfold v
      convert hd using 1
      ring
    rw [mu, div_lt_iff₀ (q_pos hs _)] at hd'
    rwa [← mul_assoc]
  change ((Finset.filter (fun x => ¬P (b x)) (Q S (r+1))).card:ℝ) < _
  rw [sum_bad (Q S (r+1)) b P]
  apply lt_of_mul_lt_mul_left _ hv.le
  calc
    _ ≤ ∑ y, (v * (u * A y) + D y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      have h1 : 0 ≤ v * (u * A y) := by unfold A F; positivity
      have h2 : 0 ≤ D y := by unfold D F; positivity
      by_cases hp : P y
      · rw [ite_eq_left hp,mul_zero]; exact add_nonneg h1 h2
      · rw [ite_eq_right hp]
        change v * B y ≤ _
        by_cases ht : u * A y ≤ B y
        · exact le_add_of_nonneg_of_le h1 (le_of_not_gt fun h => hp ⟨ht,h⟩)
        · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
            (le_of_not_ge ht) hv.le) h2
    _ = v * (u * q S r) + q S (r+2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hA,hD]
    _ < _ := by rw [hU]; linarith only [hV]

/-- I indexes retained coordinates, not deleted coordinates. -/
abbrev Proper (r : ℕ) := {I : Finset (Fin (r+1)) // I.card ≤ r}

def keep (I : Proper r) (x : Fin (r+1) → ZMod N) : Fin I.val.card → ZMod N :=
  fun i => x (I.val.orderEmbOfFin rfl i)

def lower (I : Proper r) (x : Fin r → ZMod N) : Fin I.val.card → ZMod N :=
  fun i => x (Fin.castLE I.property i)

def upper (I : Proper r) (x : Fin (r+2) → ZMod N) : Fin I.val.card → ZMod N :=
  fun i => x (Fin.castLE (I.property.trans (Nat.le_add_right r 2)) i)

def FaceGap (k : ℕ) (S : Finset (ZMod N)) (I : Proper r) (x : Fin (r+1) → ZMod N) :=
  Gap (δ k S * mu S r) (δ k S ^ 2 * mu S r)
    (F (Q S r) (lower I) (keep I x)) (F (Q S (r+1)) (keep I) (keep I x))
    (F (Q S (r+2)) (upper I) (keep I x))

theorem face_ratio (I : Proper r) {x : Fin (r+1) → ZMod N}
    (hs : 0 < S.card) (hg : FaceGap k S I x) :
    F (Q S r) (lower I) (keep I x) * F (Q S (r+2)) (upper I) (keep I x) <
      δ k S * F (Q S (r+1)) (keep I) (keep I x) ^ 2 := by
  let A := F (Q S r) (lower I) (keep I x)
  let B := F (Q S (r+1)) (keep I) (keep I x)
  let D := F (Q S (r+2)) (upper I) (keep I x)
  change A * D < δ k S * B^2
  obtain ⟨hl,hh⟩ := hg
  have hδ : 0 < δ k S := Real.exp_pos _
  have hm := mu_pos hs r
  have hB : 0 < B := by
    by_contra! h
    have hu := mul_nonpos_of_nonneg_of_nonpos (mul_pos (pow_pos hδ 2) hm).le h
    exact (not_lt_of_ge (show 0 ≤ D by unfold D F; positivity)) (hh.trans_le hu)
  rcases (show 0 ≤ A by unfold A F; positivity).eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  calc
    _ < A * (δ k S ^ 2 * mu S r * B) := mul_lt_mul_of_pos_left hh h
    _ = (δ k S * mu S r * A) * (δ k S * B) := by ring
    _ ≤ B * (δ k S * B) := mul_le_mul_of_nonneg_right hl (mul_pos hδ hB).le
    _ = _ := by ring

def failures (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :=
  Finset.univ.biUnion (fun I : Proper r =>
    (Q S (r+1)).filter (fun x => ¬FaceGap k S I x))

theorem all_faces (hs : 0 < S.card)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r) :
    ((failures k S r).card:ℝ) ≤
      2^(r+1) * (2 * δ k S * q S (r+1)) := by
  let T := fun I : Proper r => (Q S (r+1)).filter (fun x => ¬FaceGap k S I x)
  have hc : (failures k S r).card ≤ ∑ I : Proper r, (T I).card :=
    Finset.card_biUnion_le
  have hn : Fintype.card (Proper r) ≤ 2^(r+1) := by
    have h := Fintype.card_le_of_injective (fun I : Proper r => I.val)
      (fun _ _ h => Subtype.ext h)
    simpa only [Fintype.card_finset, Fintype.card_fin] using h
  have hδ : 0 < δ k S := Real.exp_pos _
  calc
    _ ≤ ∑ I : Proper r, ((T I).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _ : Proper r, 2 * δ k S * q S (r+1) := by
      exact Finset.sum_le_sum (fun I _ => (one_face (lower I) (keep I) (upper I) hs hd).le)
    _ = (Fintype.card (Proper r):ℝ) * (2 * δ k S * q S (r+1)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
       (mul_nonneg (by positivity) (qnn S _))

theorem combined_budget
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hr : r+1 < k) :
    (1+2*((r:ℝ)+1) + 2^(r+1)*2) * δ k (X''.image f) ≤ 1/2 := by
  let S := X''.image f
  have hk : (16:ℝ) ≤ k :=
    le_trans (by norm_num) (Sub215FourierPair.hk88_of_threshold215 ht.1).1
  have h11 : (24576:ℝ) ≤ (k:ℝ)^11 :=
    le_trans (by norm_num : (24576:ℝ) ≤ (16:ℝ)^11)
      (pow_le_pow_left₀ (by norm_num) hk _)
  have hscale : 8 + (k:ℝ) ≤ budget k S / 3 := by
    have hm : 24576 * (k:ℝ) ≤ (k:ℝ)^12 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right h11 (Nat.cast_nonneg _)
    have hb : (k:ℝ)^12 / 4096 ≤ budget k S := (budget_floor ht).1
    linarith only [hm,hb,hk]
  have hpow : (2:ℝ)^(r+1) ≤ Real.exp k := by
    calc
      _ ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hr.le
      _ ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) k
      _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
  have he : 8 * Real.exp k ≤ Real.exp (budget k S / 3) := by
    apply le_trans _ (Real.exp_le_exp.mpr hscale)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 8]) (Real.exp_pos _).le
  have hr' : (r:ℝ)+1 ≤ k := by exact_mod_cast hr.le
  change _ * Real.exp (-(budget k S / 3)) ≤ _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hpow,he,hr',Real.add_one_le_exp k]

def joint (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :=
  Q S (r+1) \ (exceptions k S r ∪ failures k S r)

theorem mem_joint {x : Fin (r+1) → ZMod N} (hx : x ∈ joint k S r) :
    Pattern k S x ∧ ∀ I : Proper r, FaceGap k S I x := by
  obtain ⟨hQ,hn⟩ := Finset.mem_sdiff.mp hx
  constructor
  · by_contra hp
    exact hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hQ,hp⟩)))
  · intro I
    by_contra hg
    exact hn (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨I,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hQ,hg⟩⟩)))

theorem joint_majority {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) r)
    (hd : mu (X''.image f) (r+1) < Real.exp (-budget k (X''.image f)) * mu (X''.image f) r) :
    q (X''.image f) (r+1) / 2 < ((joint k (X''.image f) r).card:ℝ) := by
  let S := X''.image f
  let D := exceptions k S r ∪ failures k S r
  have hs : 0 < S.card := Sub414WeightedRge2.prod_S_pos413 ht
  have hb : (D.card:ℝ) < q S (r+1) / 2 := by
    have hu : (D.card:ℝ) ≤ ((exceptions k S r).card:ℝ) + ((failures k S r).card:ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h1 := add_lt_add_of_lt_of_le (prevalence ht hc hd) (all_faces hs hd)
    apply lt_of_lt_of_le (hu.trans_lt h1)
    have h2 := mul_le_mul_of_nonneg_right (combined_budget ht hc.1) (qnn S (r+1))
    change _ ≤ (1/2:ℝ) * q S (r+1) at h2
    unfold S at *
    linarith only [h2]
  have htotal : ((joint k S r).card:ℝ) + (((Q S (r+1)) ∩ D).card:ℝ) = q S (r+1) := by
    change ((((Q S (r+1)) \ D).card:ℝ) + (((Q S (r+1)) ∩ D).card:ℝ)) =
      ((Q S (r+1)).card:ℝ)
    exact_mod_cast Finset.card_sdiff_add_card_inter _ _
  have hle : (((Q S (r+1)) ∩ D).card:ℝ) ≤ (D.card:ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  change q S (r+1) / 2 < ((joint k S r).card:ℝ)
  linarith only [hle,hb,htotal]

#print axioms all_faces
#print axioms face_ratio
#print axioms mem_joint
#print axioms joint_majority

/-- Sharp one-face test, with no union bound. It suffices to find *one*
    face shape and a family W of roots with at least delta of the middle
    mass and delta of the local relative closure density on each root. -/
theorem light_roots {α : Type} [DecidableEq α] [Fintype α]
    (a : (Fin r → ZMod N) → α) (b : (Fin (r+1) → ZMod N) → α)
    (c : (Fin (r+2) → ZMod N) → α) (W : Finset α)
    (hs : 0 < S.card)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r)
    (hw : ∀ y ∈ W, δ k S * F (Q S (r+1)) b y ^ 2 ≤
        F (Q S r) a y * F (Q S (r+2)) c y) :
    (∑ y ∈ W, F (Q S (r+1)) b y) < δ k S * q S (r+1) := by
  let A := F (Q S r) a
  let B := F (Q S (r+1)) b
  let D := F (Q S (r+2)) c
  have ha (y : α) : 0 ≤ A y := by unfold A F; positivity
  have hb (y : α) : 0 ≤ B y := by unfold B F; positivity
  have hc (y : α) : 0 ≤ D y := by unfold D F; positivity
  have hδ : 0 < δ k S := Real.exp_pos _
  have hmid : Real.sqrt (δ k S) * (∑ y ∈ W, B y) ≤
      ∑ y ∈ W, Real.sqrt (A y) * Real.sqrt (D y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    rw [← Real.sqrt_mul (ha _), ← Real.sqrt_sq (hb y), ← Real.sqrt_mul hδ.le]
    exact Real.sqrt_le_sqrt (hw y hy)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun y => Real.sqrt (A y))
    (fun y => Real.sqrt (D y))
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hc _)] at hcs
  have hA : (∑ y ∈ W, A y) ≤ q S r := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
      (fun y _ _ => ha y)).trans_eq (sum_F _ _)
  have hD : (∑ y ∈ W, D y) ≤ q S (r+2) := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
      (fun y _ _ => hc y)).trans_eq (sum_F _ _)
  have hB : 0 ≤ ∑ y ∈ W, B y := Finset.sum_nonneg fun y _ => hb y
  by_contra! h
  apply (not_le.mpr hd)
  apply mu_step hs
  calc
    _ = δ k S * (δ k S * q S (r+1))^2 := by rw [← δ_cube]; ring
    _ ≤ δ k S * (∑ y ∈ W, B y)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hδ.le (qnn S _)) h 2) hδ.le
    _ = (Real.sqrt (δ k S) * (∑ y ∈ W, B y))^2 := by
      rw [mul_pow,Real.sq_sqrt hδ.le]
    _ ≤ (∑ y ∈ W, Real.sqrt (A y) * Real.sqrt (D y))^2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hB) hmid 2
    _ ≤ (∑ y ∈ W, A y) * (∑ y ∈ W, D y) := hcs
    _ ≤ q S r * q S (r+2) := mul_le_mul hA hD (Finset.sum_nonneg (fun y _ => hc y)) (qnn S _)
    _ = _ := mul_comm _ _

#print axioms light_roots

end
end Erdos787Analytic.Sub431Faces429
