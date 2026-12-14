import Erdos787Analytic.Sub426Window425
import Erdos787Analytic.Sub227ProducedScale
import Erdos787Analytic.Sub401Endpoint

/- A second, logically independent route. No lower bound on every
   good fibre is required. Repeated coordinates cost k² * q_{k-1},
   not k² * N^(k-1), so use loss in MEAN DEGREES, not total counts. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425
open Erdos787Analytic.Sub31ZModConfig Erdos787Analytic.Sub91SamplerGlue
open Erdos787Analytic.Sub38ExtensionEnergy
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub427Drop425
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {j r k d : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {f : ℤ → ZMod N}

theorem q_pos (hS : 0 < S.card) (j : ℕ) : 0 < q S j := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hS
  have hc : (fun _ : Fin j => x) ∈ goodTuples (midpointGoodPred S) j :=
    mem_goodTuples_midpointGoodPred_of_forall (fun _ => hx) (fun _ _ _ => ⟨x,hx,rfl⟩)
  unfold q
  exact_mod_cast Finset.card_pos.mpr ⟨_,hc⟩

theorem delete_good {x : Fin (j+1) → ZMod N}
    (hx : x ∈ goodTuples (midpointGoodPred S) (j+1)) (i : Fin (j+1)) :
    (fun z : Fin j => x (i.succAbove z)) ∈ goodTuples (midpointGoodPred S) j := by
  obtain ⟨hs,hp⟩ := mem_goodTuples_midpointGoodPred hx
  refine mem_goodTuples_midpointGoodPred_of_forall (fun _ => hs _) ?_
  intro a b _
  rcases lt_trichotomy (i.succAbove a) (i.succAbove b) with h|h|h
  · exact hp _ _ h
  · rw [h]; exact ⟨_, hs _, rfl⟩
  · rw [add_comm]; exact hp _ _ h

theorem collision_relative
    (hn : ∀ x ∈ goodTuples (midpointGoodPred S) (j+1), ¬Function.Injective x) :
    q S (j+1) ≤ ((j:ℝ)+1)^2 * q S j := by
  have hpair : ∀ x : Fin (j+1) → ZMod N, ∃ t : Fin (j+1) × Fin (j+1),
      x ∈ goodTuples (midpointGoodPred S) (j+1) → t.1 ≠ t.2 ∧ x t.1 = x t.2 := by
    intro x
    by_cases h : x ∈ goodTuples (midpointGoodPred S) (j+1)
    · have hnot := hn x h
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨i,l,hx,hne⟩ := hnot
      exact ⟨(i,l),fun _ => ⟨hne,hx⟩⟩
    · exact ⟨(0,0), fun hx => (h hx).elim⟩
  choose t ht using hpair
  let code := fun x : Fin (j+1) → ZMod N =>
    (t x, fun z : Fin j => x ((t x).1.succAbove z))
  have hcard : (goodTuples (midpointGoodPred S) (j+1)).card ≤
      ((Finset.univ : Finset (Fin (j+1) × Fin (j+1))) ×ˢ
        goodTuples (midpointGoodPred S) j).card := by
    apply Finset.card_le_card_of_injOn code
    · exact fun _ hx => Finset.mem_product.mpr ⟨Finset.mem_univ _,delete_good hx _⟩
    intro x hx y hy hc
    have htxy : t x = t y := congrArg Prod.fst hc
    have he : (fun z : Fin j => x ((t x).1.succAbove z)) =
        (fun z : Fin j => y ((t y).1.succAbove z)) := congrArg Prod.snd hc
    have hy' := (ht y hy).2
    rw [← htxy] at he hy'
    have hout : ∀ l : Fin (j+1), l ≠ (t x).1 → x l = y l := by
      intro l hl
      obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hl
      exact congrFun he z
    funext l
    by_cases hh : l = (t x).1
    · rw [hh,(ht x hx).2,hy']
      exact hout _ (ht x hx).1.symm
    · exact hout _ hh
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← sq] at hcard
  unfold q
  exact_mod_cast hcard

theorem q_terminal (ht : Sub209Hp1Prod.ProducedTuple209 (kf := j+1) X Y Y0 Xp X'' d f) :
    q (X''.image f) (j+1) ≤ ((j:ℝ)+1)^2 * q (X''.image f) j := by
  obtain ⟨⟨_,_,_,_,_,hno,_⟩,_,_,havoid,hxp,_,_,_,_,hsub,_,hf,_⟩ := ht
  apply collision_relative
  intro x hx hinj
  obtain ⟨hs,hp⟩ := mem_goodTuples_midpointGoodPred hx
  exact false_of_zmod_pairwise_config_and_no_sumfree
    ((hsub.trans hxp).trans Finset.inter_subset_right)
    ((hsub.trans hxp).trans Finset.inter_subset_left) havoid hf hno hs hinj hp

def wedge (S : Finset (ZMod N)) (r : ℕ) : ℝ :=
  ∑ y ∈ goodTuples (midpointGoodPred S) r, e S y ^ 2

def mu (S : Finset (ZMod N)) (r : ℕ) := q S (r+1) / q S r

theorem cs (S : Finset (ZMod N)) (r : ℕ) :
    q S (r+1) ^ 2 ≤ q S r * wedge S r := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (goodTuples (midpointGoodPred S) r)
    (fun _ => (1:ℝ)) (fun y => e S y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sum_e] at hh
  exact hh

theorem mu_zero (S : Finset (ZMod N)) : mu S 0 = S.card := by
  rw [mu, q_zero, q_one, div_one]

theorem mu_pos (hS : 0 < S.card) (r : ℕ) : 0 < mu S r :=
  div_pos (q_pos hS _) (q_pos hS _)

theorem mu_step (hS : 0 < S.card) {z : ℝ}
    (h : z * q S (r+1) ^ 2 ≤ q S (r+2) * q S r) :
    z * mu S r ≤ mu S (r+1) := by
  rw [mu,mu, ← mul_div_assoc, div_le_div_iff₀ (q_pos hS _) (q_pos hS _)]
  rw [sq, ← mul_assoc] at h
  exact h

theorem mu_step_of_wedge (hS : 0 < S.card) {z : ℝ} (hz : 0 ≤ z)
    (h : z * wedge S r ≤ q S (r+2)) :
    z * mu S r ≤ mu S (r+1) := by
  apply mu_step hS
  calc
    _ ≤ z * (q S r * wedge S r) := mul_le_mul_of_nonneg_left (cs S r) hz
    _ = z * wedge S r * q S r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (qnn S r)

theorem mu_large (_hS : 0 < S.card) (B : ℕ → ℝ)
    (hh : ∀ r < j, Real.exp (-B r) * mu S r ≤ mu S (r+1)) :
    Real.exp (-(∑ r ∈ Finset.range j, B r)) * (S.card:ℝ) ≤ mu S j := by
  induction j with
  | zero => simp [mu_zero]
  | succ j ih =>
    have hp := ih (fun r hr => hh r (Nat.lt_succ_of_lt hr))
    rw [Finset.sum_range_succ, add_comm, neg_add, Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans (hh j (by omega))

def budget (k : ℕ) (S : Finset (ZMod N)) := Real.log (S.card:ℝ) / (2 * (k:ℝ))

theorem budget_floor (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) :
    (k:ℝ)^12 / 4096 ≤ budget k (X''.image f) ∧ (k:ℝ) ≤ budget k (X''.image f) := by
  obtain ⟨hk88,hk2⟩ := Sub215FourierPair.hk88_of_threshold215 ht.1
  have hk : (16:ℝ) ≤ k := le_trans (by norm_num) hk88
  have hk0 : (0:ℝ) < k := by linarith
  have hd := Sub227ProducedScale.log_card_ge_produced227 ht
  have hb : (k:ℝ)^12 / 4096 ≤ budget k (X''.image f) := by
    unfold budget
    rw [le_div_iff₀ (by positivity)]
    linarith only [hd]
  have h11 : (4096:ℝ) ≤ (k:ℝ)^11 :=
    le_trans (by norm_num : (4096:ℝ) ≤ (16:ℝ)^11) (pow_le_pow_left₀ (by norm_num) hk _)
  exact ⟨hb, le_trans (by linarith only [mul_le_mul_of_nonneg_right h11 hk0.le]) hb⟩

theorem terminal_reserve
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := j+1) X Y Y0 Xp X'' d f) :
    ((j:ℝ)+1)^2 < Real.exp (-((j:ℝ) * budget (j+1) (X''.image f))) *
      ((X''.image f).card:ℝ) := by
  have hs : (0:ℝ) < (X''.image f).card := by
    exact_mod_cast Sub414WeightedRge2.prod_S_pos413 ht
  have hk : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hB := (budget_floor ht).2
  push_cast at hB
  have hB' : 0 ≤ budget (j+1) (X''.image f) := by linarith
  have hlog : Real.log ((X''.image f).card:ℝ) =
      2 * ((j:ℝ)+1) * budget (j+1) (X''.image f) := by
    unfold budget
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hs.ne', Real.log_exp]
  push_cast
  have haux := mul_le_mul_of_nonneg_left hB hk.le
  linarith only [hlog, haux, hB', Real.log_le_sub_one_of_pos hk, sq_nonneg (j:ℝ)]

theorem mu_le_N (hS : 0 < S.card) (r : ℕ) : mu S r ≤ N := by
  rw [mu, div_le_iff₀ (q_pos hS _), ← sum_e]
  calc
    _ ≤ ∑ _y ∈ goodTuples (midpointGoodPred S) r, (N:ℝ) := by
      apply Finset.sum_le_sum
      intro y _
      unfold e
      exact_mod_cast (show (extSet38 S r y).card ≤ N by
        simpa only [ZMod.card] using Finset.card_le_univ (extSet38 S r y))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem mu_step_of_mean {C h B : ℝ} (hC : 0 ≤ C)
    (hKM : Sub302KmAssembly.KMInput230le265 C) (ho : Odd N) (hs : 0 < S.card)
    (hm : Mean S r h) (he : h + C * h^12 ≤ B) :
    Real.exp (-B) * mu S r ≤ mu S (r+1) := by
  have hb := bpos N h
  have hl := Lpos C h
  have ht : Real.exp (-B) * mu S r ≤ b N h * L C h / 2 := by
    calc
      _ ≤ Real.exp (-(h+C*h^12)) * (N:ℝ) := mul_le_mul
        (Real.exp_le_exp.mpr (neg_le_neg he)) (mu_le_N hs r)
        (mu_pos hs _).le (Real.exp_pos _).le
      _ = _ := by unfold b L; rw [neg_add,Real.exp_add]; ring
  apply ht.trans
  rw [mu, le_div_iff₀ (q_pos hs _)]
  unfold Mean at hm
  calc
    _ = b N h * L C h * (q S (r+1)/2) := by ring
    _ ≤ b N h * L C h * (q S (r+1) - b N h * q S r) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm]) (by positivity)
    _ ≤ _ := mean_pairs hC hKM ho S r h

/-- If the mean loses a factor exp(B), even *one* admissible mean scale
    would contradict KM. -/
theorem thin_of_drop {C B : ℝ} (hC : 0 ≤ C)
    (hKM : Sub302KmAssembly.KMInput230le265 C) (ho : Odd N) (hs : 0 < S.card)
    (hd : mu S (r+1) < Real.exp (-B) * mu S r) :
    ∀ h : ℝ, h + C*h^12 ≤ B → mu S r < 2 * b N h := by
  intro h he
  by_contra! h'
  rw [mu, le_div_iff₀ (q_pos hs _)] at h'
  exact (not_le.mpr hd) (mu_step_of_mean hC hKM ho hs h' he)

theorem drop_exists (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) :
    ∃ r : ℕ, r+1 < k ∧
      Real.exp (-((r:ℝ) * budget k (X''.image f))) * ((X''.image f).card:ℝ) ≤
        mu (X''.image f) r ∧
      mu (X''.image f) (r+1) < Real.exp (-budget k (X''.image f)) * mu (X''.image f) r := by
  have hs := Sub414WeightedRge2.prod_S_pos413 ht
  have hk := (Sub215FourierPair.hk88_of_threshold215 ht.1).2
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let S := X''.image f
  let B := budget (j+1) S
  have hm : mu S j ≤ ((j:ℝ)+1)^2 := (div_le_iff₀ (q_pos hs _)).mpr (q_terminal ht)
  by_contra! hn
  have hh : ∀ i ≤ j, Real.exp (-((i:ℝ)*B)) * (S.card:ℝ) ≤ mu S i := by
    intro i hi
    induction i with
    | zero => simp [mu_zero]
    | succ i ih =>
      have hp := ih (by omega)
      have hsuc : Real.exp (-B) * mu S i ≤ mu S (i+1) := hn i (by omega) hp
      rw [Nat.cast_succ, show -((i+1:ℝ)*B) = -B + -((i:ℝ)*B) by ring, Real.exp_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans hsuc
  exact (not_le.mpr (terminal_reserve ht)) ((hh j le_rfl).trans hm)

def δ (k : ℕ) (S : Finset (ZMod N)) := Real.exp (-(budget k S / 3))

omit [NeZero N] in
theorem δ_cube (k : ℕ) (S : Finset (ZMod N)) : δ k S ^ 3 = Real.exp (-budget k S) := by
  unfold δ
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast; ring

/-- A prefix carries an e_y-sized block of the (r+1)-cliques.
    The set below contains prefixes with at least δ pair density. -/
def rich (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :=
  (goodTuples (midpointGoodPred S) r).filter (fun y => δ k S * e S y ^ 2 ≤ p S y)

theorem rich_cs (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) :
    δ k S * (∑ y ∈ rich k S r, e S y)^2 ≤ q S r * q S (r+2) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (rich k S r)
    (fun _ => (1:ℝ)) (fun y => e S y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  have hd : 0 < δ k S := Real.exp_pos _
  have hs : rich k S r ⊆ goodTuples (midpointGoodPred S) r := Finset.filter_subset _ _
  have hc : ((rich k S r).card:ℝ) ≤ q S r := by
    unfold q; exact_mod_cast Finset.card_le_card hs
  have hb : δ k S * (∑ y ∈ rich k S r, e S y^2) ≤ q S (r+2) := by
    rw [Finset.mul_sum, ← sum_p]
    calc
      _ ≤ ∑ y ∈ rich k S r, p S y :=
        Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => by unfold p; positivity)
  refine (mul_le_mul_of_nonneg_left hh hd.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul hc hb (by positivity) (qnn S r)

theorem small_rich_mass (hs : 0 < S.card)
    (hd : mu S (r+1) < Real.exp (-budget k S) * mu S r) :
    (∑ y ∈ rich k S r, e S y) < δ k S * q S (r+1) := by
  by_contra! h
  have hδ : 0 < δ k S := Real.exp_pos _
  have hq := qnn S (r+1)
  apply (not_le.mpr hd)
  apply mu_step hs
  calc
    _ = δ k S * (δ k S * q S (r+1))^2 := by rw [← δ_cube]; ring
    _ ≤ δ k S * (∑ y ∈ rich k S r, e S y)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hδ.le
    _ ≤ _ := by rw [mul_comm (q S (r+2))]; exact rich_cs k S r

def Critical (C : ℝ) (k : ℕ) (S : Finset (ZMod N)) (r : ℕ) : Prop :=
  r+1 < k ∧ budget k S < H C k (r+1) ∧
  Real.exp (-((r:ℝ)*budget k S)) * (S.card:ℝ) ≤ mu S r ∧
  ∀ h : ℝ, h + C*h^12 ≤ budget k S → mu S r < 2 * b N h

theorem critical_exists {C : ℝ} (hC : 0 ≤ C)
    (hKM : Sub302KmAssembly.KMInput230le265 C)
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f) :
    ∃ r : ℕ, Critical C k (X''.image f) r ∧
      mu (X''.image f) (r+1) < Real.exp (-budget k (X''.image f)) * mu (X''.image f) r ∧
      q (X''.image f) (r+2) < Real.exp (-budget k (X''.image f)) * wedge (X''.image f) r ∧
      (∑ y ∈ rich k (X''.image f) r, e (X''.image f) y) < δ k (X''.image f) * q (X''.image f) (r+1) := by
  have hs := Sub414WeightedRge2.prod_S_pos413 ht
  have ho : Odd N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ := ht
    exact ha
  obtain ⟨r, hr, hinit, hd⟩ := drop_exists ht
  have hthin := thin_of_drop hC hKM ho hs hd
  refine ⟨r, ⟨hr, ?_, hinit, hthin⟩,hd,?_,small_rich_mass hs hd⟩
  · by_contra! hc
    have hm := mean_all hC hKM ht r
    rw [H,step] at hc
    exact (not_le.mpr hd) (mu_step_of_mean hC hKM ho hs hm (by linarith))
  · exact lt_of_not_ge (fun h => (not_le.mpr hd) (mu_step_of_wedge hs (Real.exp_pos _).le h))

/-- The levels left by this test go to infinity uniformly in the produced
    tuples; no need to run an inside-frequency argument at level one. -/
theorem critical_outside_fixed {C : ℝ} (hC : 0 ≤ C) (R : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {N : ℕ} [NeZero N]
      {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f →
      ∀ r : ℕ, Critical C k (X''.image f) r → R < r := by
  obtain ⟨k₀,h₀⟩ := eventual_budget hC R
  refine ⟨k₀,?_⟩
  intro k hk N _ X Y Y0 Xp X'' d f ht r hc
  by_contra! hle
  exact (not_le.mpr hc.2.1) (((H_mono hC k (Nat.succ_le_succ hle)).trans
    (h₀ k hk)).trans (budget_floor ht).2)

/-- Three sufficient alternatives at each critical r. The last is a
    statement only about the first moment of a subfamily. Still OPEN. -/
def Rescue (C : ℝ) (k : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f →
    ∀ r : ℕ, Critical C k (X''.image f) r →
      let S := X''.image f
      Real.exp (-budget k S) * mu S r ≤ mu S (r+1) ∨
      Real.exp (-budget k S) * wedge S r ≤ q S (r+2) ∨
      δ k S * q S (r+1) ≤ ∑ y ∈ rich k S r, e S y

theorem weighted_of_rescue {C : ℝ} (hC : 0 ≤ C)
    (hKM : Sub302KmAssembly.KMInput230le265 C)
    (hres : Rescue C k) : Sub366Bridge.WeightedAt k := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
  have ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub,hdouble,hXpdiag,hXpne,hthrXp,
     hXsub,hhalf,hf,hNgt,hNle,hNbound,hNodd⟩
  obtain ⟨r,hr,h1,h2,h3⟩ := critical_exists hC hKM ht
  exfalso
  rcases hres ht r hr with hh|hh|hh
  · exact (not_le.mpr h1) hh
  · exact (not_le.mpr h2) hh
  · exact (not_le.mpr h3) hh

open Erdos787Analytic.Sub401Endpoint
theorem endpoint_of_rescue {C : ℝ} (hC : 0 ≤ C)
    (hKM : Sub302KmAssembly.KMInput230le265 C)
    (hres : ∃ W : ℕ, ∀ k ≥ W, Rescue C k) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ)
        ∧ B287 n ≤ ((Sub205Gdef.g787Real n : ℕ) : ℝ) := by
  obtain ⟨W,hw⟩ := hres
  exact g787_and_g787Real_of_KM_and_weighted287 Sub412KMFinal.exists_KMInput412
    ⟨W,fun k hk => weighted_of_rescue hC hKM (hw k hk)⟩

#print axioms collision_relative
#print axioms critical_exists
#print axioms critical_outside_fixed
#print axioms weighted_of_rescue
#print axioms endpoint_of_rescue
end
end Erdos787Analytic.Sub427Drop425
