import Erdos787Analytic.Sub431Faces429
import Erdos787Analytic.Sub428Delete425
import Erdos787Analytic.Sub427Drop425

/- Sub432 anti-W roots for the first `u` retained coordinates.

   Shift notation from Sub431: there `r` is instantiated by `u+1`.
   Thus joint tuples lie in `Q S (u+2)`, so in the assignment's notation
   `t = u+2` and roots have length `t-2 = u` (up to the order-embedding
   identification of `Fin (firstI u).val.card` with that root type).
   The three counts below are exactly Sub431's `F` counts for
   `I = firstI u`: one level below, at, and above the joint level. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425
open Erdos787Analytic.Sub427Drop425 Erdos787Analytic.Sub428Delete425
open Erdos787Analytic.Sub431Faces429
open Classical

namespace Erdos787Analytic.Sub433AntiW
noncomputable section
set_option maxRecDepth 8192
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {k d : ℕ} {X Y Y0 Xp X'' : Finset ℤ} {f : ℤ → ZMod N} {u : ℕ}

/-- The first `u` positions in `Fin (u+2)`, as a `Proper (u+1)` face.
    Retaining these `u = t-2` coordinates deletes the last two. -/
def firstI (u : ℕ) : Proper (u+1) where
  val := Finset.univ.image (Fin.castLE (Nat.le_add_right u 2))
  property := by
    calc (Finset.univ.image (Fin.castLE (Nat.le_add_right u 2))).card
        ≤ (Finset.univ : Finset (Fin u)).card := Finset.card_image_le
      _ = u := by simp
      _ ≤ u + 1 := Nat.le_succ u

theorem firstI_card (u : ℕ) : (firstI u).val.card = u := by
  have hinj : Function.Injective (Fin.castLE (Nat.le_add_right u 2)) := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    simpa [Fin.castLE] using hv
  unfold firstI
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Lower F-count: tuples in `Q_{t-1}` whose first `t-2` retained
    coordinates are `y`. Interpreted as `|V_y|`. -/
def A432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ)
    (y : Fin (firstI u).val.card → ZMod N) : ℝ :=
  F (Q S (u+1)) (lower (firstI u)) y

/-- Middle F-count: tuples in `Q_t` whose first `t-2` retained
    coordinates are `y`. Interpreted as the ordered edge count `P_y`. -/
def B432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ)
    (y : Fin (firstI u).val.card → ZMod N) : ℝ :=
  F (Q S (u+2)) (keep (firstI u)) y

/-- Upper F-count: tuples in `Q_{t+1}` whose first `t-2` retained
    coordinates are `y`. Interpreted as the ordered triangle count `T_y`. -/
def D432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ)
    (y : Fin (firstI u).val.card → ZMod N) : ℝ :=
  F (Q S (u+3)) (upper (firstI u)) y

/-- Anti-W in F-count terms: `A_y D_y < δ B_y²`. -/
def Anti432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ)
    (y : Fin (firstI u).val.card → ZMod N) : Prop :=
  A432 k S u y * D432 k S u y < δ k S * B432 k S u y ^ 2

/-- Rich2 in F-count terms: the negation of anti-W. -/
def Rich432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ)
    (y : Fin (firstI u).val.card → ZMod N) : Prop :=
  ¬ Anti432 k S u y

theorem rich432_iff {y : Fin (firstI u).val.card → ZMod N} :
    Rich432 k S u y ↔
      δ k S * B432 k S u y ^ 2 ≤ A432 k S u y * D432 k S u y := by
  unfold Rich432 Anti432
  exact not_lt

def antiSet432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ) :
    Finset (Fin (firstI u).val.card → ZMod N) :=
  Finset.univ.filter (Anti432 k S u)

def richSet432 (k : ℕ) (S : Finset (ZMod N)) (u : ℕ) :
    Finset (Fin (firstI u).val.card → ZMod N) :=
  Finset.univ.filter (fun y => ¬ Anti432 k S u y)

theorem B432_nonneg (y : Fin (firstI u).val.card → ZMod N) :
    0 ≤ B432 k S u y := by
  unfold B432 F
  positivity

theorem sum_A432 : (∑ y, A432 k S u y) = q S (u+1) := sum_F _ _

theorem sum_B432 : (∑ y, B432 k S u y) = q S (u+2) := sum_F _ _

theorem sum_D432 : (∑ y, D432 k S u y) = q S (u+3) := sum_F _ _

/-- Scalar core of `face_ratio`: a face gap at one root forces the
    anti-W inequality at that root. -/
theorem gap_imp_anti_scalar {δ0 M A B D : ℝ}
    (hδ : 0 < δ0) (hA : 0 < A) (hB : 0 < B)
    (hg : Gap (δ0 * M) (δ0 ^ 2 * M) A B D) :
    A * D < δ0 * B ^ 2 := by
  obtain ⟨hl, hh⟩ := hg
  calc
    A * D < A * (δ0 ^ 2 * M * B) := mul_lt_mul_of_pos_left hh hA
    _ = (δ0 * M * A) * (δ0 * B) := by ring
    _ ≤ B * (δ0 * B) := mul_le_mul_of_nonneg_right hl (mul_pos hδ hB).le
    _ = δ0 * B ^ 2 := by ring

/-- (1) Every joint-derived root is anti-W. Joint tuples in fact satisfy
    `FaceGap` at every proper face by `mem_joint`; specializing to
    `firstI u` and applying Sub431's `face_ratio` gives the claim. -/
theorem antiW432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1))
    {x : Fin (u+2) → ZMod N} (hx : x ∈ joint k (X''.image f) (u+1)) :
    Anti432 k (X''.image f) u (keep (firstI u) x) := by
  have hs : 0 < (X''.image f).card := Sub414WeightedRge2.prod_S_pos413 ht
  have hg := (mem_joint hx).2 (firstI u)
  exact face_ratio (firstI u) hs hg

theorem antiW_subset432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1)) :
    (joint k (X''.image f) (u+1)).image (keep (firstI u)) ⊆
      antiSet432 k (X''.image f) u := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    antiW432 ht hc hd hx⟩

/-- (2) Fibre counting: the `B`-mass over joint-derived roots is at
    least the number of joint tuples. Each joint tuple is one element
    of the `Q_t`-fibre over its own root. -/
theorem mass432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1)) :
    ((joint k (X''.image f) (u+1)).card : ℝ) ≤
      ∑ y ∈ (joint k (X''.image f) (u+1)).image (keep (firstI u)),
        B432 k (X''.image f) u y := by
  have hJsub : joint k (X''.image f) (u+1) ⊆ Q (X''.image f) (u+2) := by
    intro x hx
    exact (mem_joint hx).1.1
  have hmaps : ∀ x ∈ joint k (X''.image f) (u+1),
      keep (firstI u) x ∈
        (joint k (X''.image f) (u+1)).image (keep (firstI u)) :=
    fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  calc
    ((joint k (X''.image f) (u+1)).card : ℝ)
        = ∑ y ∈ (joint k (X''.image f) (u+1)).image (keep (firstI u)),
            (((joint k (X''.image f) (u+1)).filter
              (fun x => keep (firstI u) x = y)).card : ℝ) := by
          rw [hcard]
          exact_mod_cast rfl
    _ ≤ ∑ y ∈ (joint k (X''.image f) (u+1)).image (keep (firstI u)),
          B432 k (X''.image f) u y := by
          apply Finset.sum_le_sum
          intro y _
          have hfib : (joint k (X''.image f) (u+1)).filter
                (fun x => keep (firstI u) x = y) ⊆
              (Q (X''.image f) (u+2)).filter
                (fun x => keep (firstI u) x = y) := by
            intro x hx
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨hJsub hx.1, hx.2⟩
          unfold B432 F
          exact_mod_cast Finset.card_le_card hfib

theorem mass_joint432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1)) :
    q (X''.image f) (u+2) / 2 <
      ∑ y ∈ (joint k (X''.image f) (u+1)).image (keep (firstI u)),
        B432 k (X''.image f) u y :=
  (joint_majority ht hc hd).trans_le (mass432 ht hc hd)

/-- The anti/rich masses partition `q_t`. -/
theorem anti_add_rich432 :
    (∑ y ∈ antiSet432 k S u, B432 k S u y) +
      (∑ y ∈ richSet432 k S u, B432 k S u y) = q S (u+2) := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (Anti432 k S u) (B432 k S u)
  rw [sum_B432] at h
  exact h

/-- (3) Scalar equivalence: rich mass at least `δq` iff anti-W mass at
    most `(1-δ)q`, given total mass `q`. -/
theorem equiv432 {dlt q PA PR : ℝ} (h : PA + PR = q) :
    dlt * q ≤ PR ↔ PA ≤ (1 - dlt) * q := by
  constructor <;> intro hle <;> linarith only [h, hle]

theorem rich_iff_anti432 :
    δ k S * q S (u+2) ≤ ∑ y ∈ richSet432 k S u, B432 k S u y ↔
      (∑ y ∈ antiSet432 k S u, B432 k S u y) ≤
        (1 - δ k S) * q S (u+2) :=
  equiv432 (anti_add_rich432 (k := k) (S := S) (u := u))

/-- Window from joint mass alone: anti-W mass exceeds `q_t/2`, rich
    mass is below `q_t/2`, and the two masses sum to `q_t`. Joint mass
    alone therefore does not contradict a rich mass of size `δq` when
    `δ ≤ 1/2`; it only confines anti-W mass to a window. -/
theorem window432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1)) :
    q (X''.image f) (u+2) / 2 <
        (∑ y ∈ antiSet432 k (X''.image f) u, B432 k (X''.image f) u y) ∧
      (∑ y ∈ antiSet432 k (X''.image f) u, B432 k (X''.image f) u y) +
        (∑ y ∈ richSet432 k (X''.image f) u, B432 k (X''.image f) u y) =
        q (X''.image f) (u+2) ∧
      (∑ y ∈ richSet432 k (X''.image f) u, B432 k (X''.image f) u y) <
        q (X''.image f) (u+2) / 2 ∧
      (∑ y ∈ (joint k (X''.image f) (u+1)).image (keep (firstI u)),
          B432 k (X''.image f) u y) ≤
        (∑ y ∈ antiSet432 k (X''.image f) u, B432 k (X''.image f) u y) := by
  have hpart := anti_add_rich432 (k := k) (S := X''.image f) (u := u)
  have hYle : (∑ y ∈ (joint k (X''.image f) (u+1)).image (keep (firstI u)),
        B432 k (X''.image f) u y) ≤
      (∑ y ∈ antiSet432 k (X''.image f) u, B432 k (X''.image f) u y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (antiW_subset432 ht hc hd)
      (fun y _ _ => B432_nonneg y)
  have hanti : q (X''.image f) (u+2) / 2 <
      (∑ y ∈ antiSet432 k (X''.image f) u, B432 k (X''.image f) u y) :=
    (mass_joint432 ht hc hd).trans_le hYle
  refine ⟨hanti, hpart, ?_, hYle⟩
  linarith only [hpart, hanti]

/-- Light-roots constant check in this notation: under the drop, the
    rich2 mass is `< δ q_t` (Sub431 `light_roots` at `firstI u`). -/
theorem rich_lt432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1)) :
    (∑ y ∈ richSet432 k (X''.image f) u, B432 k (X''.image f) u y) <
      δ k (X''.image f) * q (X''.image f) (u+2) := by
  have hs : 0 < (X''.image f).card := Sub414WeightedRge2.prod_S_pos413 ht
  exact light_roots (lower (firstI u)) (keep (firstI u)) (upper (firstI u))
    (richSet432 k (X''.image f) u) hs hd
    (fun y hy => rich432_iff.mp (Finset.mem_filter.mp hy).2)

theorem anti_gt432 {C : ℝ}
    (ht : Sub209Hp1Prod.ProducedTuple209 (kf := k) X Y Y0 Xp X'' d f)
    (hc : Critical C k (X''.image f) (u+1))
    (hd : mu (X''.image f) (u+2) <
      Real.exp (-budget k (X''.image f)) * mu (X''.image f) (u+1)) :
    (1 - δ k (X''.image f)) * q (X''.image f) (u+2) <
      (∑ y ∈ antiSet432 k (X''.image f) u, B432 k (X''.image f) u y) := by
  have hlt := rich_lt432 ht hc hd
  have hnot : ¬ δ k (X''.image f) * q (X''.image f) (u+2) ≤
      (∑ y ∈ richSet432 k (X''.image f) u, B432 k (X''.image f) u y) :=
    not_le.mpr hlt
  have hnot2 : ¬ (∑ y ∈ antiSet432 k (X''.image f) u,
        B432 k (X''.image f) u y) ≤
      (1 - δ k (X''.image f)) * q (X''.image f) (u+2) :=
    fun h => hnot ((rich_iff_anti432 (k := k) (S := X''.image f)
      (u := u)).mpr h)
  exact not_le.mp hnot2

/- Concrete two-root obstruction model.

   `δ = 1/16`, `M = 16000`.
   Root 0 (joint-derived type J): `V=1/1000`, `P=31`, `T=31`.
   Root 1 (other/rich type R):     `V=1/1000`, `P=1`,  `T=125/2`.
   Totals: `ΣV=1/500`, `ΣP=32=16000·ΣV`, `ΣT=187/2 < 125 = δ³M·ΣP`.
   Rich mass is `1 < 2 = δ·ΣP`, although root 0 is anti-W and satisfies
   the face gap, root 1 is borderline rich, and `T≥P` at both roots. -/
def obsV : Fin 2 → ℝ := fun _ => 1 / 1000

def obsP : Fin 2 → ℝ := fun i => if i = 0 then 31 else 1

def obsT : Fin 2 → ℝ := fun i => if i = 0 then 31 else 125 / 2

@[simp] theorem obsV_zero : obsV 0 = 1 / 1000 := rfl

@[simp] theorem obsV_one : obsV 1 = 1 / 1000 := rfl

@[simp] theorem obsP_zero : obsP 0 = 31 := by norm_num [obsP]

@[simp] theorem obsP_one : obsP 1 = 1 := by norm_num [obsP]

@[simp] theorem obsT_zero : obsT 0 = 31 := by norm_num [obsT]

@[simp] theorem obsT_one : obsT 1 = 125 / 2 := by norm_num [obsT]

theorem obs_rich_iff (i : Fin 2) :
    ((1 / 16 : ℝ) * obsP i ^ 2 ≤ obsV i * obsT i) ↔ i = 1 := by
  by_cases hi : i = 1
  · subst hi
    constructor
    · intro _
      rfl
    · intro _
      norm_num [obsV, obsP, obsT]
  · have hi0 : i = 0 := by
      apply Fin.ext
      have hlt := i.isLt
      have hne : i.val ≠ 1 := by
        intro hv
        apply hi
        apply Fin.ext
        simpa using hv
      show i.val = 0
      omega
    subst hi0
    constructor
    · intro h
      norm_num [obsV, obsP, obsT] at h
    · intro h
      exact absurd h (by decide)

theorem obsRich_eq :
    Finset.univ.filter (fun i => (1 / 16 : ℝ) * obsP i ^ 2 ≤
      obsV i * obsT i) = {1} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact obs_rich_iff i

theorem obs_gap_zero :
    Gap ((1 / 16 : ℝ) * 16000) ((1 / 16 : ℝ) ^ 2 * 16000)
      (obsV 0) (obsP 0) (obsT 0) := by
  unfold Gap
  norm_num [obsV, obsP, obsT]

/-- (4) Abstract obstruction: all the counting, face-on-joint-roots,
    diagonal and drop constraints assembled here are consistent with
    rich2 mass `1 < δ·32 = 2`. Hence those constraints alone do not
    force a W family; genuinely additive input is still isolated. -/
theorem obstruction432 :
    ∃ V P T : Fin 2 → ℝ,
      (∑ i, V i) = 1 / 500 ∧
      (∑ i, P i) = 32 ∧
      (∑ i, T i) = 187 / 2 ∧
      (∑ i, P i) = 16000 * (∑ i, V i) ∧
      (∑ i, T i) < (1 / 16 : ℝ) ^ 3 * 16000 * (∑ i, P i) ∧
      (∀ i, 0 < V i ∧ 0 < P i ∧ 0 < T i) ∧
      (∀ i, P i ≤ T i) ∧
      V 0 * T 0 < (1 / 16 : ℝ) * P 0 ^ 2 ∧
      (1 / 16 : ℝ) * P 1 ^ 2 ≤ V 1 * T 1 ∧
      Gap ((1 / 16 : ℝ) * 16000) ((1 / 16 : ℝ) ^ 2 * 16000)
        (V 0) (P 0) (T 0) ∧
      (16 : ℝ) < 20 ∧ (20 : ℝ) ≤ P 0 ∧
      (∑ i, P i) / 2 < P 0 ∧
      ¬ P 0 ≤ (1 - 1 / 16 : ℝ) * (∑ i, P i) ∧
      (Finset.univ.filter (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i) =
        {1}) ∧
      (∑ i ∈ Finset.univ.filter
          (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i), P i) = 1 ∧
      (∑ i ∈ Finset.univ.filter
          (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i), P i) <
        (1 / 16 : ℝ) * (∑ i, P i) ∧
      (1 / 16 : ℝ) *
          (∑ i ∈ Finset.univ.filter
            (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i), P i) ^ 2 =
        (∑ i ∈ Finset.univ.filter
            (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i), V i) *
        (∑ i ∈ Finset.univ.filter
            (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i), T i) ∧
      (1 / 16 : ℝ) *
           (∑ i ∈ Finset.univ.filter
             (fun i => (1 / 16 : ℝ) * P i ^ 2 ≤ V i * T i), P i) ^ 2 <
        (1 / 16 : ℝ) * ((1 / 16 : ℝ) * (∑ i, P i)) ^ 2 ∧
      (1 / 16 : ℝ) * 16000 * V 1 = P 1 ∧
      ¬ T 1 < (1 / 16 : ℝ) ^ 2 * 16000 * P 1 := by
  refine ⟨obsV, obsP, obsT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, obsRich_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · intro i
    fin_cases i <;> norm_num [obsV, obsP, obsT]
  · intro i
    fin_cases i <;> norm_num [obsP, obsT]
  · norm_num [obsV, obsP, obsT]
  · norm_num [obsV, obsP, obsT]
  · exact obs_gap_zero
  · norm_num
  · norm_num [obsP]
  · simp [Fin.sum_univ_two]
    norm_num [obsP]
  · simp [Fin.sum_univ_two]
    norm_num [obsP]
  · rw [obsRich_eq]
    simp
  · rw [obsRich_eq]
    simp
    norm_num
  · rw [obsRich_eq]
    simp
    norm_num
  · rw [obsRich_eq]
    simp
    norm_num
  · norm_num [obsV, obsP, obsT]
  · norm_num [obsP, obsT]

#print axioms antiW432
#print axioms mass432
#print axioms equiv432
#print axioms obstruction432
#print axioms rich_lt432
#print axioms window432

end
end Erdos787Analytic.Sub433AntiW
