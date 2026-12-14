import Erdos787Analytic.Sub569Row

/- Reverse greedy trimming, applied once per index in decreasing order.
   If we pay too much, the returned bad carrier refers to a single *final*
   later target. No row estimates for all future subsets are needed. -/
namespace RootTrim569
open Finset Erdos787Analytic Erdos787Analytic.Sub562Rowcarrier
open Erdos787Analytic.Sub446Cor
set_option maxHeartbeats 1000000
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {k : ℕ}

def Kept (k : ℕ) (V X : Finset G) : Prop :=
  X ⊆ V ∧ X.Nonempty ∧ (1 - 1/(10000*d497 k)) * V.card ≤ (X.card:ℝ)

def Bad (V Q B : Fin k → Finset G) : Prop :=
  ∃ i j, i < j ∧ ∃ Y C, Kept k (V j) Y ∧ C ⊆ V i ∧ C.Nonempty ∧
    1/(10000*d497 k * k) * (V i).card ≤ (C.card:ℝ) ∧
    ∀ x ∈ C, discNorm442 (B j) (Q j) Y {x} < 1-eps497 k

theorem trim569 (hk : 0 < k) (V Q B : Fin k → Finset G)
    (hv : ∀ i, (V i).Nonempty) :
    Bad V Q B ∨ ∃ X : Fin k → Finset G, (∀ i, Kept k (V i) (X i)) ∧
     ∀ i j, i < j → ∀ x ∈ X i, 1-eps497 k ≤ discNorm442 (B j) (Q j) (X j) {x} := by
  classical
  by_cases hb : Bad V Q B
  · exact Or.inl hb
  right
  have hkr : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hd := d497_pos497 hk
  have hθ : 0 < 1-1/(10000*d497 k) := by
    apply sub_pos.mpr
    rw [div_lt_one (by positivity)]
    unfold d497
    nlinarith
  let P (n:ℕ) := ∃ X : Fin k → Finset G, (∀ i, Kept k (V i) (X i)) ∧
     (∀ i : Fin k, i.val < n → X i = V i) ∧
     ∀ i j, n ≤ i.val → i < j → ∀ x ∈ X i,
       1-eps497 k ≤ discNorm442 (B j) (Q j) (X j) {x}
  have base : P k := by
    refine ⟨V,fun i => ⟨Subset.rfl,hv i,?_⟩,fun _ _ => rfl,?_⟩
    · exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
    · intro i j hi
      omega
  have step : ∀ n < k, P (n+1) → P n := by
    rintro n hn ⟨X,hX,hpre,hpost⟩
    let a : Fin k := ⟨n,hn⟩
    have ha : a.val = n := rfl
    have eq : X a = V a := hpre a (by omega)
    have hp : 0 < ((X a).card:ℝ) := Nat.cast_pos.mpr (hX a).2.1.card_pos
    rcases trim_dichotomy497 (W:=Q) (Bv:=B) hk (fun i => (hX i).2.1) a with h | ⟨j,haj,hm,_,hbad⟩
    · let T := kept497 X Q B a
      have ht : T.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hθ hp).trans_le h))
      let Z := Function.update X a T
      have hza : Z a = T := Function.update_self _ _ _
      have hzo : ∀ i, i ≠ a → Z i = X i := fun i hi => Function.update_of_ne hi _ _
      refine ⟨Z,?_,?_,?_⟩
      · intro i
        by_cases hi : i = a
        · subst i
          rw [hza,← eq]
          exact ⟨kept497_subset X Q B a,ht,h⟩
        · rw [hzo i hi]
          exact hX i
      · intro i hi
        rw [hzo i (by omega),hpre i (by omega)]
      · intro i j hi hij x hx
        rw [hzo j (by omega)]
        by_cases he : i = a
        · subst i
          rw [hza] at hx
          exact (mem_kept497.mp hx).2 j hij
        · rw [hzo i he] at hx
          exact hpost i j (by omega) hij x hx
    · apply False.elim
      apply hb
      refine ⟨a,j,haj,X j,bad497 X Q B a j,hX j,?_,?_,?_,hbad⟩
      · rw [← eq]; exact bad497_subset X Q B a j
      · exact card_pos.mp (Nat.cast_pos.mp ((mul_pos (by positivity) hp).trans_le hm))
      · rw [← eq]; exact hm
  have aux : ∀ m n : ℕ, n+m=k → P n := by
    intro m
    induction m with
    | zero => intro n h; rw [show n=k by omega]; exact base
    | succ m ih => intro n h; exact step n (by omega) (ih _ (by omega))
  obtain ⟨X,hX,_,h⟩ := aux k 0 (by omega)
  exact ⟨X,hX,fun i j => h i j (Nat.zero_le _)⟩

#print axioms trim569
end RootTrim569