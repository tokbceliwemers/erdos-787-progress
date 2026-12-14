import Erdos787Analytic.Sub281Km6

/- Rank-one helper for the Sub364 audit. No prime-gap estimate required.
   Split [1,N] into two actual intervals that tile as rectangles, and
   choose the denser rectangle. Encoding need only REFLECT additive
   equalities, precisely the direction of Freiman2Hom261. -/
open Erdos787Analytic.Sub281Km6
namespace Erdos787Analytic.Sub368RankSplit

theorem lengths {B N : ℕ} (hb : 1 ≤ B) (hn : 4 * B * (B+1) ≤ N) :
    ∃ u v : ℕ, B ≤ u ∧ B ≤ v ∧ N = B*u + (B+1)*v ∧
      N ≤ 4*(B*u) ∧ N ≤ 4*((B+1)*v) := by
  let d := 2 * B * (B+1)
  let s := N / d
  let t := N % B
  let v := s * B + t
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : t < B := Nat.mod_lt N hb
  have hnm : N = d*s + N%d := (Nat.div_add_mod N d).symm
  have hm := Nat.mod_lt N hd
  have hv : 2*((B+1)*v) = d*s + 2*(B+1)*t := by dsimp [v,d]; ring
  have hsmall : 2*(B+1)*t < d := by
    have h := Nat.mul_lt_mul_of_pos_left ht (by positivity : 0 < 2*(B+1))
    rwa [show d = 2*(B+1)*B by dsimp [d]; ring]
  have h2 : 2*d ≤ N := by rw [show 2*d = 4 * B * (B+1) by dsimp [d]; ring]; exact hn
  have hvl : N ≤ 4*((B+1)*v) := by omega
  have hvu : 4*((B+1)*v) ≤ 3*N := by omega
  let w := s*(B+1)+t
  have he : (B+1)*v = B*w + t := by dsimp [v,w]; ring
  have hn' : N = B*(N/B) + t := (Nat.div_add_mod N B).symm
  have hw : w ≤ N/B := by
    apply Nat.le_of_mul_le_mul_left _ hb
    omega
  let u := N/B - w
  have hu : B*u + B*w = B*(N/B) := by
    rw [← Nat.mul_add, show u+w=N/B from Nat.sub_add_cancel hw]
  have hsum : N = B*u + (B+1)*v := by omega
  have hul : N ≤ 4*(B*u) := by omega
  refine ⟨u,v,?_,?_,hsum,hul,hvl⟩
  · have hb1 : B+1 ≤ u := by
      apply Nat.le_of_mul_le_mul_left _ hb
      rw [show 4*B*(B+1) = 4*(B*(B+1)) by ring] at hn
      omega
    omega
  · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
    change (B+1)*B ≤ (B+1)*v
    rw [show 4*B*(B+1) = 4*((B+1)*B) by ring] at hn
    omega

def digits (lo w : ℕ) (x : Fin 1 → ℤ) : Fin 2 → ℤ :=
  ![(x 0 - (lo:ℤ) - 1) % (w:ℤ) + 1, (x 0 - (lo:ℤ) - 1) / (w:ℤ) + 1]

theorem decode (lo w : ℕ) (x : Fin 1 → ℤ) :
    x 0 = (digits lo w x 0 - 1) + (w:ℤ)*(digits lo w x 1 - 1) + lo + 1 := by
  simp [digits, Int.emod_add_mul_ediv]
  ring

theorem reflect (lo w : ℕ) (A : Finset (Fin 1 → ℤ)) :
    Freiman2Hom261 A (digits lo w) := by
  intro x _ y _ a _ b _ he
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  simp only [Pi.add_apply] at e0 e1 ⊢
  have e1' := congrArg (fun z : ℤ => (w : ℤ)*z) e1
  linarith only [decode lo w x, decode lo w y, decode lo w a, decode lo w b, e0,e1']

theorem mem_digits {lo w h : ℕ} {x : Fin 1 → ℤ} (hw : 0 < w)
    (hl : (lo:ℤ) < x 0) (hu : x 0 ≤ ((lo + w*h : ℕ) : ℤ)) :
    digits lo w x ∈ box261 ![w,h] := by
  have hw' : (0:ℤ) < (w:ℤ) := by exact_mod_cast hw
  let z := x 0 - (lo:ℤ) - 1
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hz' : z < (h:ℤ)*w := by
    push_cast at hu
    rw [mul_comm]
    dsimp [z]
    omega
  have h1 := Int.emod_nonneg z hw'.ne'
  have h2 := Int.emod_lt_of_pos z hw'
  have h3 := Int.ediv_nonneg hz hw'.le
  have h4 : z / (w:ℤ) < (h:ℤ) := (Int.ediv_lt_iff_lt_mul hw').mpr hz'
  rw [mem_box261]
  intro i
  fin_cases i
  · change 1 ≤ z % (w:ℤ) + 1 ∧ z % (w:ℤ) + 1 ≤ w
    omega
  · change 1 ≤ z / (w:ℤ) + 1 ∧ z / (w:ℤ) + 1 ≤ h
    omega

def Lift (B : ℕ) (Ns : Fin 1 → ℕ) (A : Finset (Fin 1 → ℤ)) : Prop :=
  ∃ (Ns' : Fin 2 → ℕ) (A' : Finset (Fin 1 → ℤ)) (φ : (Fin 1 → ℤ) → (Fin 2 → ℤ)),
    (∀ j, B ≤ Ns' j) ∧ A' ⊆ A ∧ (∀ a ∈ A', φ a ∈ box261 Ns') ∧
    Freiman2Hom261 A' φ ∧ (A'.image φ).card = A'.card ∧
    A.card ≤ 4 * A'.card ∧
    density261 A (box261 Ns) ≤ density261 (A'.image φ) (box261 Ns') ∧
    midCount261 (A'.image φ) ≤ midCount261 A

theorem lift_part {B lo w h : ℕ} {Ns : Fin 1 → ℕ} {A S : Finset (Fin 1 → ℤ)}
    (hb : 1 ≤ B) (hw : B ≤ w) (hh : B ≤ h)
    (hs : S ⊆ A) (hint : ∀ x ∈ S, (lo:ℤ) < x 0 ∧ x 0 ≤ ((lo+w*h : ℕ) : ℤ))
    (hn : 0 < Ns 0) (hbig : Ns 0 ≤ 4*(w*h))
    (hd : A.card * (w*h) ≤ S.card * Ns 0) :
    Lift B Ns A := by
  classical
  have hf := reflect lo w S
  have hinj : Set.InjOn (digits lo w) ↑S := fun x hx y hy hxy => hf.injOn261 x hx y hy hxy
  have heq := Finset.card_image_of_injOn hinj
  have hwh : 0 < w*h := Nat.mul_pos (hb.trans hw) (hb.trans hh)
  refine ⟨![w,h],S,digits lo w,?_,hs,?_,hf,heq,?_,?_,
    (midCount_image_le261 hf).trans (midCount261_mono hs)⟩
  · intro i; fin_cases i
    · exact hw
    · exact hh
  · intro x hx
    exact mem_digits (hb.trans hw) (hint x hx).1 (hint x hx).2
  · apply Nat.le_of_mul_le_mul_right _ hwh
    calc A.card * (w*h) ≤ S.card * Ns 0 := hd
         _ ≤ S.card * (4*(w*h)) := Nat.mul_le_mul_left _ hbig
         _ = 4 * S.card * (w*h) := by ring
  · have hc : (box261 Ns).card = Ns 0 := by simp [card_box261]
    have hc' : (box261 ![w,h]).card = w*h := by simp [card_box261, Fin.prod_univ_two]
    unfold density261
    rw [heq,hc,hc',div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hwh)]
    exact_mod_cast hd

/-- Large intervals can be reduced to two large axes at no density loss.
    There is no assumption on density, primality, or distribution of A. -/
theorem rank_one_split {B : ℕ} {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)}
    (hb : 1 ≤ B) (hn : 4 * B * (B+1) ≤ Ns 0) (ha : A ⊆ box261 Ns) :
    Lift B Ns A := by
  classical
  obtain ⟨u,v,hu,hv,hsum,hul,hvl⟩ := lengths hb hn
  have hn0 : 0 < Ns 0 := lt_of_lt_of_le (by positivity) hn
  let P := fun x : Fin 1 → ℤ => x 0 ≤ ((B*u : ℕ) : ℤ)
  let L := A.filter P
  let R := A.filter (fun x => ¬ P x)
  have hc : L.card + R.card = A.card := Finset.card_filter_add_card_filter_not P
  by_cases hd : A.card * (B*u) ≤ L.card * Ns 0
  · apply lift_part (lo := 0) hb le_rfl hu (Finset.filter_subset P A) _ hn0 hul hd
    intro x hx
    have hh := (mem_box261 Ns x).mp (ha (Finset.mem_filter.mp hx).1) 0
    have hu' := (Finset.mem_filter.mp hx).2
    dsimp [P] at hu'
    simp only [Nat.cast_zero,Nat.zero_add]
    omega
  · have hdr : A.card * ((B+1)*v) ≤ R.card * Ns 0 := by
      have h1 := congrArg (fun z : ℕ => A.card * z) hsum
      have h2 := congrArg (fun z : ℕ => z * Ns 0) hc
      rw [Nat.mul_add] at h1
      rw [Nat.add_mul] at h2
      omega
    apply lift_part (lo := B*u) hb (Nat.le_succ B) hv (Finset.filter_subset _ A) _ hn0 hvl hdr
    intro x hx
    have hh := (mem_box261 Ns x).mp (ha (Finset.mem_filter.mp hx).1) 0
    have hu' := (Finset.mem_filter.mp hx).2
    dsimp [P] at hu'
    rw [← hsum]
    exact ⟨lt_of_not_ge hu', hh.2⟩

#print axioms Erdos787Analytic.Sub368RankSplit.rank_one_split
end Erdos787Analytic.Sub368RankSplit