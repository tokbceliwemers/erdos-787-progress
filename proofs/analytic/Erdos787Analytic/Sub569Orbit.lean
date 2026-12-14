import Erdos787Analytic.Sub569UyarWindows

/- Compress the orbit of old characters in the single-density iteration.
   Tallies the number of seeds, not the size of the expanded frequency set.
   The only cost of the expansion in the volume bound is a loss of 2^(2t)
   in the width. -/
namespace RootOrbit569
open Erdos787Beker Finset
open scoped NNReal
noncomputable section
set_option maxHeartbeats 800000
variable {G : Type*} [AddCommGroup G]

def Cover (P : Equiv.Perm (AddCharacter G)) (t : ℕ)
    (seeds F : Finset (AddCharacter G)) : Prop :=
  ∀ f ∈ F, ∃ χ ∈ seeds, ∃ n : ℕ, n ≤ 2*t ∧ f = (P.symm^n) χ

theorem start (P : Equiv.Perm (AddCharacter G)) (F : Finset (AddCharacter G)) :
    Cover P 0 F F := by
  intro f hf
  exact ⟨f, hf, 0, by simp, by simp⟩

theorem shift_step {H : Type*} (P : Equiv.Perm H) (n : ℕ) (a : H) :
    (P.symm^(n+1)) (P a) = (P.symm^n) a := by
  rw [pow_succ, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

theorem advance {P : Equiv.Perm (AddCharacter G)} {t : ℕ}
    {seeds F F' Δ : Finset (AddCharacter G)}
    (hc : Cover P t seeds F)
    (hs : ∀ f ∈ F', f ∈ Δ ∨ ∃ z ∈ F,
       ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = (P^j) z) :
    ∃ seeds', seeds'.card ≤ seeds.card + Δ.card ∧ Cover P (t+1) seeds' F' := by
  classical
  refine ⟨seeds.image P ∪ Δ, (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _), ?_⟩
  intro f hf
  rcases hs f hf with hd | ⟨z,hz,j,hj,hj',hjz⟩
  · exact ⟨f, mem_union_right _ hd, 0, Nat.zero_le _, by simp⟩
  obtain ⟨a,ha,n,hn,hnz⟩ := hc z hz
  refine ⟨P a, mem_union_left _ (mem_image_of_mem _ ha), ?_⟩
  rw [hjz,hnz]
  interval_cases j
  · refine ⟨n+1+1, by omega, ?_⟩
    rw [shift_step, pow_succ', Equiv.Perm.mul_apply]
    simp
  · exact ⟨n+1, by omega, by rw [shift_step]; simp⟩
  · refine ⟨n, by omega, ?_⟩
    calc
      _ = P ((P.symm^(n+1)) (P a)) := by rw [shift_step]; simp
      _ = _ := by rw [pow_succ', Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

theorem expanded_rank {P : Equiv.Perm (AddCharacter G)} {t : ℕ}
    {seeds F : Finset (AddCharacter G)} (hc : Cover P t seeds F) :
    F.card ≤ seeds.card * (2*t+1) := by
  classical
  let f : AddCharacter G × ℕ → AddCharacter G := fun q => (P.symm^q.2) q.1
  have hs : F ⊆ (seeds ×ˢ range (2*t+1)).image f := by
    intro γ hγ
    obtain ⟨a,ha,n,hn,rfl⟩ := hc _ hγ
    exact mem_image.mpr ⟨(a,n),mem_product.mpr ⟨ha,mem_range.mpr (by omega)⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,card_range]))

theorem amp (e : G ≃+ G) (he : ∀ x, e x = x+x) (a : AddCharacter G) (x : G)
    (n : ℕ) : ‖(((frequencyPerm e).symm^n) a) x‖ ≤ (2:ℝ)^n * ‖a x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let b := ((frequencyPerm e).symm^n) a
    change ‖b (e x)‖ ≤ _
    rw [he, map_add, pow_succ]
    change ‖b x‖ ≤ _ at ih
    nlinarith [norm_add_le (b x) (b x)]

variable [Fintype G]

/-- Works also on a candidate dilate. Choose M = ceil (2^(2*t)/width). -/
theorem volume (e : G ≃+ G) (he : ∀ x, e x = x+x)
    {seeds : Finset (AddCharacter G)} {t : ℕ} (B : BohrSet G)
    (hc : Cover (frequencyPerm e) t seeds B.frequencies)
    {M : ℕ} (hM : 0 < M) (hw : ∀ f ∈ B.frequencies,
       (2:ℝ)^(2*t) / M ≤ (B.width f:ℝ)) :
    Fintype.card G ≤ (3*M)^seeds.card * B.carrier.card := by
  classical
  let S : BohrSet G := ⟨seeds,fun _ => 1⟩
  have full : S.carrier = univ := by
    apply eq_univ_of_forall
    intro x
    rw [BohrSet.mem_carrier]
    intro f _
    have hn := AddCircle.norm_le_half_period (1:ℝ) (x:=f x) one_ne_zero
    change ‖f x‖ ≤ ((1:ℝ≥0):ℝ)
    norm_num at hn ⊢
    linarith
  have sub : (S.dilate (1/(M:ℝ≥0))).carrier ⊆ B.carrier := by
    intro x hx
    rw [BohrSet.mem_carrier] at hx ⊢
    intro f hf
    obtain ⟨a,ha,n,hn,rfl⟩ := hc f hf
    have hax : ‖a x‖ ≤ 1/(M:ℝ) := by
      simpa [S] using hx a ha
    apply (amp e he a x n).trans
    apply le_trans _ (hw _ hf)
    rw [div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) hax (norm_nonneg _) (by positivity)
  have bound := S.card_le_narrow_coarse 1 hM
  rw [BohrSet.dilate_one, full, card_univ] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (card_le_card sub))

#print axioms advance
#print axioms expanded_rank
#print axioms volume
end
end RootOrbit569