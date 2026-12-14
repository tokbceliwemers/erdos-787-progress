import Erdos787Analytic.Sub569UyarLocal
import Erdos787Analytic.Sub569Relative

/- New one-sided sampling interface for the cyclic local increment. See
   UyarLocal569 for Ali Uyar's local machinery (Apache-2.0, PR 67851).
   We only need preservation of ONE near-certain event under smoothing. -/
namespace RootTransfer569
open Finset Erdos787Analytic Erdos787Beker RootRelative569
open scoped Pointwise NNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def success (S : Finset G) (w : G → ℝ) (t : G) :=
   ∑ x, w x * (if x+t ∈ S then (1:ℝ) else 0)

theorem success_zero (S : Finset G) (w : G → ℝ) :
    success S w 0 = ∑ z ∈ S, w z := by
  simp [success]

theorem success_conv (S : Finset G) (u v : G → ℝ) (t : G) :
    success S (massConv u v) t = ∑ y, v y * success S u (t+y) := by
  unfold success massConv
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro x
  change u (x-y) * v y * _ = v y * (u (x-y) * (if x-y+(t+y) ∈ S then (1:ℝ) else 0))
  rw [show x-y+(t+y) = x+t by abel]
  ring

theorem success_sampler {U D : Finset G} (S : Finset G) (t : G)
    (hu : U.Nonempty) (hd : D.Nonempty) :
    success S (massConv (uniformMass D) (uniformMass U)) t =
      1 - (U.card:ℝ)⁻¹ * ∑ x ∈ U, samplerF D (univ \ S) (x+t) := by
  rw [success_conv]
  have he (x : G) : success S (uniformMass D) (t+x) =
      1 - samplerF D (univ \ S) (x+t) := by
    have ht := samplerF_add_avg_indicator_compl (S:=S) hd (x+t)
    rw [eq_sub_iff_add_eq,add_comm]
    convert ht using 2
    unfold success
    apply Finset.sum_congr rfl
    intro a _
    rw [show a+(t+x) = x+t+a by abel]
    rfl
  simp_rw [he]
  simp only [uniformMass,ite_mul,zero_mul,← Finset.sum_filter,filter_mem_eq_inter,
    univ_inter,← Finset.mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sub]
  rw [mul_inv_cancel₀ (by exact_mod_cast hu.card_ne_zero : (U.card:ℝ) ≠ 0)]

theorem smooth_lower {X S : Finset G} (hX : X.Nonempty)
    (w : G → ℝ) (c : ℝ) (r : ℕ) (t : G)
    (h : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) → c ≤ success S w (t+∑ j, tt j)) :
    c ≤ success S (smoothMass (uniformMass X) w r) t := by
  induction r generalizing t with
  | zero =>
    simpa [smoothMass] using h (fun i => i.elim0) (fun i => i.elim0)
  | succ r ih =>
    rw [smoothMass]
    have comm (f g : G → ℝ) : massConv f g = massConv g f := by
      funext x
      unfold massConv
      apply Fintype.sum_equiv (Equiv.subLeft x)
      intro y
      change _ = g (x-(x-y)) * f (x-y)
      rw [sub_sub_cancel,mul_comm]
    rw [comm,success_conv]
    obtain ⟨ha,hb⟩ := probability_set_mass X hX
    calc
      c = ∑ y,uniformMass X y * c := by rw [← sum_mul,hb,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : y ∈ X
        · apply mul_le_mul_of_nonneg_left _ (ha y)
          apply ih
          intro tt htt
          have hp : ∀ j, (Fin.cons y tt : Fin (r+1) → G) j ∈ X := by
            intro j
            cases j using Fin.cases with
            | zero => simpa
            | succ i => simpa using htt i
          simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_assoc] using
            h (Fin.cons y tt) hp
        · simp [uniformMass,hy]

#print axioms success_sampler
#print axioms smooth_lower

omit [DecidableEq G] in
theorem sum_dilate {δ : ℝ≥0} {B : BohrSet G} (v : ℕ → G) (n : ℕ)
    (hv : ∀ i, v i ∈ (B.dilate δ).carrier) :
    (∑ i ∈ range n, v i) ∈ (B.dilate (n * δ)).carrier := by
  induction n with
  | zero => simp [(B.dilate 0).zero_mem]
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact BohrSet.add_mem_dilate ih (hv j)

theorem partial_in_two_boxes {B₁ B₂ C : BohrSet G} {τ σ : ℝ≥0}
    (h21 : B₂.carrier ⊆ (B₁.dilate τ).carrier)
    (hC : C.carrier ⊆ (B₂.dilate σ).carrier)
    {r : ℕ} (hs : (r:ℝ≥0)*(σ+σ) ≤ 1)
    {U : Finset G} (hU : U ⊆ B₁.carrier)
    (tt : Fin r → G) (htt : ∀ j, tt j ∈ C.carrier-C.carrier)
    (j : ℕ) (hj : j ≤ r) :
    U.image (· + ∑ i ∈ range j, (if h : i < r then tt ⟨i,h⟩ else 0)) ⊆
      (B₁.dilate (1+τ)).carrier := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have h1 : a ∈ (B₁.dilate 1).carrier := by simpa using hU ha
  apply BohrSet.add_mem_dilate h1
  apply h21
  have h2 : (j:ℝ≥0)*(σ+σ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ≥0) ≤ r) zero_le).trans hs
  rw [← B₂.dilate_one]
  apply BohrSet.carrier_mono h2
  apply sum_dilate
  intro i
  split
  · rename_i hi
    obtain ⟨b,hb,c,hc,heq⟩ := mem_sub.mp (htt ⟨i,hi⟩)
    rw [← heq]
    exact BohrSet.sub_mem_dilate (hC hb) (hC hc)
  · exact BohrSet.zero_mem _

theorem choose_inner (B : BohrSet G) (hB : B.Regular)
    {D : Finset G} (hD : D ⊆ B.carrier) (r : ℕ) (hr : r ≠ 0)
    (ρ : ℝ≥0) (hρ : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) :
    let d := ((max B.rank 1 : ℕ) : ℝ≥0)
    ∃ (C : BohrSet G) (σ : ℝ≥0), C.Regular ∧ C.frequencies = B.frequencies ∧
      (∀ γ ∈ C.frequencies, ρ/(400*d*r) ≤ C.width γ) ∧
      ((D+C.carrier).card:ℝ) ≤ 2 * B.carrier.card ∧
      C.carrier ⊆ (B.dilate σ).carrier ∧ (r:ℝ≥0)*(σ+σ) ≤ 1 := by
  intro d
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast (le_max_right B.rank 1)
  have hr' : 1 ≤ (r:ℝ≥0) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let σ : ℝ≥0 := 1/(200*d*r)
  have hσ : σ ≤ 1/(100*d) := by
    unfold σ
    apply one_div_le_one_div_of_le (by positivity)
    exact (show 100*d ≤ 200*d by gcongr; norm_num).trans
      (le_mul_of_one_le_right zero_le hr')
  obtain ⟨u,hu,hu',huB⟩ := (B.dilate σ).exists_regular_dilate
  let C := (B.dilate σ).dilate u
  have hCB : C.carrier ⊆ (B.dilate σ).carrier := by
    unfold C
    rw [BohrSet.dilate_dilate]
    exact BohrSet.carrier_mono (mul_le_of_le_one_left zero_le hu')
  refine ⟨C,σ,huB,rfl,?_,?_,hCB,?_⟩
  · intro γ hγ
    change ρ / (400*d*r) ≤ u * (σ * B.width γ)
    calc
      _ = 1 / 2 * (σ * ρ) := by dsimp [σ]; field_simp; ring
      _ ≤ _ := by gcongr; exact hρ γ hγ
  · have hsub : D+C.carrier ⊆ (B.dilate (1+σ)).carrier := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      exact BohrSet.add_mem_dilate (by simpa using hD ha) (hCB hb)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (B.card_widen_le_two hB hσ)
  · rw [← two_mul,← mul_assoc]
    unfold σ
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
    rw [mul_comm _ 2]
    gcongr
    exact (show (2:ℝ≥0) ≤ 200 by norm_num).trans (le_mul_of_one_le_right zero_le hd)

#print axioms partial_in_two_boxes
#print axioms choose_inner

theorem smoothed_event {B₁ B₂ : BohrSet G} (hB₁ : B₁.Regular) (hB₂ : B₂.Regular)
    {τ : ℝ≥0} (ht : τ ≤ 1/(100*(max B₁.rank 1:ℕ):ℝ≥0))
    (h21 : B₂.carrier ⊆ (B₁.dilate τ).carrier)
    {U D S : Finset G} (hu : U.Nonempty) (hd : D.Nonempty)
    (hu' : U ⊆ B₁.carrier) (hd' : D ⊆ B₂.carrier)
    {ε : ℝ} (hε : 0 < ε)
    (hc : 1 - ε/16 ≤ ∑ z ∈ S, massConv (uniformMass D) (uniformMass U) z)
    (r : ℕ) (hr : r ≠ 0) (ρ : ℝ≥0)
    (hρ : ∀ γ ∈ B₂.frequencies, ρ ≤ B₂.width γ) :
    ∃ (C : BohrSet G) (T : Finset G) (z : G), C.Regular ∧
      C.frequencies = B₂.frequencies ∧
      (∀ γ ∈ C.frequencies, ρ/(400*(max B₂.rank 1 : ℕ)*r) ≤ C.width γ) ∧
      T ⊆ C.carrier ∧ z ∈ T ∧
      Real.log (2 * (C.carrier.card:ℝ) / T.card) ≤
        logCost ((U.card:ℝ)/B₁.carrier.card) ((D.card:ℝ)/B₂.carrier.card) ε r ∧
      1 - ε/8 ≤ ∑ x ∈ S, smoothMass (uniformMass (-z +ᵥ T))
        (massConv (uniformMass D) (uniformMass U)) r x := by
  obtain ⟨C,σ,hC,hf,hw,hs,hsub,hss⟩ := choose_inner B₂ hB₂ hd' r hr ρ hρ
  rw [← success_zero, success_sampler S 0 hu hd] at hc
  simp only [add_zero] at hc
  obtain ⟨T,hT,z,hz,hlog,hit⟩ := relative_sample (S:=S) hε (Nat.one_le_iff_ne_zero.mpr hr)
    C.zero_mem (B₁.dilate (1+τ)).carrier_nonempty hu hu' hd hd'
    (B₁.card_widen_le_two hB₁ ht) hs (partial_in_two_boxes h21 hsub hss hu') (by linarith)
  refine ⟨C,T,z,hC,hf,hw,hT,hz,hlog,?_⟩
  rw [← success_zero]
  have hx : (-z +ᵥ T).Nonempty := ⟨0, mem_vadd_finset.mpr ⟨z,hz,by simp⟩⟩
  apply smooth_lower hx
  intro tt htt
  have hh : ∀ j, tt j ∈ T.image (· - z) := by
    intro j
    obtain ⟨w,hw',he⟩ := mem_vadd_finset.mp (htt j)
    exact mem_image.mpr ⟨w,hw',by rw [← he]; simp [vadd_eq_add,sub_eq_add_neg,add_comm]⟩
  rw [zero_add,success_sampler S _ hu hd]
  exact sub_le_sub_left (hit tt hh) _

#print axioms smoothed_event
end
end RootTransfer569
