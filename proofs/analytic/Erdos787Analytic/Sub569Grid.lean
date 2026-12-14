import Erdos787Analytic.Sub569UyarWindows
import Erdos787Analytic.Sub569Increment
import Erdos787Analytic.Sub556C2gain

/- Bridge from the actual Sub556 high grid to a new regular Bohr state.
   The averaging argument is adapted from Uyar, rectangle_shifted_moment
   (Open Math Agents PR 67851, Apache-2.0), with no rectangle/Jensen step. -/
namespace RootGrid569
open Finset Erdos787Beker RootRelative569 RootIncrement569
open Erdos787Analytic Erdos787Analytic.Sub556C2gain
open Erdos787Analytic.Sub439C2Audit Erdos787Analytic.Sub445G2k
open scoped NNReal Pointwise
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {P : ℕ} [NeZero P]
local notation "G" => ZMod P

theorem row_eq (A T : Finset G) (ha : A.Nonempty) (ht : T.Nonempty)
    (x : G) {m : ℝ} (hm : 0 < m) :
    rowAvg438 A T x / (A.card * m) = differenceMass A T x / m := by
  have ha' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha.card_pos
  have ht' : 0 < (T.card:ℝ) := Nat.cast_pos.mpr ht.card_pos
  have he : differenceMass A T x =
      ∑ y ∈ T, (if x+y ∈ A then (1:ℝ) else 0) / ((T.card:ℝ)*A.card) := by
    unfold differenceMass
    apply Finset.sum_congr_of_eq_on_inter
    · intro y _ hy
      simp [uniformMass,hy]
    · intro y _ hy
      exact (hy (mem_univ y)).elim
    intro y _ hm'
    by_cases hz : x+y ∈ A <;> simp [uniformMass,hm',hz,add_comm y x,mul_comm,div_eq_mul_inv]
  rw [he,← sum_div,rowAvg438]
  field_simp

theorem push_window (D : BohrSet G) (hD : D.Regular) (U V : Finset G)
    (hu : U.Nonempty) (hv : V.Nonempty)
    (δ : ℝ≥0) (hδ : 2*δ ≤ 1/(100*(max D.rank 1:ℕ):ℝ≥0))
    (hU : U ⊆ (D.dilate δ).carrier) (hV : V ⊆ (D.dilate δ).carrier)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) {b : ℝ}
    (hb : 2 * D.carrier.card * b ≤ ∑ x ∈ D.carrier, f x) :
    ∃ t, U.card*(V.card:ℝ)*b ≤ ∑ z ∈ U ×ˢ V, f (z.1-z.2+t) := by
  let w := massConv (uniformMass (-V)) (uniformMass U)
  have pu := probability_set_mass U hu
  have pv := probability_set_mass (-V) (by simpa using hv)
  have pw := massConv_probability _ _ pv.1 pu.1 pv.2 pu.2
  have supp (x : G) (hx : w x ≠ 0) : x ∈ (D.dilate (2*δ)).carrier := by
    obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero (s:=univ)
      (f:=fun y => uniformMass (-V) (x-y)*uniformMass U y) hx
    have hu' : y ∈ U := by by_contra h; simp [uniformMass,h] at hy
    have hv' : x-y ∈ -V := by by_contra h; simp [uniformMass,h] at hy
    have hneg : -(x-y) ∈ V := by simpa using hv'
    have hz := BohrSet.add_mem_dilate (BohrSet.neg_mem_iff.mp (hV hneg)) (hU hu')
    simpa only [sub_add_cancel,two_mul] using hz
  obtain ⟨t,h⟩ := local_window_translate D hD (2*δ) 1 (by simpa using hδ) w f pw.1 pw.2
    (by simpa using supp) hf
  have hhi := le_of_mul_le_mul_left (hb.trans h)
    (mul_pos (by norm_num) (Nat.cast_pos.mpr D.carrier_nonempty.card_pos))
  have hsum : (∑ x,w x*f (t+x)) = (∑ z ∈ U ×ˢ V,f (z.1-z.2+t))/(U.card*V.card) := by
    simpa only [w,add_comm t,mul_comm (massConv _ _ _)] using
      difference_distribution U V (fun z => f (z+t))
  rw [hsum,le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hu.card_pos)
    (Nat.cast_pos.mpr hv.card_pos))] at hhi
  exact ⟨t,by linarith only [hhi]⟩

theorem raise_grid_moment (D : BohrSet G) {A T X : Finset G}
    (ha : A.Nonempty) (ht : T.Nonempty) (hx : X.Nonempty) (hxD : X ⊆ D.carrier)
    {ε m L : ℝ} {s : ℕ} (hm : 0 < m)
    (hcost : 2*(D.carrier.card:ℝ)*(1+ε)^s ≤ X.card*L)
    (hhigh : L < avg438 X (fun x => (rowAvg438 A T x / (A.card*m))^s)) :
    2*(D.carrier.card:ℝ)*((1+ε)*m)^s ≤ ∑ x ∈ D.carrier, differenceMass A T x ^ s := by
  have hx' : 0 < (X.card:ℝ) := Nat.cast_pos.mpr hx.card_pos
  simp_rw [row_eq A T ha ht _ hm,div_pow] at hhigh
  rw [avg438,← sum_div,← div_eq_inv_mul,lt_div_iff₀ hx',lt_div_iff₀ (by positivity)] at hhigh
  rw [mul_pow,mul_assoc] 
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hxD (by
    intro i _ _
    apply pow_nonneg
    unfold differenceMass
    apply sum_nonneg
    intro j _
    simp only [uniformMass]
    split_ifs <;> positivity))
  linarith only [hhigh,mul_le_mul_of_nonneg_right hcost (pow_pos hm s).le]

#print axioms row_eq
#print axioms push_window
#print axioms raise_grid_moment

/-- The two grid branches: choose (R,s)=(2,9216 k²(p+1)) or (2k,kp).
    D is the source window, U,V are regular mixing windows inside it.
    A is the doubled target, Y the retained target, m the reciprocal target
    window size. T is not the successor; the output R' in Gain is regular. -/
theorem grid_gain569
    (D U V : BohrSet G) (hD : D.Regular) (hU : U.Regular) (hV : V.Regular)
    {δ τ : ℝ≥0} (hδ : 2*δ ≤ 1/(100*(max D.rank 1:ℕ):ℝ≥0))
    (hu : U.carrier ⊆ (D.dilate δ).carrier) (hv : V.carrier ⊆ (D.dilate δ).carrier)
    (hτ : τ ≤ 1/(100*(max U.rank 1:ℕ):ℝ≥0)) (hvu : V.carrier ⊆ (U.dilate τ).carrier)
    (A X Y : Finset G) (ha : A.Nonempty) (hx : X.Nonempty) (hy : Y.Nonempty)
    (hxD : X ⊆ D.carrier) {m ε L : ℝ} (hm : 0 < m) (he : 0 < ε) (he' : ε ≤ 1)
    (ha₁ : (A.card:ℝ)*m ≤ 1) (hy₁ : (Y.card:ℝ)*m ≤ 1)
    (hL : 1 ≤ L) (hla : Real.log ((A.card:ℝ)*m)⁻¹ ≤ L)
    (hly : Real.log ((Y.card:ℝ)*m)⁻¹ ≤ L)
    (R s p : ℕ) (hs : 1 ≤ s) (hs' : 8 * Real.log (32/ε) ≤ s*ε)
    (hcost : 2*(D.carrier.card:ℝ)*(1+ε)^s ≤ X.card*((2:ℝ)^((p:ℝ)/2)-1))
    (hgrid : (1 + ((2:ℝ)^((p:ℝ)/2)-1))^R <
      uniformGridRawMoment R s
        (Sub436Prefix435.normalized (Edge442 A X Y) ((A.card:ℝ)*m)⁻¹))
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hw : ∀ γ ∈ V.frequencies, ρ ≤ V.width γ) :
    ∃ T ⊆ Y, T.Nonempty ∧
      ((A.card:ℝ)*m)^R ≤ (T.card:ℝ)/Y.card ∧
      Real.log ((T.card:ℝ)*m)⁻¹ ≤ L + R*L ∧
      let ν := (ε*m*Real.sqrt ((A.card:ℝ)*T.card)/64).toNNReal
      let r := smoothingLength ν
      Gain A V ε m ρ ν (newRank L (L+R*L) ε s r) r := by
  have ha' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha.card_pos
  have hy' : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr hy.card_pos
  obtain ⟨_,_,_,T,_,hty,ht,_,hratio,_,hhigh⟩ :=
    grid_extract496 (R:=R) (s:=s) (p:=p) hx hy (mul_pos ha' hm) ha₁ hgrid
  have ht' : 0 < (T.card:ℝ) := Nat.cast_pos.mpr ht.card_pos
  have ht1 : (T.card:ℝ)*m ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card hty)) hm.le).trans hy₁
  have hl : Real.log ((T.card:ℝ)*m)⁻¹ ≤ L + R*L := by
    have hh := log_ratio_le496 (mul_pos ha' hm) hy' ht' hratio
    rw [show ((T.card:ℝ)*m)⁻¹ = ((Y.card:ℝ)*m)⁻¹ * (Y.card/T.card) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
    exact add_le_add hly (hh.trans (mul_le_mul_of_nonneg_left hla (by positivity)))
  have hh := raise_grid_moment D ha ht hx hxD hm hcost hhigh
  obtain ⟨t,htest⟩ := push_window D hD U.carrier V.carrier U.carrier_nonempty
    V.carrier_nonempty δ hδ hu hv (fun x => differenceMass A T x^s)
      (by
        intro x
        apply pow_nonneg
        apply sum_nonneg
        intro i _
        simp only [uniformMass]
        split_ifs <;> positivity) hh
  have hL' : 1 ≤ L + R*L :=
    hL.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
  exact ⟨T,hty,ht,hratio,hl,increment569 U V hU hV hτ hvu A T ha ht he he' hm ha₁ ht1
    hL hL' hla hl t s hs hs' htest ρ hρ hw⟩

#print axioms grid_gain569
end
end RootGrid569
