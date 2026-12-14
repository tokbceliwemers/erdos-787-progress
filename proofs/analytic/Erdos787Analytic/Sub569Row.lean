import Erdos787Analytic.Sub569Grid
import Erdos787Analytic.Sub562Rowcarrier

/- Row branch with real regular carriers, not arbitrary "gamma updates".
   Uses local_increment_of_discrepancy and lift_graph_gain of Ali Uyar
   (Open Math Agents PR 67851; Apache-2.0). -/
namespace RootRow569
open Finset Erdos787Beker RootRelative569 RootIncrement569 RootGrid569
open Erdos787Analytic Erdos787Analytic.Sub562Rowcarrier
open Erdos787Analytic.Sub439C2Audit Erdos787Analytic.Sub446Cor
open scoped NNReal Pointwise
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {P : ℕ} [NeZero P]
local notation "G" => ZMod P

theorem disc_eq (B A Y : Finset G) (hB : B.Nonempty)
    (ha : A.Nonempty) (hy : Y.Nonempty) (x : G) :
    discNorm442 B A Y {x} = differenceMass A Y x / (B.card:ℝ)⁻¹ := by
  have hb' := inv_pos.mpr (Nat.cast_pos.mpr hB.card_pos : (0:ℝ)<B.card)
  rw [← row_eq A Y ha hy x hb',disc_singleton497,rowAvg438]
  have hh : ∀ y : G, (if x+y ∈ A then ((A.card:ℝ)/B.card)⁻¹ else 0) =
      (if x+y ∈ A then (1:ℝ) else 0) * ((A.card:ℝ)/B.card)⁻¹ := by
    intro y; split <;> simp
  simp_rw [hh]
  rw [← Finset.sum_mul]
  simp only [div_eq_mul_inv]
  ring

theorem bad_gap (B A Y C : Finset G) (hb : B.Nonempty)
    (ha : A.Nonempty) (hy : Y.Nonempty) {ε : ℝ}
    (hbad : ∀ x ∈ C, discNorm442 B A Y {x} < 1-ε) :
    C.card * (ε / (B.card:ℝ)) ≤
      |∑ x ∈ C,(differenceMass A Y x - (B.card:ℝ)⁻¹)| := by
  have hb' := inv_pos.mpr (Nat.cast_pos.mpr hb.card_pos : (0:ℝ)<B.card)
  apply le_trans _ (neg_le_abs _)
  rw [← sum_neg_distrib,← nsmul_eq_mul,← Finset.sum_const]
  apply sum_le_sum
  intro x hx
  have h := hbad x hx
  rw [disc_eq B A Y hb ha hy,div_lt_iff₀ hb'] at h
  rw [div_eq_mul_inv]
  linarith

/-- The successor gives a density boost on either of the two *original*
    endpoints inside a new regular box, with controlled extra frequencies. -/
theorem row_gain569 (B D U V : BohrSet G)
    (hB : B.Regular) (hD : D.Regular) (hu : U.Regular) (hv : V.Regular)
    (A Y C : Finset G) (ha : A.Nonempty) (hy : Y.Nonempty) (hc : C.Nonempty)
    (hA : A ⊆ B.carrier) (hY : Y ⊆ B.carrier) (hC : C ⊆ D.carrier)
    (τ δ σ : ℝ≥0) (hτ : τ ≤ 1/(100*(max B.rank 1:ℕ):ℝ≥0))
    (hDB : D.carrier ⊆ (B.dilate τ).carrier)
    (hδ : 4*δ ≤ 1/(100*(max D.rank 1:ℕ):ℝ≥0))
    (hU : U.carrier ⊆ (D.dilate δ).carrier) (hV : V.carrier ⊆ (D.dilate δ).carrier)
    (hσ : σ ≤ 1/(100*(max U.rank 1:ℕ):ℝ≥0)) (hVU : V.carrier ⊆ (U.dilate σ).carrier)
    {ε α : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hdens : ∀ E ∈ [A,Y], α*B.carrier.card ≤ E.card)
    (hsmall : 200*((max B.rank 1:ℕ):ℝ)*τ ≤ ε*α/100)
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hwidth : ∀ γ ∈ V.frequencies, ρ ≤ V.width γ)
    (hbad : ∀ x ∈ C, discNorm442 B.carrier A Y {x} < 1-ε) :
    let m := (B.carrier.card:ℝ)⁻¹
    let e := ε/16
    ∃ E ∈ [A,Y], ∃ p : ℕ,
      (p:ℝ) ≤ 8*Real.log (32/e)/e + 8*(2+Real.log (2*D.carrier.card/(C.card:ℝ))/Real.log (5/4))/ε ∧
      let ν := (e*m*Real.sqrt ((E.card:ℝ)*E.card)/64).toNNReal
      let d' := momentRankBudget (E.card*m) (E.card*m) e p (smoothingLength ν)
      Gain E V e m ρ ν d' 1 := by
  intro m e
  obtain ⟨E,hE,p,hp,Δ,R,y,hΔ,hR,hf,hw,hl,x,hx⟩ :=
    local_increment_of_discrepancy B D U V hB hD hu hv A Y C ha hy hc hA hY hC
      τ δ σ hτ hDB hδ hU hV hσ hVU hε hε₁ hα hα₁ hdens hsmall ρ hρ hwidth
      (bad_gap B.carrier A Y C B.carrier_nonempty ha hy hbad)
  refine ⟨E,hE,p,hp,Δ,R,y,hΔ,hR,hf,hw,?_,x,?_⟩
  · apply le_trans _ hl
    apply div_le_div_of_nonneg_left zero_le (by positivity)
    gcongr; norm_num
  · rw [show e/2=ε/32 by unfold e;ring]
    exact hx

#print axioms bad_gap
#print axioms row_gain569

/-- Both local results feed this same one-density transition. No update to a
    vector of ambient subsets, and no need for the new centre to equal b. -/
theorem lift569 (s : LocalConfigurationSet G) (e : G ≃+ G) (B W : BohrSet G)
    (hf : W.frequencies = (pairedBohr s e).frequencies)
    (A : Finset G) (ha : A.Nonempty) (b : G)
    (hA : (∀ y ∈ A, y+b ∈ s.points) ∨ (∀ y ∈ A, e.symm y+b ∈ s.points))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hd : (1-ε/8)*s.density ≤ A.card * (B.carrier.card:ℝ)⁻¹)
    {ρ ν : ℝ≥0} (hρ : 0 < ρ) (hν : 0 < ν)
    {d r : ℕ} (hr : 0 < r)
    (hg : Gain A W ε (B.carrier.card:ℝ)⁻¹ ρ ν d r) :
    ∃ t : LocalConfigurationSet G, (∃ a, ∀ z ∈ t.points, z+a ∈ s.points) ∧
      (1+ε/4)*s.density ≤ t.density ∧
      ρ*ν/(160000000*r*(max W.rank 1:ℕ)^3*(2*(d:ℝ≥0)+1)) ≤ t.radius ∧
      ∃ Δ : Finset (AddCharacter G), Δ.card ≤ d ∧
        ∀ f ∈ t.ambient.frequencies, f ∈ Δ ∨ ∃ z ∈ s.ambient.frequencies,
          ∃ j : ℤ, -1 ≤ j ∧ j ≤ 1 ∧ f = ((frequencyPerm e)^j) z := by
  obtain ⟨Δ,R,y,hΔ,hR,hf',hw,hl,x,hx⟩ := hg
  rw [hf] at hf'
  have hB : 0 < (B.carrier.card:ℝ) := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
  have hm : (Fintype.card G:ℝ)⁻¹ < (1+ε/2) * (B.carrier.card:ℝ)⁻¹ := by
    exact lt_of_le_of_lt (inv_anti₀ hB (by exact_mod_cast card_le_univ B.carrier))
      (lt_mul_of_one_lt_left (by positivity) (by linarith))
  obtain ⟨t,ht,hgain,hyr,E,hE,hcov⟩ := lift_graph_gain s e R hR y
    (lt_of_lt_of_le (by positivity) hl) (fun γ _ => hw γ) Δ hf' A ha x b hm hx hA
  refine ⟨t,ht,?_,hyr.symm ▸ hl,E,hE.le.trans hΔ,hcov⟩
  apply le_trans _ hgain
  have h1 : 1 + ε/4 ≤ (1+ε/2)*(1-ε/8) := by
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he'),he]
  exact (mul_le_mul_of_nonneg_right h1 s.density_pos.le).trans (by
    rw [mul_assoc, mul_left_comm (A.card:ℝ)]
    exact mul_le_mul_of_nonneg_left hd (by positivity))

#print axioms lift569
end
end RootRow569
