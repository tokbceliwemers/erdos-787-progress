import Erdos787Analytic.Sub569Transfer
import Erdos787Analytic.Sub569Cost

/- Improved local moment increment with the loss r²/ε rather than (r/ε)².
   Uses Ali Uyar's local sifting & Bohr/Fourier lemmas (Apache-2.0; PR 67851)
   and the project's own complement sampler. No statement about WeightedAt. -/
namespace RootIncrement569
open Finset Erdos787Beker RootRelative569 RootTransfer569
open scoped Pointwise NNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {P : ℕ} [NeZero P]
local notation "G" => ZMod P

def Gain (A : Finset G) (W : BohrSet G) (ε m : ℝ) (ρ ν : ℝ≥0) (d r : ℕ) : Prop :=
  ∃ (Δ : Finset (AddCharacter G)) (R : BohrSet G) (ρ' : ℝ≥0),
    Δ.card ≤ d ∧ R.Regular ∧ R.frequencies = W.frequencies ∪ Δ ∧
    (∀ γ, R.width γ = ρ') ∧
    ρ*ν/(160000000 * r * (max W.rank 1 : ℕ)^3 * (2*(d:ℝ≥0)+1)) ≤ ρ' ∧
    ∃ x, (1+ε/2)*m ≤ massConv (uniformMass A) (uniformMass R.carrier) x

theorem gain_from_event
    (A B U D S : Finset G) (W C : BohrSet G) (T : Finset G) (z : G)
    (ha : A.Nonempty) (hb : B.Nonempty) (hu : U.Nonempty) (hd : D.Nonempty)
    (hc : C.Regular) (hf : C.frequencies = W.frequencies)
    (ht : T ⊆ C.carrier) (hz : z ∈ T)
    {ε m : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m)
    (hamb : m*Real.sqrt ((A.card:ℝ)*B.card) ≤ 1)
    (hsp : ∀ x ∈ S, (1 + 3*ε/4)*m ≤ differenceMass A B x)
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (d : ℕ) (hbound : spectralDimension C T ≤ d)
    (ν : ℝ≥0) (hn : (ν:ℝ) = ε*m*Real.sqrt ((A.card:ℝ)*B.card)/64)
    (r : ℕ) (hr : r = smoothingLength ν)
    (hw : ∀ γ ∈ C.frequencies, ρ/(400*(max W.rank 1:ℕ)*r) ≤ C.width γ)
    (hs : 1-ε/8 ≤ ∑ x ∈ S, smoothMass (uniformMass (-z +ᵥ T))
       (massConv (uniformMass D) (uniformMass U)) r x) :
    Gain A W ε m ρ ν d r := by
  classical
  let v := Real.sqrt ((A.card:ℝ)*B.card)
  have hv : 0 < v := Real.sqrt_pos_of_pos
    (mul_pos (Nat.cast_pos.mpr ha.card_pos) (Nat.cast_pos.mpr hb.card_pos))
  have hn₀ : 0 < (ν:ℝ) := by rw [hn]; exact div_pos (mul_pos (mul_pos he hm) hv) (by norm_num)
  have hn₁ : (ν:ℝ) ≤ 1 := by
    rw [hn, mul_assoc ε m]
    linarith only [mul_le_mul_of_nonneg_left hamb he.le,he']
  obtain ⟨hr',hpow⟩ := smoothingLength_spec hn₀ hn₁
  rw [← hr] at hr' hpow
  have hr1 : 1 ≤ (r:ℝ≥0) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr'
  have hd1 : (1:ℝ≥0) ≤ (max W.rank 1:ℕ) := by exact_mod_cast le_max_right W.rank 1
  have hsmall : ρ/(400*(max W.rank 1:ℕ)*r) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact hρ.trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd1) hr1)
  have ht' : T.Nonempty := ⟨z,hz⟩
  obtain ⟨Δ,R,w,hΔ,hF,hR,hW,hlo,hphase⟩ := regular_spectral_refinement C hc T ht' ht
    _ ν hsmall hw (by exact_mod_cast hn₁)
  rw [hf] at hF
  refine ⟨Δ,R,w,hΔ.trans hbound,hR,hF,hW,?_,?_⟩
  · rw [show C.rank = W.rank from congrArg Finset.card hf] at hlo
    apply le_trans _ hlo
    rw [show ρ/(400*(max W.rank 1:ℕ)*r)*ν/
         (400000*(max W.rank 1:ℕ)^2*(2*(spectralDimension C T:ℝ≥0)+1)) =
         ρ*ν/(160000000*r*(max W.rank 1:ℕ)^3*(2*(spectralDimension C T:ℝ≥0)+1))
         by rw [div_mul_eq_mul_div, div_div]; ring]
    gcongr
  · let X := -z +ᵥ T
    let w0 := massConv (uniformMass D) (uniformMass U)
    have hx : X.Nonempty := ⟨0,mem_vadd_finset.mpr ⟨z,hz,by simp⟩⟩
    have pu := probability_set_mass U hu
    have pd := probability_set_mass D hd
    have pw := massConv_probability _ _ pd.1 pu.1 pd.2 pu.2
    obtain ⟨ps,pm⟩ := smooth_probability X hx w0 pw.1 pw.2 r
    apply density_gain_of_smoothed_pairing _ (uniformMass B) (uniformMass A)
      R.carrier S R.carrier_nonempty ps (probability_set_mass B hb).1
      (probability_set_mass A ha).1 pm (probability_set_mass B hb).2 he he' hm.le hs hsp
    intro t htR
    have hshift (k : G) (hk : 1/2 ≤ ‖ZMod.dft (fun x => (uniformMass X x:ℂ)) k‖) :
        ‖ZMod.stdAddChar (k*t) - 1‖ ≤ (ν:ℝ) := by
      unfold X at hk
      rw [dft_translated_weight T] at hk
      have hh := hphase t htR (ZMod.stdAddChar.mulShift k) (by
        simp only [AddChar.mulShift_apply]
        linarith [(le_div_iff₀ (Nat.cast_pos.mpr ht'.card_pos : (0:ℝ)<T.card)).mp hk])
      simpa only [AddChar.mulShift_apply,norm_sub_rev] using hh
    apply (smoothed_pairing_variation A B X w0 pw.1 pw.2 r t hn₀.le hshift).trans
    apply (div_le_iff₀ hv).mpr
    unfold v
    linarith only [hn,hpow]

#print axioms gain_from_event

/-- Same shifted moment data as Uyar's density_increment_of_shifted_difference_moment,
    plus explicit upper bounds L₁,L₂ on the two log losses. No prime hypothesis. -/
theorem increment569
    (V W : BohrSet G) (hV : V.Regular) (hW : W.Regular)
    {τ : ℝ≥0} (ht : τ ≤ 1/(100*(max V.rank 1 : ℕ):ℝ≥0))
    (hnarrow : W.carrier ⊆ (V.dilate τ).carrier)
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty)
    {ε m L₁ L₂ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 0 < m)
    (ha₁ : (A.card:ℝ)*m ≤ 1) (hb₁ : (B.card:ℝ)*m ≤ 1)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hl₁ : Real.log ((A.card:ℝ)*m)⁻¹ ≤ L₁) (hl₂ : Real.log ((B.card:ℝ)*m)⁻¹ ≤ L₂)
    (t : G) (p : ℕ) (hp : 1 ≤ p) (hp' : 8 * Real.log (32/ε) ≤ p*ε)
    (htest : V.carrier.card*(W.carrier.card:ℝ)*((1+ε)*m)^p ≤
      ∑ q ∈ V.carrier ×ˢ W.carrier, differenceMass A B (q.1-q.2+t)^p)
    (ρ : ℝ≥0) (hρ : ρ ≤ 1) (hw : ∀ γ ∈ W.frequencies, ρ ≤ W.width γ) :
    let ν := (ε*m*Real.sqrt ((A.card:ℝ)*B.card)/64).toNNReal
    let r := smoothingLength ν
    Gain A W ε m ρ ν (newRank L₁ L₂ ε p r) r := by
  classical
  intro ν r
  have ha0 : 0 < (A.card:ℝ) := Nat.cast_pos.mpr ha.card_pos
  have hb0 : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hb.card_pos
  have hv0 : 0 < (V.carrier.card:ℝ) := Nat.cast_pos.mpr V.carrier_nonempty.card_pos
  have hw0 : 0 < (W.carrier.card:ℝ) := Nat.cast_pos.mpr W.carrier_nonempty.card_pos
  have hamb : m*Real.sqrt ((A.card:ℝ)*B.card) ≤ 1 := by
    rw [← Real.sqrt_sq hm.le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_one.mpr
    rw [show m^2*((A.card:ℝ)*B.card) = (A.card*m)*(B.card*m) by ring]
    exact (mul_le_mul_of_nonneg_right ha₁ (by positivity)).trans (by simpa)
  have hv : (ν:ℝ) = ε*m*Real.sqrt ((A.card:ℝ)*B.card)/64 :=
    Real.coe_toNNReal _ (by positivity)
  have hr : r ≠ 0 := (smoothingLength_spec (ν:=(ν:ℝ)) (by rw [hv]; positivity) (by
    rw [hv,mul_assoc ε m]
    linarith only [he',mul_le_mul_of_nonneg_left hamb he.le])).1
  obtain ⟨U,hU,T,hT,S,_,h₁,h₂,hgood,hsp⟩ := sift_difference_moment A (t +ᵥ B)
    V.carrier W.carrier ha (by simpa using hb) V.carrier_nonempty W.carrier_nonempty
    hm he he' p (sifting_power_threshold he he' p hp')
    (by simpa only [differenceMass_shift] using htest)
  rw [card_vadd_finset] at h₂
  have hu : U.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h₁.le))
  have hd : (-T).Nonempty := by
    have h : T.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h₂.le))
    simpa using h
  have hneg : -T ⊆ W.carrier := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
    exact BohrSet.neg_mem_iff.mpr (hT hy)
  obtain ⟨C,F,z,hC,hf,hw',hF,hz,hlog,hs⟩ :=
    smoothed_event hV hW ht hnarrow hu hd hU hneg he hgood r hr ρ hw
  have hdim : spectralDimension C F ≤ newRank L₁ L₂ ε p r := by
    apply rank_le he he' hp (Nat.one_le_iff_ne_zero.mpr hr) (mul_pos ha0 hm) (mul_pos hb0 hm)
      hL₁ hL₂ hl₁ hl₂ _ _ hlog
    · rw [le_div_iff₀ hv0]; linarith only [h₁]
    · rw [card_neg,le_div_iff₀ hw0]; linarith only [h₂]
  apply gain_from_event A (t +ᵥ B) U (-T) S W C F z ha (by simpa using hb)
    hu hd hC hf hF hz he he' hm _ hsp ρ hρ _ hdim ν _ r rfl hw' hs
  · simpa only [card_vadd_finset] using hamb
  · simpa only [card_vadd_finset] using hv

#print axioms increment569
end
end RootIncrement569
