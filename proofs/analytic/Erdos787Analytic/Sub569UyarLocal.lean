-- Ali Uyar, Open Math Agents PR 67851, Apache-2.0. Local adaptation: Mathlib-only excerpt for #787. https://raw.githubusercontent.com/lefttosolve2/open-math-agents/20ddfb0969ef8c26d90a3da129e9896a628ed338/proofs/Erdos787.erdos_787.variants.beker.lean
import Mathlib
/-!
The integer model, ordered slices, peeling, Ruzsa model, valuation pruning, BSG,
and extraction estimates adapt Apache-2.0 Open Math Agents references
Erdos787.erdos_787.variants.sanders.lean and Erdos787.erdos_787.variants.integers.lean.
Bohr regularity, sampling and local spectrum helpers adapt the Apache-2.0
Erdos3.erdos_3.variants.kelley_meka.lean. Further provenance is recorded below.
The extraction threshold follows A. Beker, arXiv:2501.10203, Section 4.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Erdos787Beker
open Finset Filter
open scoped Pointwise Combinatorics.Additive


-- Adapted to Lean 4.36: arguments of Holder, toReal_eLpNorm, prod_le_one₀; exposing a few helper lemmas for proof composition.





















































































































































































































































































































































































































































































































































































































































































































































































































































































def HasConfiguration {G:Type*} [Add G] (k:ℕ) (A:Finset G):Prop :=
 ∃ S⊆A,S.card=k ∧ ∀ x∈S,∀ y∈S,x ≠ y → ∃ z∈A,x+y=z+z
















































































































































def CyclicDensityEstimate:Prop :=
 ∃ C:ℝ,0<C ∧ ∀ k:ℕ,2≤k → ∀ P:ℕ,P.Prime→2<P →
   ∀ T:Finset (ZMod P),T.Nonempty → ¬ HasConfiguration k T →
   (P:ℝ)≤Real.exp (C*(k:ℝ) ^ 68*Real.log (2*P/(T.card:ℝ)) ^ 16)

































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































theorem frequency_rank_bound {F:Type*} [DecidableEq F]
   (shift:ℤ→F→F) (hzero:∀ x,shift 0 x=x)
   (hadd:∀ i j x,shift i (shift j x) = shift (i+j) x)
   (Γ Δ:ℕ→Finset F) (hstart:Γ 0⊆Δ 0)
   (hstep:∀ n,∀ x∈Γ (n+1),x∈Δ (n+1) ∨
     ∃ y∈Γ n,∃ j:ℤ,-1≤j∧j≤1∧x = shift j y)
   (t D:ℕ) (hD:∀ r≤t,(Δ r).card≤D) :
   (Γ t).card≤(2*t+1)*(t+1)*D:=by
 have cover (n:ℕ) (x:F) (hx:x∈Γ n) :
     ∃ r≤n,∃ y∈Δ r,∃ a:ℤ,-(n:ℤ)≤a∧a≤n∧x = shift a y:=by
   induction n generalizing x with
   | zero => exact ⟨0,le_rfl,x,hstart hx,0,by simp,by simp,(hzero x).symm⟩
   | succ n ih =>
     rcases hstep n x hx with hnew | ⟨u,hu,j,hj₁,hj₂,rfl⟩
     · exact ⟨n+1,le_rfl,x,hnew,0,by omega,by omega,(hzero x).symm⟩
     · obtain ⟨r,hr,y,hy,a,ha₁,ha₂,rfl⟩:=ih u hu
       exact ⟨r,by omega,y,hy,j+a,by omega,by omega,hadd _ _ _⟩
 let seeds:=(Finset.range (t+1)).biUnion Δ
 let shifts:=Finset.Icc (-(t:ℤ)) (t:ℤ)
 have hΓ:Γ t⊆(shifts ×ˢ seeds).image (fun p => shift p.1 p.2):=by
   intro x hx
   obtain ⟨r,hr,y,hy,a,ha₁,ha₂,rfl⟩:=cover t x hx
   exact Finset.mem_image.mpr ⟨(a,y),Finset.mem_product.mpr
     ⟨Finset.mem_Icc.mpr ⟨ha₁,ha₂⟩,Finset.mem_biUnion.mpr
       ⟨r,Finset.mem_range.mpr (by omega),hy⟩⟩,rfl⟩
 have hseeds:seeds.card≤(t+1)*D:=by
   refine Finset.card_biUnion_le.trans ?_
   calc ∑ r∈Finset.range (t+1),(Δ r).card ≤ ∑ _r∈Finset.range (t+1),D :=
          Finset.sum_le_sum (fun r hr => hD r (by have:=Finset.mem_range.mp hr; omega))
        _=_:=by simp
 have hshifts:shifts.card=2*t+1:=by
   dsimp [shifts]
   rw [Int.card_Icc]
   omega
 have hcard:=(Finset.card_le_card hΓ).trans Finset.card_image_le
 rw [Finset.card_product,hshifts] at hcard
 rw [mul_assoc]
 exact hcard.trans (Nat.mul_le_mul_left _ hseeds)
theorem collision_count {G:Type*} [Fintype G] (k:ℕ) (T:Finset (Fin k→G))
   (hbad:∀ x∈T,¬ Function.Injective x) :
   T.card≤k*(k-1)*Fintype.card G ^ (k-1):=by
 classical
 let pairs:=(Finset.univ:Finset (Fin k)).offDiag
 let equalAt (p:Fin k × Fin k):=T.filter (fun x => x p.1=x p.2)
 have hcover:T⊆pairs.biUnion equalAt:=by
   intro x hx
   obtain ⟨i,j,he,hn⟩:=Function.not_injective_iff.mp (hbad x hx)
   exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_offDiag.mpr
     ⟨Finset.mem_univ _,Finset.mem_univ _,hn⟩,Finset.mem_filter.mpr ⟨hx,he⟩⟩
 have hbound (p:Fin k × Fin k) (hp:p∈pairs) :
     (equalAt p).card≤Fintype.card G ^ (k-1):=by
   let drop (x:Fin k→G) (i:{i:Fin k // i ≠ p.2}):=x i
   have hdrop:Set.InjOn drop (equalAt p:Set (Fin k→G)):=by
     intro x hx y hy he
     have ha:=(Finset.mem_filter.mp hx).2
     have hb:=(Finset.mem_filter.mp hy).2
     funext i
     by_cases hi:i=p.2
     · subst i
       exact ha.symm.trans ((congrFun he ⟨p.1,(Finset.mem_offDiag.mp hp).2.2⟩).trans hb)
     · exact congrFun he ⟨i,hi⟩
   have hh:=Finset.card_le_univ ((equalAt p).image drop)
   rw [Finset.card_image_of_injOn hdrop] at hh
   simpa [Fintype.card_fun,Fintype.card_subtype_compl] using hh
 calc T.card≤(pairs.biUnion equalAt).card:=Finset.card_le_card hcover
      _ ≤ ∑ p∈pairs,(equalAt p).card:=Finset.card_biUnion_le
      _ ≤ ∑ _p∈pairs,Fintype.card G ^ (k-1):=Finset.sum_le_sum hbound
      _=_:=by simp [pairs,Finset.offDiag_card,Nat.mul_sub_left_distrib]
theorem configuration_count_le {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (k:ℕ) (A:Finset G) (hno:¬ HasConfiguration k A)
   (T:Finset (Fin k→G)) (hgen:∀ x∈T,∀ i,x i∈A)
   (hmid:∀ x∈T,∀ i j,i ≠ j → ∃ z∈A,x i+x j=z+z) :
   T.card≤k*(k-1)*Fintype.card G ^ (k-1):=by
 classical
 apply collision_count
 intro x hx hinj
 apply hno
 refine ⟨Finset.univ.image x,?_,?_,?_⟩
 · intro a ha
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
   exact hgen x hx i
 · simp [Finset.card_image_of_injective _ hinj]
 · intro a ha b hb hne
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
   exact hmid x hx i j (fun h => hne (congrArg x h))
end Erdos787Beker
namespace Erdos787Beker
open Finset
theorem degree_tail_of_moment {X:Type*} [Fintype X] [Nonempty X]
   (f:X→ℝ) {a δ:ℝ} {p:ℕ} (hp:0<p)
   (ha:0<a) (ha₁:a≤1) (hδ:0<δ)
   (hf:∀ x,0≤f x∧f x≤1)
   (hmoment:(δ*a)^p*Fintype.card X ≤ ∑ x,|f x-a|^p) :
   ∃ S:Finset X,
     ((δ*a)^p*Fintype.card X/4≤S.card ∧ ∀ x∈S,(1+δ/4)*a≤f x) ∨
     (δ^p*Fintype.card X/4≤S.card ∧ ∀ x∈S,f x≤(1-δ/4)*a):=by
 classical
 let H:=univ.filter (fun x => (1+δ/4)*a≤f x)
 let L:=univ.filter (fun x => f x≤(1-δ/4)*a)
 by_cases hH:(δ*a)^p*Fintype.card X/4≤H.card
 · exact ⟨H,Or.inl ⟨hH,fun _ hx => (mem_filter.mp hx).2⟩⟩
 by_cases hL:δ^p*Fintype.card X/4≤L.card
 · exact ⟨L,Or.inr ⟨hL,fun _ hx => (mem_filter.mp hx).2⟩⟩
 let t:=δ*a/4
 have ht:0≤t:=by dsimp [t]; positivity
 have hpoint (x:X) :
     |f x-a|^p≤(if x∈H then (1:ℝ) else 0) +
       (if x∈L then a^p else 0)+t^p:=by
   obtain ⟨h0,h1⟩:=hf x
   by_cases hi:x∈H
   · rw [if_pos hi]
     have hab:|f x-a| ≤ 1:=abs_le.mpr ⟨by linarith,by linarith⟩
     have hb:=pow_le_one₀ (abs_nonneg _) hab (n:=p)
     split_ifs <;> linarith [pow_nonneg ha.le p,pow_nonneg ht p]
   · rw [if_neg hi,zero_add]
     by_cases lo:x∈L
     · rw [if_pos lo]
       have he:=(mem_filter.mp lo).2
       have hh:|f x-a| ≤ a:=abs_le.mpr ⟨by linarith,by nlinarith⟩
       exact (pow_le_pow_left₀ (abs_nonneg _) hh _).trans (le_add_of_nonneg_right (pow_nonneg ht p))
     · rw [if_neg lo,zero_add]
       have hh:f x<(1+δ/4)*a:=lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
       have hl:(1-δ/4)*a<f x:=lt_of_not_ge (fun h => lo (mem_filter.mpr ⟨mem_univ _,h⟩))
       apply pow_le_pow_left₀ (abs_nonneg _)
       dsimp [t]
       exact abs_le.mpr ⟨by linarith,by linarith⟩
 have hs:=Finset.sum_le_sum (s:=univ) (fun x _ => hpoint x)
 simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
   nsmul_eq_mul,card_univ,mul_one] at hs
 have hpow:(4:ℝ)≤4^p:=by simpa using (pow_le_pow_right₀ (by norm_num:1≤(4:ℝ)) hp)
 have hmid:t^p≤(δ*a)^p/4:=by
   dsimp [t]
   rw [div_pow]
   exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow
 have hLow:=mul_lt_mul_of_pos_right (lt_of_not_ge hL) (pow_pos ha p)
 have hHigh:=lt_of_not_ge hH
 have hc:=mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg (Fintype.card X) (α:=ℝ))
 rw [mul_pow] at hHigh hc hmoment
 nlinarith only [hs,hmoment,hLow,hHigh,hc]
end Erdos787Beker
/-
The Bohr-set regularity and packing proofs below are adapted from the Apache-2.0
Open Math Agents Kelley–Meka reference for Erdős 3,based on plby/lean-proofs
(commit 8822f7dd),YaelDillies/LeanAPAP and AddCombi. We use additive circle
characters and allow a width for each frequency.
-/
section
open scoped BigOperators
namespace Erdos787Beker
open Finset
abbrev AddCharacter (G:Type*) [AddCommGroup G]:=G→+ AddCircle (1:ℝ)
structure BohrSet (G:Type*) [AddCommGroup G] where
 frequencies:Finset (AddCharacter G)
 width:AddCharacter G→NNReal
namespace BohrSet
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H]
def rank (B:BohrSet G):ℕ:=B.frequencies.card
def dilate (B:BohrSet G) (t:NNReal):BohrSet G where
 frequencies:=B.frequencies
 width γ:=t*B.width γ
@[simp] lemma dilate_frequencies (B:BohrSet G) (t:NNReal) :
  (B.dilate t).frequencies=B.frequencies:=rfl
@[simp] lemma dilate_width (B:BohrSet G) (t:NNReal) (γ:AddCharacter G) :
  (B.dilate t).width γ=t*B.width γ:=rfl
@[simp] lemma dilate_rank (B:BohrSet G) (t:NNReal) :
  (B.dilate t).rank=B.rank:=rfl
@[simp] lemma dilate_one (B:BohrSet G):B.dilate 1=B:=by
 cases B
 simp[dilate]
@[simp] lemma dilate_dilate (B:BohrSet G) (s t:NNReal) :
  (B.dilate s).dilate t=B.dilate (t*s):=by
 cases B
 simp[dilate,mul_assoc]
noncomputable def carrier [Fintype G] (B:BohrSet G):Finset G:=by
 classical
 exact Finset.univ.filter fun x ↦
  ∀ γ∈B.frequencies,‖γ x‖ ≤(B.width γ:ℝ)
@[simp] lemma mem_carrier [Fintype G] (B:BohrSet G) (x:G) :
  x∈B.carrier↔ ∀ γ∈B.frequencies,‖γ x‖ ≤(B.width γ:ℝ):=by
 classical
 simp[carrier]
lemma zero_mem [Fintype G] (B:BohrSet G):0∈B.carrier:=by
 rw[mem_carrier]
 intro γ hfreq
 simp
lemma carrier_nonempty [Fintype G] (B:BohrSet G):B.carrier.Nonempty :=
 ⟨0,B.zero_mem⟩
lemma neg_mem_iff [Fintype G] {B:BohrSet G} {x:G} :
  -x∈B.carrier↔x∈B.carrier:=by
 simp only[mem_carrier]
 constructor<;>intro hx γ hfreq
 ·simpa only[map_neg,norm_neg] using hx γ hfreq
 ·simpa only[map_neg,norm_neg] using hx γ hfreq
lemma carrier_mono [Fintype G] {B:BohrSet G} {s t:NNReal} (pA:s≤t) :
  (B.dilate s).carrier⊆(B.dilate t).carrier:=by
 intro x hx
 rw[mem_carrier] at hx ⊢
 intro γ hfreq
 have d5:(s:ℝ)*(B.width γ:ℝ) ≤
   (t:ℝ)*(B.width γ:ℝ):=by
  gcongr
 exact(hx γ hfreq).trans d5
lemma add_mem_dilate [Fintype G] {B:BohrSet G} {s t:NNReal} {x y:G}
  (hx:x∈(B.dilate s).carrier) (hy:y∈(B.dilate t).carrier) :
  x+y∈(B.dilate (s+t)).carrier:=by
 rw[mem_carrier] at hx hy ⊢
 intro γ hfreq
 rw[map_add]
 calc
  ‖γ x+γ y‖ ≤ ‖γ x‖ + ‖γ y‖ :=norm_add_le _ _
  _≤(s:ℝ)*(B.width γ:ℝ)+(t:ℝ)*(B.width γ:ℝ) :=
   add_le_add (hx γ hfreq) (hy γ hfreq)
  _=((s+t:NNReal):ℝ)*(B.width γ:ℝ):=by
   push_cast
   ring
lemma sub_mem_dilate [Fintype G] {B:BohrSet G} {s t:NNReal} {x y:G}
  (hx:x∈(B.dilate s).carrier) (hy:y∈(B.dilate t).carrier) :
  x-y∈(B.dilate (s+t)).carrier:=by
 rw[sub_eq_add_neg]
 exact add_mem_dilate hx (neg_mem_iff.mpr hy)
noncomputable def map (B:BohrSet G) (e:G ≃+ H):BohrSet H:=by
 classical
 exact
   { frequencies:=B.frequencies.image fun γ↦γ.comp e.symm.toAddMonoidHom
     width:=fun δ↦B.width (δ.comp e.toAddMonoidHom) }
@[simp] lemma map_width (B:BohrSet G) (e:G ≃+ H) (δ:AddCharacter H) :
    (B.map e).width δ=B.width (δ.comp e.toAddMonoidHom):=by
  classical
  simp[map]
@[simp] lemma mem_map_frequencies (B:BohrSet G) (e:G ≃+ H) (δ:AddCharacter H) :
  δ∈(B.map e).frequencies ↔
   ∃ γ∈B.frequencies,γ.comp e.symm.toAddMonoidHom=δ:=by
 classical
 simp[map]
private lemma comp_injective (e:G ≃+ H) :
  Function.Injective (fun γ:AddCharacter G↦γ.comp e.symm.toAddMonoidHom):=by
 intro γ δ h
 ext x
 have hx:=DFunLike.congr_fun h (e x)
 simpa using hx
@[simp] lemma rank_map (B:BohrSet G) (e:G ≃+ H) :
  (B.map e).rank=B.rank:=by
 classical
 rw[rank,rank,map]
 exact Finset.card_image_iff.mpr (comp_injective e).injOn
private lemma map_width_comp (B:BohrSet G) (e:G ≃+ H)
  (γ:AddCharacter G) :
  (B.map e).width (γ.comp e.symm.toAddMonoidHom)=B.width γ:=by
 change B.width ((γ.comp e.symm.toAddMonoidHom).comp e.toAddMonoidHom)=B.width γ
 apply congrArg B.width
 ext x
 simp
@[simp] lemma map_mem_carrier [Fintype G] [Fintype H]
  (B:BohrSet G) (e:G ≃+ H) (x:G) :
  e x∈(B.map e).carrier↔x∈B.carrier:=by
 classical
 rw[mem_carrier,mem_carrier]
 constructor
 ·intro hx γ hfreq
  have CQ:γ.comp e.symm.toAddMonoidHom∈(B.map e).frequencies:=by
   exact mem_map_frequencies B e _ |>.mpr ⟨γ,hfreq,rfl⟩
  have hh:=hx (γ.comp e.symm.toAddMonoidHom) CQ
  rw[map_width_comp] at hh
  have Aq:(γ.comp e.symm.toAddMonoidHom) (e x)=γ x:=by simp
  rwa[Aq] at hh
 ·intro hx δ Ca
  rcases (mem_map_frequencies B e δ).mp Ca with ⟨γ,hfreq,rfl⟩
  rw[map_width_comp]
  have Aq:(γ.comp e.symm.toAddMonoidHom) (e x)=γ x:=by simp
  rw[Aq]
  exact hx γ hfreq
@[simp] lemma card_map [Fintype G] [Fintype H]
  (B:BohrSet G) (e:G ≃+ H) :
  (B.map e).carrier.card=B.carrier.card:=by
 classical
 symm
 apply Finset.card_bijective e e.bijective
 intro x
 exact(map_mem_carrier B e x).symm
noncomputable def doublingEquiv (N:ℕ) (hN:Odd N):ZMod N ≃+ ZMod N:=by
 let f:ZMod N→+ ZMod N :=
   { toFun:=fun x↦x+x
     map_zero':=by simp
     map_add':=by
       intro x y
       abel }
 have K6:IsUnit (2:ZMod N) :=
   (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.mpr hN)
 have Ht:Function.Bijective (fun x:ZMod N↦(2:ZMod N)*x) :=
   IsUnit.isUnit_iff_mulLeft_bijective.mp K6
 have M0:Function.Bijective f:=by
   simpa only[f,AddMonoidHom.coe_mk,ZeroHom.coe_mk,two_mul] using Ht
 exact AddEquiv.ofBijective f M0
@[simp] lemma doublingEquiv_apply (N:ℕ) (hN:Odd N) (x:ZMod N) :
  doublingEquiv N hN x=x+x:=by
 simp[doublingEquiv]
@[simp] lemma card_double (N:ℕ) [NeZero N] (hN:Odd N)
  (B:BohrSet (ZMod N)) :
  (B.map (doublingEquiv N hN)).carrier.card=B.carrier.card :=
 card_map B (doublingEquiv N hN)
end BohrSet
end Erdos787Beker
end
namespace Erdos787Beker
open Finset
noncomputable section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def uniformMass (A:Finset G) (x:G):ℝ :=
 if x∈A then (#A:ℝ)⁻¹ else 0
end
end Erdos787Beker
section
open Finset
open scoped BigOperators NNReal symmDiff
namespace Erdos787Beker
namespace BohrSet
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def Regular (B:BohrSet G):Prop :=
 let d:ℕ:=max B.rank 1
 ∀ stepSize:ℝ≥0,
  stepSize≤1/(100*(d:ℝ≥0)) →
   (1-100*(d:ℝ)*(stepSize:ℝ))*(B.carrier.card:ℝ) ≤
     ((B.dilate (1-stepSize)).carrier.card:ℝ) ∧
   ((B.dilate (1+stepSize)).carrier.card:ℝ) ≤
     (1+100*(d:ℝ)*(stepSize:ℝ))*(B.carrier.card:ℝ)
omit [DecidableEq G] in
lemma regular_dilate_iff (B:BohrSet G) (scale:ℝ≥0) :
  (B.dilate scale).Regular ↔
   let d:ℕ:=max B.rank 1
   ∀ stepSize:ℝ≥0,
    stepSize≤1/(100*(d:ℝ≥0)) →
     (1-100*(d:ℝ)*(stepSize:ℝ)) *
        ((B.dilate scale).carrier.card:ℝ) ≤
       ((B.dilate ((1-stepSize)*scale)).carrier.card:ℝ) ∧
     ((B.dilate ((1+stepSize)*scale)).carrier.card:ℝ) ≤
       (1+100*(d:ℝ)*(stepSize:ℝ)) *
        ((B.dilate scale).carrier.card:ℝ):=by
 simp[Regular,mul_comm]
noncomputable def translateSet (A:Finset G) (t:G):Finset G :=
 A.map (Equiv.addRight t).toEmbedding
omit [DecidableEq G] [Fintype G] in
@[simp] lemma mem_translateSet {A:Finset G} {t x:G} :
  x∈translateSet A t↔x-t∈A:=by
 simp[translateSet,sub_eq_add_neg]
lemma translate_symmDiff_subset
  {B:BohrSet G} {scale eta:ℝ≥0} (fC:eta≤ scale) {t:G}
  (ht:t∈(B.dilate eta).carrier) :
  (translateSet (B.dilate scale).carrier t) ∆ (B.dilate scale).carrier ⊆
   (B.dilate (scale+eta)).carrier \ (B.dilate (scale-eta)).carrier:=by
 intro x hx
 rw[Finset.mem_symmDiff] at hx
 rw[Finset.mem_sdiff]
 constructor
 ·rcases hx with hx | hx
  ·rw[mem_translateSet] at hx
   have Ay:=add_mem_dilate hx.1 ht
   simpa using Ay
  ·exact carrier_mono (le_add_of_nonneg_right (by positivity)) hx.1
 ·intro oG
  have zM:x∈(B.dilate scale).carrier:=by
   exact carrier_mono (tsub_le_self) oG
  have Jk:x-t∈(B.dilate scale).carrier:=by
   have eY: -t∈(B.dilate eta).carrier:=neg_mem_iff.mpr ht
   have xq:=add_mem_dilate oG eY
   rw [tsub_add_cancel_of_le fC] at xq
   simpa only [sub_eq_add_neg] using xq
  have xr:x∈translateSet (B.dilate scale).carrier t:=by
   rwa[mem_translateSet]
  rcases hx with hx | hx
  ·exact hx.2 zM
  ·exact hx.2 xr
lemma card_translate_symmDiff_le
  {B:BohrSet G} {scale eta:ℝ≥0} (fC:eta≤ scale) {t:G}
  (ht:t∈(B.dilate eta).carrier) :
  ((translateSet (B.dilate scale).carrier t) ∆
    (B.dilate scale).carrier).card ≤
   (B.dilate (scale+eta)).carrier.card -
    (B.dilate (scale-eta)).carrier.card:=by
 have sj :
   (B.dilate (scale-eta)).carrier ⊆
    (B.dilate (scale+eta)).carrier :=
  carrier_mono ((tsub_le_self).trans (le_add_of_nonneg_right (by positivity)))
 calc
  ((translateSet (B.dilate scale).carrier t) ∆
    (B.dilate scale).carrier).card ≤
    ((B.dilate (scale+eta)).carrier \
     (B.dilate (scale-eta)).carrier).card :=
   Finset.card_le_card (translate_symmDiff_subset fC ht)
  _=(B.dilate (scale+eta)).carrier.card -
    (B.dilate (scale-eta)).carrier.card :=
   Finset.card_sdiff_of_subset sj
lemma sum_abs_translate_sub
  (A:Finset G) (t:G) :
  ∑ x:G,|uniformMass A (x-t)-uniformMass A x| =
   (((translateSet A t) ∆ A).card:ℝ)/(A.card:ℝ):=by
 have gX (x:G) :
   |uniformMass A (x-t)-uniformMass A x| =
    if x∈(translateSet A t) ∆ A then (A.card:ℝ)⁻¹ else 0:=by
  by_cases Ay:x-t∈A<;>by_cases hx:x∈A <;>
   simp[uniformMass,Finset.mem_symmDiff,mem_translateSet,
    Ay,hx,abs_of_nonneg]
 simp_rw[gX]
 rw[←Finset.sum_filter]
 simp[div_eq_mul_inv]
lemma translate_variation_le
  {B:BohrSet G} {scale eta:ℝ≥0} (fC:eta≤ scale) {t:G}
  (ht:t∈(B.dilate eta).carrier) :
  ∑ x:G,
    |uniformMass (B.dilate scale).carrier (x-t) -
     uniformMass (B.dilate scale).carrier x| ≤
   (((B.dilate (scale+eta)).carrier.card -
    (B.dilate (scale-eta)).carrier.card:ℕ):ℝ) /
     ((B.dilate scale).carrier.card:ℝ):=by
 rw[sum_abs_translate_sub]
 rw[div_eq_mul_inv,div_eq_mul_inv]
 gcongr
 exact_mod_cast card_translate_symmDiff_le fC ht
lemma regular_translate_variation
  {B:BohrSet G} (dF:B.Regular) {stepSize:ℝ≥0}
  (dy:stepSize≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
  {t:G} (ht:t∈(B.dilate stepSize).carrier) :
  ∑ x:G,
    |uniformMass B.carrier (x-t) -
     uniformMass B.carrier x| ≤
   200*((max B.rank 1:ℕ):ℝ)*(stepSize:ℝ):=by
 let d:ℕ:=max B.rank 1
 have hd:0<d:=by simp[d]
 have Cd:stepSize≤1/(100*(d:ℝ≥0)):=by
  simpa[d] using dy
 have oH:stepSize≤1:=by
  apply Cd.trans
  rw[div_le_one]
  ·exact_mod_cast(show 1≤100*d by omega)
  ·positivity
 have El :=
  translate_variation_le
   (B:=B) (scale:=(1:ℝ≥0)) (eta:=stepSize) oH ht
 simp only[dilate_one] at El
 simp only[Regular] at dF
 have jt:=dF stepSize (by simpa[d] using Cd)
 have sj :
   (B.dilate (1-stepSize)).carrier.card ≤
    (B.dilate (1+stepSize)).carrier.card :=
  Finset.card_le_card
   (carrier_mono
    (tsub_le_self.trans (le_add_of_nonneg_right (show 0≤ stepSize by exact bot_le))))
 have BG:(0:ℝ)<B.carrier.card:=by
  exact_mod_cast B.carrier_nonempty.card_pos
 apply El.trans
 rw[Nat.cast_sub sj]
 rw[div_le_iff₀ BG]
 nlinarith[jt.1,jt.2]
end BohrSet
end Erdos787Beker
end
section
open Finset
open scoped BigOperators NNReal
namespace Erdos787Beker
noncomputable section
namespace BohrSet
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def phase (z:AddCircle (1:ℝ)):ℝ :=
 (QuotientAddGroup.equivIcoMod (p:=(1:ℝ)) (by norm_num) (-1/2) z).1
lemma phase_mem_Ico (z:AddCircle (1:ℝ)) :
  phase z∈Set.Ico (-1/2:ℝ) (1/2):=by
 let e:=QuotientAddGroup.equivIcoMod (p:=(1:ℝ)) (by norm_num) (-1/2)
 change-1/2≤phase z∧phase z<1/2
 constructor
 ·exact(e z).2.1
 ·have hz:=(e z).2.2
  norm_num at hz ⊢
  exact hz
@[simp] lemma coe_phase (z:AddCircle (1:ℝ)) :
  ((phase z:ℝ):AddCircle (1:ℝ))=z:=by
 let e:=QuotientAddGroup.equivIcoMod (p:=(1:ℝ)) (by norm_num) (-1/2)
 have h:=e.symm_apply_apply z
 change((phase z:ℝ):AddCircle (1:ℝ))=z
 simpa only[e,phase,QuotientAddGroup.equivIcoMod_symm_apply] using h
lemma abs_phase_le_half (z:AddCircle (1:ℝ)): |phase z| ≤1/2:=by
 have hz:=phase_mem_Ico z
 rw[Set.mem_Ico] at hz
 rw[abs_le]
 constructor<;>linarith
lemma norm_eq_abs_phase (z:AddCircle (1:ℝ)): ‖z‖ = |phase z| :=by
 calc
  ‖z‖ = ‖((phase z:ℝ):AddCircle (1:ℝ))‖ :=by rw[coe_phase]
  _= |phase z| :=
   (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).2
    (by simpa using abs_phase_le_half z)
lemma dist_le_phase_sub (z w:AddCircle (1:ℝ)) :
  ‖z-w‖ ≤ |phase z-phase w| :=by
 have ts :
   (((phase z-phase w:ℝ):ℝ):AddCircle (1:ℝ))=z-w:=by
  simp
 rw[←ts]
 simpa only[Real.norm_eq_abs] using
  (QuotientAddGroup.norm_mk_le_norm
   (S:=AddSubgroup.zmultiples (1:ℝ)) :
    ‖((phase z-phase w:ℝ):AddCircle (1:ℝ))‖ ≤
     ‖phase z-phase w‖)
def quarterBin (w r:ℝ):Fin 4 :=
 if r< -(w/2) then 0
 else if r<0 then 1
 else if r<w/2 then 2
 else 3
lemma sub_le_half_of_same_bin {w r s:ℝ}
  (_hw:0≤w) (hr: |r| ≤w) (hs: |s| ≤w)
  (lM:quarterBin w r=quarterBin w s) :
  |r-s| ≤w/2:=by
 rw[abs_le] at hr hs ⊢
 unfold quarterBin at lM
 split_ifs at lM
 all_goals try { omega }
 all_goals constructor<;>linarith
def quarterCells (B:BohrSet G) (x:↥(B.dilate 1).carrier) :
  B.frequencies→Fin 4 :=
 fun γ↦quarterBin (B.width γ.1:ℝ) (phase (γ.1 x.1))
omit [DecidableEq G] in
private lemma sub_mem_half_of_cells_eq (B:BohrSet G)
  {x y:↥(B.dilate 1).carrier}
  (nd:B.quarterCells x=B.quarterCells y) :
  x.1-y.1∈(B.dilate (1/2)).carrier:=by
 rw[mem_carrier]
 intro γ hfreq
 have hx:=(mem_carrier (B.dilate 1) x.1).mp x.2 γ hfreq
 have hy:=(mem_carrier (B.dilate 1) y.1).mp y.2 γ hfreq
 simp only[dilate_width,one_mul,NNReal.coe_mul] at hx hy ⊢
 rw[map_sub]
 have C2: |phase (γ x.1)| ≤(B.width γ:ℝ):=by
  rwa[←norm_eq_abs_phase]
 have C3: |phase (γ y.1)| ≤(B.width γ:ℝ):=by
  rwa[←norm_eq_abs_phase]
 have vS:=congrFun nd ⟨γ,hfreq⟩
 calc
  ‖γ x.1-γ y.1‖ ≤ |phase (γ x.1)-phase (γ y.1)| :=
   dist_le_phase_sub _ _
  _≤(B.width γ:ℝ)/2 :=
   sub_le_half_of_same_bin (by positivity) C2 C3 vS
  _=((1/2:NNReal):ℝ)*(B.width γ:ℝ):=by
   norm_num
   ring
omit [DecidableEq G] in
private lemma card_quarter_fiber_le (B:BohrSet G)
  (a:B.frequencies→Fin 4) :
  Fintype.card {x:↥(B.dilate 1).carrier// B.quarterCells x=a} ≤
   (B.dilate (1/2)).carrier.card:=by
 classical
 by_cases jv:Nonempty
   {x:↥(B.dilate 1).carrier// B.quarterCells x=a}
 ·let x₀:{x:↥(B.dilate 1).carrier// B.quarterCells x=a} :=
   Classical.choice jv
  let f:{x:↥(B.dilate 1).carrier// B.quarterCells x=a} →
    ↥(B.dilate (1/2)).carrier :=
   fun x↦⟨x.1.1-x₀.1.1,sub_mem_half_of_cells_eq B
    (x.2.trans x₀.2.symm)⟩
  have hf:Function.Injective f:=by
   intro x y nd
   apply Subtype.ext
   apply Subtype.ext
   have q0:=congr_arg (fun z↦z.1) nd
   dsimp[f] at q0
   exact sub_left_injective q0
  calc
   Fintype.card {x:↥(B.dilate 1).carrier// B.quarterCells x=a} ≤
     Fintype.card ↥(B.dilate (1/2)).carrier :=
    Fintype.card_le_of_injective f hf
   _=(B.dilate (1/2)).carrier.card:=Fintype.card_coe _
 ·simp only[not_nonempty_iff] at jv
  simp
omit [DecidableEq G] in
lemma card_le_half (B:BohrSet G) :
  (B.dilate 1).carrier.card ≤
   4^B.rank*(B.dilate (1/2)).carrier.card:=by
 classical
 let S:=B.frequencies→Fin 4
 let q:↥(B.dilate 1).carrier→ S:=B.quarterCells
 have jv: ∀ a:S,
   Fintype.card {x:↥(B.dilate 1).carrier// q x=a} ≤
    (B.dilate (1/2)).carrier.card:=by
  intro a
  exact card_quarter_fiber_le B a
 have AF:Fintype.card S=4^B.rank:=by
  dsimp[S,rank]
  rw[Fintype.card_pi]
  simp
 rw[←Fintype.card_coe (B.dilate 1).carrier,←AF]
 by_contra h
 have xP :
   Fintype.card S*(B.dilate (1/2)).carrier.card <
    Fintype.card ↥(B.dilate 1).carrier:=by omega
 obtain ⟨a,ha⟩:=Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=q) xP
 have Es: #{x | q x=a}≤(B.dilate (1/2)).carrier.card:=by
  rw[←Fintype.card_subtype]
  exact jv a
 exact(not_lt_of_ge Es) ha
omit [DecidableEq G] in
lemma card_two_le_quarter (B:BohrSet G) :
  (B.dilate 2).carrier.card ≤
   4^(3*B.rank)*(B.dilate (1/4)).carrier.card:=by
 classical
 have h₂:=card_le_half (B.dilate 2)
 have h₁:=card_le_half B
 have iB:=card_le_half (B.dilate (1/2))
 simp only[dilate_rank,dilate_dilate] at h₂ iB
 norm_num at h₂ iB
 calc
  (B.dilate 2).carrier.card≤4^B.rank*B.carrier.card:=h₂
  _≤4^B.rank*(4^B.rank*(B.dilate (1/2)).carrier.card):=by
   gcongr
   simpa using h₁
  _≤4^B.rank *
    (4^B.rank*(4^B.rank*(B.dilate (1/4)).carrier.card)):=by
   gcongr
  _=4^(3*B.rank)*(B.dilate (1/4)).carrier.card:=by
   rw[←mul_assoc,←pow_add,←mul_assoc,←pow_add]
   congr 2
   omega
private lemma exists_controlled_slope
  (f:ℝ→ℝ) (hf:Monotone f)
  (rT:f (5/4)-f (1/4)<5) :
  ∃ x∈Set.Icc (1/2:ℝ) 1,
   ∀ y∈Set.Icc (1/4:ℝ) (5/4),
    |f y-f x| ≤60* |y-x| :=by
 classical
 by_contra! xt
 let zj:Set (ℝ × ℝ):={p |
  1/4≤p.1∧p.1<p.2∧p.2≤5/4 ∧
   60*(p.2-p.1)<f p.2-f p.1}
 let center:(ℝ × ℝ)→ℝ:=fun p↦(p.1+p.2)/2
 let radius:(ℝ × ℝ)→ℝ:=fun p↦(p.2-p.1)/2
 have tu {p:ℝ × ℝ} (hp:p∈zj):0<radius p:=by
  dsimp[zj] at hp
  dsimp[radius]
  linarith
 have C4 (p:ℝ × ℝ) (hp:p∈zj):radius p≤1/2:=by
  dsimp[zj] at hp
  dsimp[radius]
  linarith
 obtain ⟨u,x9,C5,HC⟩ :=
  Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
   zj center radius (1/2) C4 5 (by norm_num)
 have zO:Set.Icc (1/2:ℝ) 1 ⊆
   ⋃ b:↥u,Metric.ball (center b.1) (6*radius b.1):=by
  intro x hx
  obtain ⟨y,G5,nd⟩:=xt x hx
  let p:ℝ × ℝ:=(min x y,max x y)
  have Lh:p∈zj:=by
   dsimp[zj,p]
   have G6:x∈Set.Icc (1/4:ℝ) (5/4):=by
    constructor<;>linarith[hx.1,hx.2]
   rcases le_total x y with hle | hle
   ·simp only[min_eq_left hle,max_eq_right hle]
    have xu: |f y-f x| =f y-f x :=
     abs_of_nonneg (sub_nonneg.mpr (hf hle))
    have C6: |y-x| =y-x:=abs_of_nonneg (sub_nonneg.mpr hle)
    rw[xu,C6] at nd
    exact ⟨G6.1,lt_of_not_ge (fun heq↦by
     have:y=x:=le_antisymm heq hle
     subst y
     norm_num at nd),G5.2,nd⟩
   ·simp only[min_eq_right hle,max_eq_left hle]
    have xu: |f y-f x| =f x-f y:=by
     rw[abs_sub_comm]
     exact abs_of_nonneg (sub_nonneg.mpr (hf hle))
    have C6: |y-x| =x-y:=by
     rw[abs_sub_comm]
     exact abs_of_nonneg (sub_nonneg.mpr hle)
    rw[xu,C6] at nd
    exact ⟨G5.1,lt_of_not_ge (fun heq↦by
     have:x=y:=le_antisymm heq hle
     subst y
     norm_num at nd),G6.2,nd⟩
  obtain ⟨b,MD,l0⟩:=HC p Lh
  have Oo:x∈Metric.closedBall (center p) (radius p):=by
   rw[Real.closedBall_eq_Icc]
   dsimp[center,radius,p]
   constructor<;>rcases le_total x y with hle | hle <;>
    simp[hle]<;>linarith
  have Ek:x∈Metric.closedBall (center b) (5*radius b):=l0 Oo
  rw[Metric.mem_closedBall] at Ek
  rw[Set.mem_iUnion]
  refine ⟨⟨b,MD⟩,?_⟩
  rw[Metric.mem_ball]
  have PW:0<radius b:=tu (x9 MD)
  linarith
 obtain ⟨v,Ch⟩:=isCompact_Icc.elim_finite_subcover
  (fun b:↥u↦Metric.ball (center b.1) (6*radius b.1))
  (fun _↦Metric.isOpen_ball) zO
 have BH:v.Nonempty:=by
  by_contra hv
  rw[Finset.not_nonempty_iff_eq_empty] at hv
  simpa[hv] using Ch (show(1/2:ℝ)∈Set.Icc (1/2) 1 by norm_num)
 have NN:(1/2:ℝ)≤6* ∑ b∈v,(b.1.2-b.1.1):=by
  have hm:MeasureTheory.volume (Set.Icc (1/2:ℝ) 1) ≤
    MeasureTheory.volume (⋃ b∈v,
     Metric.ball (center b.1) (6*radius b.1)) :=
   MeasureTheory.measure_mono Ch
  have oL:0≤6* ∑ b∈v,(b.1.2-b.1.1):=by
   apply mul_nonneg (by norm_num)
   apply Finset.sum_nonneg
   intro b hb
   have:=tu (x9 b.2)
   dsimp[radius] at this
   linarith
  rw[←ENNReal.ofReal_le_ofReal_iff oL]
  have iB:ENNReal.ofReal (1/2:ℝ) =
    MeasureTheory.volume (Set.Icc (1/2:ℝ) 1):=by
   rw[Real.volume_Icc]
   norm_num
  rw[iB]
  calc
   MeasureTheory.volume (Set.Icc (1/2:ℝ) 1) ≤
     MeasureTheory.volume (⋃ b∈v,
      Metric.ball (center b.1) (6*radius b.1)):=hm
   _≤ ∑ b∈v,MeasureTheory.volume
     (Metric.ball (center b.1) (6*radius b.1)) :=
    MeasureTheory.measure_biUnion_finset_le v _
   _=ENNReal.ofReal (6* ∑ b∈v,(b.1.2-b.1.1)):=by
    simp only[Real.volume_ball]
    rw[←ENNReal.ofReal_sum_of_nonneg]
    ·congr 1
     simp only[radius]
     calc
      ∑ b∈v,2*(6*((b.1.2-b.1.1)/2)) =
        ∑ b∈v,6*(b.1.2-b.1.1):=by
       apply Finset.sum_congr rfl
       intro b hb
       ring
      _=6* ∑ b∈v,(b.1.2-b.1.1):=by
       rw[Finset.mul_sum]
    ·intro b hb
     have:=tu (x9 b.2)
     dsimp[radius] at this
     positivity
   _=ENNReal.ofReal (6* ∑ b∈v,(b.1.2-b.1.1)):=rfl
 let e:↥u ↪ (ℝ × ℝ):=⟨Subtype.val,Subtype.val_injective⟩
 let F:Finset (ℝ × ℝ):=v.map e
 have G7 (p:ℝ × ℝ) :
   Metric.closedBall (center p) (radius p)=Set.Icc p.1 p.2:=by
  rw[Real.closedBall_eq_Icc]
  dsimp[center,radius]
  congr<;>ring
 have Et: ∀ ⦃z⦄,z∈F →
   (1/4:ℝ)≤z.1∧z.1≤z.2∧z.2≤5/4:=by
  intro z hz
  obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hz
  have ow:=x9 b.2
  dsimp[zj] at ow
  exact ⟨ow.1,ow.2.1.le,ow.2.2.1⟩
 have BI:(SetLike.coe F).PairwiseDisjoint
   (fun z↦Set.Icc z.1 z.2):=by
  intro z hz w hw Oq
  obtain ⟨bz,PX,rfl⟩:=Finset.mem_map.mp hz
  obtain ⟨bw,PY,rfl⟩:=Finset.mem_map.mp hw
  have vE:(bz:ℝ × ℝ)≠bw:=by
   simpa[e] using Oq
  have hd:=C5 bz.2 bw.2 vE
  change Disjoint (Metric.closedBall (center bz) (radius bz))
   (Metric.closedBall (center bw) (radius bw)) at hd
  rw[G7,G7] at hd
  simpa[e] using hd
 have NO: ∑ z∈F,(f z.2-f z.1)≤f (5/4)-f (1/4):=by
  have M6:=F.sum_intervalGapsWithin_add_sum_eq_sub rfl
   (a:=(1/4:ℝ)) (b:=(5/4:ℝ)) f
  calc
   ∑ z∈F,(f z.2-f z.1)≤_:=by
    rw[le_add_iff_nonneg_left]
    apply Finset.sum_nonneg
    intro i hi
    apply sub_nonneg.mpr
    apply hf
    exact F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num)
     Et BI
   _=f (5/4)-f (1/4):=M6
 have M7:60* ∑ b∈v,(b.1.2-b.1.1) <
   ∑ z∈F,(f z.2-f z.1):=by
  rw[Finset.sum_map]
  simp only[e,Function.Embedding.coeFn_mk]
  rw[Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty BH
   (fun b hb↦(x9 b.2).2.2.2)
 linarith
omit [DecidableEq G] in
private lemma log_card_growth (B:BohrSet G) :
  Real.log ((B.dilate (5/4)).carrier.card:ℝ) -
    Real.log ((B.dilate (1/4)).carrier.card:ℝ) <
   5*(max B.rank 1:ℕ):=by
 classical
 let d:ℕ:=max B.rank 1
 have ch:(B.dilate (5/4)).carrier.card ≤
   4^(3*B.rank)*(B.dilate (1/4)).carrier.card:=by
  calc
   (B.dilate (5/4)).carrier.card≤(B.dilate 2).carrier.card :=
    Finset.card_le_card (carrier_mono
     (show(5/4:NNReal)≤2 by
      rw[div_le_iff₀ (by norm_num:(0:NNReal)<4)]
      norm_num))
   _≤4^(3*B.rank)*(B.dilate (1/4)).carrier.card :=
    card_two_le_quarter B
 have C7:(0:ℝ)<(B.dilate (1/4)).carrier.card:=by
  exact_mod_cast(B.dilate (1/4)).carrier_nonempty.card_pos
 have C8:(0:ℝ)<(B.dilate (5/4)).carrier.card:=by
  exact_mod_cast(B.dilate (5/4)).carrier_nonempty.card_pos
 have eu:=Real.log_le_log C8 (show
   ((B.dilate (5/4)).carrier.card:ℝ) ≤
    ((4^(3*B.rank)*(B.dilate (1/4)).carrier.card:ℕ):ℝ) by
   exact_mod_cast ch)
 rw[Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) C7.ne',
  Real.log_pow] at eu
 have z1:(0:ℝ)<d:=by
  exact_mod_cast(show 0<d by simp[d])
 have M8:(B.rank:ℝ)≤d:=by
  exact_mod_cast(le_max_left B.rank 1)
 have Pu:Real.log (4:ℝ)<5/3:=by
  rw[Real.log_four_eq]
  linarith[Real.log_two_lt_d9]
 have fF:(3*B.rank:ℕ)*Real.log (4:ℝ)<5*d:=by
  push_cast
  calc
   3*(B.rank:ℝ)*Real.log 4≤3*d*Real.log 4:=by
    gcongr
   _<3*d*(5/3):=by gcongr
   _=5*d:=by ring
 dsimp[d] at fF ⊢
 linarith
private noncomputable def logSize (B:BohrSet G) (s:ℝ):ℝ :=
 Real.log ((B.dilate s.toNNReal).carrier.card:ℝ) /
  (max B.rank 1:ℕ)
omit [DecidableEq G] in
private lemma logSize_mono (B:BohrSet G) :
  Monotone B.logSize:=by
 intro s t pA
 dsimp[logSize]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply Real.log_le_log
 ·exact_mod_cast(B.dilate s.toNNReal).carrier_nonempty.card_pos
 ·exact_mod_cast Finset.card_le_card
   (carrier_mono (B:=B) (Real.toNNReal_mono pA))
omit [DecidableEq G] in
private lemma logSize_growth (B:BohrSet G) :
  B.logSize (5/4)-B.logSize (1/4)<5:=by
 classical
 have h:=log_card_growth B
 have hd:(0:ℝ)<(max B.rank 1:ℕ):=by positivity
 have Os:Real.toNNReal (5/4:ℝ)=(5/4:NNReal):=by
  apply NNReal.eq
  rw[Real.coe_toNNReal _ (by norm_num)]
  norm_num
 have Ot:Real.toNNReal (1/4:ℝ)=(1/4:NNReal):=by
  apply NNReal.eq
  rw[Real.coe_toNNReal _ (by norm_num)]
  norm_num
 dsimp[logSize]
 rw[Os,Ot]
 rw[div_sub_div_same]
 exact(div_lt_iff₀ hd).2 (by simpa[mul_comm] using h)
omit [DecidableEq G] in
lemma exists_regular_dilate (B:BohrSet G) :
  ∃ scale:NNReal,1/2≤ scale∧scale≤1 ∧
   (B.dilate scale).Regular:=by
 classical
 let d:ℕ:=max B.rank 1
 obtain ⟨r,hr,Jt⟩:=exists_controlled_slope
  B.logSize (logSize_mono B)
   (logSize_growth B)
 let scale:NNReal:=r.toNNReal
 have jL:(scale:ℝ)=r:=Real.coe_toNNReal r (by linarith[hr.1])
 have zk:(1/2:NNReal)≤ scale:=by
  rw[←NNReal.coe_le_coe,jL]
  norm_num
  exact hr.1
 have AG:scale≤1:=by
  rw[←NNReal.coe_le_coe,jL]
  norm_num
  exact hr.2
 refine ⟨scale,zk,AG,?_⟩
 rw[regular_dilate_iff]
 dsimp only[dilate_rank]
 intro stepSize dy
 have Ju:0<d:=by simp[d]
 have z1:(0:ℝ)<d:=by exact_mod_cast Ju
 have oH:stepSize≤1:=by
  apply dy.trans
  rw[div_le_one]
  ·exact_mod_cast(show 1≤100*d by omega)
  ·positivity
 have BJ:(stepSize:ℝ)≤1/(100*(d:ℝ)):=by
  exact_mod_cast dy
 let j3:NNReal:=(1-stepSize)*scale
 let mv:NNReal:=(1+stepSize)*scale
 have Ou:(stepSize:ℝ)≤1/100:=by
  calc
   (stepSize:ℝ)≤1/(100*(d:ℝ)):=BJ
   _≤1/100:=by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have D8:(1:ℝ)≤d:=by
     exact_mod_cast(show 1≤d by simp[d])
    nlinarith
 have s7:(1/2:ℝ)≤ scale∧(scale:ℝ)≤1:=by
  exact ⟨by exact_mod_cast zk,by exact_mod_cast AG⟩
 have BK:(j3:ℝ)∈Set.Icc (1/4:ℝ) (5/4):=by
  dsimp[j3]
  rw[NNReal.coe_sub oH]
  simp only[NNReal.coe_one]
  have F3:(99/100:ℝ)≤1-(stepSize:ℝ):=by
   nlinarith
  constructor
  ·calc
    (1/4:ℝ)≤(99/100)*(1/2):=by norm_num
    _≤(1-(stepSize:ℝ))*(scale:ℝ):=by
     exact mul_le_mul F3 s7.1 (by norm_num)
      (sub_nonneg.mpr (by exact_mod_cast oH))
  ·calc
    (1-(stepSize:ℝ))*(scale:ℝ)≤1*scale :=
     mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (by positivity)
    _≤1*1:=mul_le_mul_of_nonneg_left s7.2 (by norm_num)
    _≤5/4:=by norm_num
 have C9:(mv:ℝ)∈Set.Icc (1/4:ℝ) (5/4):=by
  dsimp[mv]
  constructor<;>nlinarith
 have Li: |(j3:ℝ)-r| ≤(stepSize:ℝ):=by
  rw[←jL]
  dsimp[j3]
  rw[NNReal.coe_sub oH]
  simp only[NNReal.coe_one]
  have xv:(0:ℝ)≤ scale:=by positivity
  rw[show(1-(stepSize:ℝ))*(scale:ℝ)-scale= -(stepSize*scale) by ring,
   abs_neg,abs_of_nonneg (mul_nonneg (by positivity) xv)]
  nlinarith[s7.2]
 have ME: |(mv:ℝ)-r| ≤(stepSize:ℝ):=by
  rw[←jL]
  dsimp[mv]
  have xv:(0:ℝ)≤ scale:=by positivity
  rw[show(1+(stepSize:ℝ))*(scale:ℝ)-scale=stepSize*scale by ring,
   abs_of_nonneg (mul_nonneg (by positivity) xv)]
  nlinarith[s7.2]
 have s8:=Jt (j3:ℝ) BK
 have uS:=Jt (mv:ℝ) C9
 simp only[logSize,Real.toNNReal_coe,
  show r.toNNReal=scale by rfl] at s8 uS
 change
  |Real.log ((B.dilate j3).carrier.card:ℝ)/d -
   Real.log ((B.dilate scale).carrier.card:ℝ)/d| ≤
    60* |(j3:ℝ)-r| at s8
 change
  |Real.log ((B.dilate mv).carrier.card:ℝ)/d -
   Real.log ((B.dilate scale).carrier.card:ℝ)/d| ≤
    60* |(mv:ℝ)-r| at uS
 rw[div_sub_div_same,abs_div,abs_of_pos z1] at s8 uS
 have Eu :
   Real.log ((B.dilate scale).carrier.card:ℝ) -
     Real.log ((B.dilate j3).carrier.card:ℝ) ≤
    60*d*(stepSize:ℝ):=by
  have xu:=(div_le_iff₀ z1).mp s8
  calc
   _≤ |Real.log ((B.dilate j3).carrier.card:ℝ) -
     Real.log ((B.dilate scale).carrier.card:ℝ)| :=by
    rw[abs_sub_comm]
    exact le_abs_self _
   _≤60* |(j3:ℝ)-r| *d:=xu
   _≤60*(stepSize:ℝ)*d:=by gcongr
   _=60*d*(stepSize:ℝ):=by ring
 have F4 :
   Real.log ((B.dilate mv).carrier.card:ℝ) -
     Real.log ((B.dilate scale).carrier.card:ℝ) ≤
    60*d*(stepSize:ℝ):=by
  have xu:=(div_le_iff₀ z1).mp uS
  calc
   _≤ |Real.log ((B.dilate mv).carrier.card:ℝ) -
     Real.log ((B.dilate scale).carrier.card:ℝ)| :=le_abs_self _
   _≤60* |(mv:ℝ)-r| *d:=xu
   _≤60*(stepSize:ℝ)*d:=by gcongr
   _=60*d*(stepSize:ℝ):=by ring
 let u:ℝ:=100*d*(stepSize:ℝ)
 have Jv:0≤u:=by dsimp[u]; positivity
 have Ov:u≤1:=by
  dsimp[u]
  calc
   100*(d:ℝ)*(stepSize:ℝ) ≤
     100*d*(1/(100*d)):=by gcongr
   _=1:=by field_simp
 have Ev:60*d*(stepSize:ℝ)=(3/5:ℝ)*u:=by
  dsimp[u]
  ring
 constructor
 ·change(1-u)*((B.dilate scale).carrier.card:ℝ) ≤
   ((B.dilate j3).carrier.card:ℝ)
  by_cases hu:u=1
  ·rw[hu]
   norm_num
  ·have Lj:u<1:=lt_of_le_of_ne Ov hu
   have G8:0<1-u:=sub_pos.mpr Lj
   have t4:(0:ℝ)<(B.dilate scale).carrier.card:=by
    exact_mod_cast(B.dilate scale).carrier_nonempty.card_pos
   have oG:(0:ℝ)<(B.dilate j3).carrier.card:=by
    exact_mod_cast(B.dilate j3).carrier_nonempty.card_pos
   rw[←Real.log_le_log_iff (mul_pos G8 t4) oG]
   rw[Real.log_mul (sub_ne_zero.mpr (Ne.symm hu)) t4.ne']
   have HG:=Real.log_le_sub_one_of_pos G8
   rw[Ev] at Eu
   nlinarith
 ·change((B.dilate mv).carrier.card:ℝ) ≤
   (1+u)*((B.dilate scale).carrier.card:ℝ)
  have t4:(0:ℝ)<(B.dilate scale).carrier.card:=by
   exact_mod_cast(B.dilate scale).carrier_nonempty.card_pos
  have ju:(0:ℝ)<(B.dilate mv).carrier.card:=by
   exact_mod_cast(B.dilate mv).carrier_nonempty.card_pos
  rw[←Real.log_le_log_iff ju (mul_pos (by linarith) t4)]
  rw[Real.log_mul (by linarith) t4.ne']
  have HG:=Real.le_log_one_add_of_nonneg Jv
  have Pv:(3/5:ℝ)*u≤2*u/(u+2):=by
   rw[le_div_iff₀ (by linarith)]
   nlinarith
  rw[Ev] at F4
  linarith
end BohrSet
end
end Erdos787Beker
end
section
open Finset
open scoped BigOperators NNReal
namespace Erdos787Beker
noncomputable section
namespace BohrSet
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def bin (m:ℕ) (w r:ℝ):Fin (2*m+1) :=
 ⟨min ⌊((r+w)*(m:ℝ))/w⌋₊ (2*m),
  Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩
lemma sub_le_of_same_bin
  {m:ℕ} (hm:0< m) {w r s:ℝ}
  (hw:0≤w) (hr: |r| ≤w) (hs: |s| ≤w)
  (lM:bin m w r=bin m w s) :
  |r-s| ≤w/(m:ℝ):=by
 by_cases vm:w=0
 ·subst w
  have O8:r=0:=by
   apply abs_eq_zero.mp
   exact le_antisymm hr (abs_nonneg r)
  have O9:s=0:=by
   apply abs_eq_zero.mp
   exact le_antisymm hs (abs_nonneg s)
  simp[O8,O9]
 have z6:0<w:=lt_of_le_of_ne hw (Ne.symm vm)
 have qA:(0:ℝ)< m:=by exact_mod_cast hm
 let ur:ℝ:=((r+w)*(m:ℝ))/w
 let us:ℝ:=((s+w)*(m:ℝ))/w
 have MK: -w≤r∧r≤w:=(abs_le.mp hr)
 have ML: -w≤ s∧s≤w:=(abs_le.mp hs)
 have Kn:0≤ur:=by
  dsimp[ur]
  exact div_nonneg (mul_nonneg (by linarith) qA.le) hw
 have Ko:0≤us:=by
  dsimp[us]
  exact div_nonneg (mul_nonneg (by linarith) qA.le) hw
 have Kp:ur≤(2*m:ℕ):=by
  dsimp[ur]
  apply(div_le_iff₀ z6).2
  push_cast
  nlinarith
 have Kq:us≤(2*m:ℕ):=by
  dsimp[us]
  apply(div_le_iff₀ z6).2
  push_cast
  nlinarith
 have KT:⌊ur⌋₊<2*m+1:=by
  apply(Nat.floor_lt Kn).2
  exact lt_of_le_of_lt Kp (by exact_mod_cast(Nat.lt_succ_self (2*m)))
 have KU:⌊us⌋₊<2*m+1:=by
  apply(Nat.floor_lt Ko).2
  exact lt_of_le_of_lt Kq (by exact_mod_cast(Nat.lt_succ_self (2*m)))
 have BV:⌊ur⌋₊≤2*m:=by omega
 have BW:⌊us⌋₊≤2*m:=by omega
 have vU:⌊ur⌋₊=⌊us⌋₊:=by
  have q0:=congrArg Fin.val lM
  simpa only[bin,ur,us,Nat.min_eq_left BV,
   Nat.min_eq_left BW] using q0
 have MM:((⌊ur⌋₊:ℕ):ℝ)≤ur:=Nat.floor_le Kn
 have Fa:ur<((⌊ur⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one ur
 have MN:((⌊us⌋₊:ℕ):ℝ)≤us:=Nat.floor_le Ko
 have Fb:us<((⌊us⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one us
 have IW:ur<us+1:=by
  calc
   ur<((⌊ur⌋₊:ℕ):ℝ)+1:=Fa
   _=((⌊us⌋₊:ℕ):ℝ)+1:=by rw[vU]
   _≤us+1:=by gcongr
 have IX:us<ur+1:=by
  calc
   us<((⌊us⌋₊:ℕ):ℝ)+1:=Fb
   _=((⌊ur⌋₊:ℕ):ℝ)+1:=by rw[←vU]
   _≤ur+1:=by gcongr
 have ys :
   ur-us=((r-s)*(m:ℝ))/w:=by
  dsimp[ur,us]
  field_simp
  ring
 have BX:((r-s)*(m:ℝ))/w<1:=by
  rw[←ys]
  linarith
 have BY:(-1:ℝ)<((r-s)*(m:ℝ))/w:=by
  rw[←ys]
  linarith
 have DA:(r-s)*(m:ℝ)<w:=by
  have h:=(div_lt_iff₀ z6).mp BX
  simpa only[one_mul] using h
 have DB: -w<(r-s)*(m:ℝ):=by
  have h:=(lt_div_iff₀ z6).mp BY
  simpa only[neg_one_mul] using h
 have Kr:r-s<w/(m:ℝ) :=
  (lt_div_iff₀ qA).2 DA
 have ic: -(w/(m:ℝ))<r-s:=by
  have h:=(div_lt_iff₀ qA).2 DB
  simpa only[neg_div] using h
 exact(abs_lt.2 ⟨ic,Kr⟩).le
def cells (B:BohrSet G) (scale:NNReal) (m:ℕ)
  (x:↥(B.dilate scale).carrier):B.frequencies→Fin (2*m+1) :=
 fun γ ↦
  bin m ((scale:ℝ)*(B.width γ.1:ℝ))
   (phase (γ.1 x.1))
omit [DecidableEq G] in
private lemma sub_mem_of_cells_eq
  (B:BohrSet G) (scale:NNReal) {m:ℕ} (hm:0< m)
  {x y:↥(B.dilate scale).carrier}
  (nd:B.cells scale m x=B.cells scale m y) :
  x.1-y.1∈(B.dilate (scale/(m:NNReal))).carrier:=by
 rw[mem_carrier]
 intro γ hfreq
 have hx:=(mem_carrier (B.dilate scale) x.1).mp x.2 γ hfreq
 have hy:=(mem_carrier (B.dilate scale) y.1).mp y.2 γ hfreq
 simp only[dilate_width,NNReal.coe_mul] at hx hy ⊢
 rw[map_sub]
 have C2 :
   |phase (γ x.1)| ≤(scale:ℝ)*(B.width γ:ℝ):=by
  rwa[←norm_eq_abs_phase]
 have C3 :
   |phase (γ y.1)| ≤(scale:ℝ)*(B.width γ:ℝ):=by
  rwa[←norm_eq_abs_phase]
 have vS:=congrFun nd ⟨γ,hfreq⟩
 have hdiv:= sub_le_of_same_bin hm
  (mul_nonneg (by positivity) (by positivity)) C2 C3 vS
 calc
  ‖γ x.1-γ y.1‖ ≤
    |phase (γ x.1)-phase (γ y.1)| :=
   dist_le_phase_sub _ _
  _≤((scale:ℝ)*(B.width γ:ℝ))/(m:ℝ):=hdiv
  _=((scale/(m:NNReal):NNReal):ℝ) *
    (B.width γ:ℝ):=by
   push_cast
   field_simp
omit [DecidableEq G] in
private lemma card_cell_fiber_le
  (B:BohrSet G) (scale:NNReal) {m:ℕ} (hm:0< m)
  (a:B.frequencies→Fin (2*m+1)) :
  Fintype.card
    {x:↥(B.dilate scale).carrier// B.cells scale m x=a} ≤
   (B.dilate (scale/(m:NNReal))).carrier.card:=by
 classical
 by_cases jv:Nonempty
   {x:↥(B.dilate scale).carrier// B.cells scale m x=a}
 ·let x₀ :
    {x:↥(B.dilate scale).carrier// B.cells scale m x=a} :=
   Classical.choice jv
  let f :
    {x:↥(B.dilate scale).carrier// B.cells scale m x=a} →
     ↥(B.dilate (scale/(m:NNReal))).carrier :=
   fun x ↦
    ⟨x.1.1-x₀.1.1,
     sub_mem_of_cells_eq B scale hm
      (x.2.trans x₀.2.symm)⟩
  have hf:Function.Injective f:=by
   intro x y nd
   apply Subtype.ext
   apply Subtype.ext
   have q0:=congrArg Subtype.val nd
   dsimp[f] at q0
   exact sub_left_injective q0
  calc
   Fintype.card
     {x:↥(B.dilate scale).carrier// B.cells scale m x=a} ≤
     Fintype.card ↥(B.dilate (scale/(m:NNReal))).carrier :=
    Fintype.card_le_of_injective f hf
   _=(B.dilate (scale/(m:NNReal))).carrier.card :=
    Fintype.card_coe _
 ·simp only[not_nonempty_iff] at jv
  simp
omit [DecidableEq G] in
lemma card_le_narrow
  (B:BohrSet G) (scale:NNReal) {m:ℕ} (hm:0< m) :
  (B.dilate scale).carrier.card ≤
   (2*m+1)^B.rank *
    (B.dilate (scale/(m:NNReal))).carrier.card:=by
 classical
 let S:=B.frequencies→Fin (2*m+1)
 let q:↥(B.dilate scale).carrier→ S:=B.cells scale m
 have jv: ∀ a:S,
   Fintype.card {x:↥(B.dilate scale).carrier// q x=a} ≤
    (B.dilate (scale/(m:NNReal))).carrier.card:=by
  intro a
  exact card_cell_fiber_le B scale hm a
 have AF:Fintype.card S=(2*m+1)^B.rank:=by
  dsimp[S,rank]
  rw[Fintype.card_pi]
  simp
 rw[←Fintype.card_coe (B.dilate scale).carrier,←AF]
 by_contra h
 have xP :
   Fintype.card S*(B.dilate (scale/(m:NNReal))).carrier.card <
    Fintype.card ↥(B.dilate scale).carrier:=by omega
 obtain ⟨a,ha⟩ :=
  Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=q) xP
 have Es: #{x | q x=a} ≤
   (B.dilate (scale/(m:NNReal))).carrier.card:=by
  rw[←Fintype.card_subtype]
  exact jv a
 exact(not_lt_of_ge Es) ha
omit [DecidableEq G] in
lemma card_le_narrow_coarse
  (B:BohrSet G) (scale:NNReal) {m:ℕ} (hm:0< m) :
  (B.dilate scale).carrier.card ≤
   (3*m)^B.rank *
    (B.dilate (scale/(m:NNReal))).carrier.card:=by
 classical
 calc
  (B.dilate scale).carrier.card ≤
    (2*m+1)^B.rank *
     (B.dilate (scale/(m:NNReal))).carrier.card :=
   card_le_narrow B scale hm
  _≤(3*m)^B.rank *
     (B.dilate (scale/(m:NNReal))).carrier.card:=by
   apply Nat.mul_le_mul_right
   apply Nat.pow_le_pow_left
   omega
end BohrSet
end
end Erdos787Beker
end
namespace Erdos787Beker.BohrSet
noncomputable section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
omit [DecidableEq G] [Fintype G] in
lemma dilate_map
   {H:Type*} [AddCommGroup H]
   (B:BohrSet G) (e:G ≃+ H) (scale:NNReal) :
   (B.map e).dilate scale=(B.dilate scale).map e:=by
 classical
 rfl
omit [DecidableEq G] in
lemma regular_map
  {H:Type*} [AddCommGroup H] [Fintype H]
  (B:BohrSet G) (e:G ≃+ H) (hB:B.Regular) :
  (B.map e).Regular:=by
 classical
 unfold BohrSet.Regular at hB ⊢
 simp only[BohrSet.rank_map]
 intro stepSize dy
 have h:=hB stepSize dy
 rw[dilate_map,dilate_map,
  BohrSet.card_map,BohrSet.card_map,
  BohrSet.card_map]
 exact h
end
end Erdos787Beker.BohrSet
namespace Erdos787Beker
open Finset
open scoped Pointwise NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G]
noncomputable def massConv (f g:G→ℝ) (x:G):ℝ :=
 ∑ y,f (x - y)*g y
theorem exists_translate_of_mass_le_conv (μ ν η w:G→ℝ) {C:ℝ}
   (hw:∀ x,0≤w x) (hη:∀ x,0≤η x) (hsum:∑ x,η x=1)
   (hdom:∀ x,μ x≤C * massConv ν η x) :
   ∃ y,∑ x,w x*μ x≤C * ∑ x,w x*ν (x - y):=by
 classical
 let eval (y:G):=C * ∑ x,w x*ν (x-y)
 obtain ⟨y,_,hy⟩:=Finset.exists_max_image Finset.univ eval Finset.univ_nonempty
 refine ⟨y,?_⟩
 calc ∑ x,w x*μ x ≤ ∑ x,w x*(C * massConv ν η x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdom x) (hw x)
      _ = ∑ y,η y*eval y:=by
        simp only [massConv,eval,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ ∑ z,η z*eval y:=Finset.sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (hy z hz) (hη z)
      _=eval y:=by rw [← Finset.sum_mul,hsum,one_mul]
namespace BohrSet
variable [DecidableEq G]
theorem nsmul_carrier_subset (B:BohrSet G) (δ:ℝ≥0) (k:ℕ) :
   k • (B.dilate δ).carrier⊆(B.dilate (k*δ)).carrier:=by
 induction k with
 | zero =>
   simp [(B.dilate 0).zero_mem]
 | succ k ih =>
   rw [succ_nsmul]
   intro x hx
   obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
   simpa [add_mul] using add_mem_dilate (ih ha) hb
omit [DecidableEq G] in
theorem card_widen_le_two (B:BohrSet G) (hreg:B.Regular) {τ:ℝ≥0}
   (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) :
   ((B.dilate (1+τ)).carrier.card:ℝ)≤2*B.carrier.card:=by
 have ht:(τ:ℝ)≤1/(100*((max B.rank 1:ℕ):ℝ)):=by exact_mod_cast hτ
 have hp:0<100*((max B.rank 1:ℕ):ℝ):=by positivity
 have h:=(le_div_iff₀ hp).mp ht
 exact (hreg τ hτ).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
theorem uniformMass_le_two_conv (B:BohrSet G) (hreg:B.Regular)
   (δ:ℝ≥0) (k:ℕ) (hscale:(k:ℝ≥0)*δ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (ν:G→ℝ) (hν:∀ y,0≤ν y) (hsum:∑ y,ν y=1)
   (hsupp:∀ y,ν y ≠ 0→y∈k • (B.dilate δ).carrier) (x:G) :
   uniformMass B.carrier x≤2 * massConv (uniformMass (B.dilate (1+k*δ)).carrier) ν x:=by
 classical
 let W:=(B.dilate (1+k*δ)).carrier
 by_cases hx:x∈B.carrier
 · have hx':x∈(B.dilate 1).carrier:=by simpa using hx
   have he (y:G):uniformMass W (x-y)*ν y=(W.card:ℝ)⁻¹*ν y:=by
     by_cases hy:ν y=0
     · simp [hy]
     · have hmem:=sub_mem_dilate hx' (B.nsmul_carrier_subset δ k (hsupp y hy))
       simp [uniformMass,W,hmem]
   change uniformMass B.carrier x≤2 * massConv (uniformMass W) ν x
   simp only [uniformMass,if_pos hx,massConv] at he ⊢
   simp_rw [he]
   rw [← Finset.mul_sum,hsum,mul_one]
   have hp:0<(B.carrier.card:ℝ):=by exact_mod_cast B.carrier_nonempty.card_pos
   have hw:0<(W.card:ℝ):=by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos
   rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hp hw,one_mul]
   exact B.card_widen_le_two hreg hscale
 · simp only [uniformMass,if_neg hx,massConv]
   exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (hν y))
end BohrSet
end Erdos787Beker
namespace Erdos787Beker.BohrSet
open Finset
open scoped NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G]
theorem size_lower_bound (B:BohrSet G) (ρ:ℝ≥0) (hρ:0<ρ) (hρ₁:ρ≤1)
   (hw:∀ γ∈B.frequencies,ρ≤B.width γ) :
   ((ρ:ℝ)/6)^B.rank*Fintype.card G≤B.carrier.card:=by
 classical
 let U:BohrSet G:=⟨B.frequencies,fun _ => 1⟩
 have hU:U.carrier=univ:=by
   apply eq_univ_of_forall
   intro x
   rw [mem_carrier]
   intro γ _
   change ‖γ x‖ ≤ (1:ℝ)
   rw [norm_eq_abs_phase]
   linarith [abs_phase_le_half (γ x)]
 let m:ℕ:=⌈1/(ρ:ℝ)⌉₊
 have hρR:0<(ρ:ℝ):=by exact_mod_cast hρ
 have hm:0 < m:=Nat.ceil_pos.mpr (by positivity)
 have hmR:0<(m:ℝ):=by exact_mod_cast hm
 have hml:1/(ρ:ℝ)≤(m:ℝ):=Nat.le_ceil _
 have hmu:(m:ℝ)<1/(ρ:ℝ)+1:=Nat.ceil_lt_add_one (by positivity)
 have hw':1/(m:ℝ)≤ρ:=by
   rw [div_le_iff₀ hmR]
   linarith [(div_le_iff₀ hρR).mp hml]
 have hincl:(U.dilate (1/(m:ℝ≥0))).carrier⊆B.carrier:=by
   intro x hx
   rw [mem_carrier] at hx ⊢
   intro γ hγ
   have h:=hx γ hγ
   change ‖γ x‖ ≤ ((1/(m:ℝ≥0))*1:ℝ≥0) at h
   push_cast at h
   exact (by simpa using h:‖γ x‖ ≤ 1/(m:ℝ)).trans (hw'.trans (by exact_mod_cast hw γ hγ))
 have hpack:=U.card_le_narrow_coarse 1 hm
 rw [dilate_one,hU,card_univ] at hpack
 have hg:Fintype.card G≤(3*m)^B.rank*B.carrier.card :=
   hpack.trans (Nat.mul_le_mul_left _ (card_le_card hincl))
 have hmprod:(ρ:ℝ)*m≤2:=by
   have ht:=(lt_div_iff₀ hρR).mp (show (m:ℝ)-1<1/(ρ:ℝ) by linarith)
   have hh:(ρ:ℝ)≤1:=by exact_mod_cast hρ₁
   nlinarith
 have hgR:(Fintype.card G:ℝ)≤(3*(m:ℝ))^B.rank*B.carrier.card:=by exact_mod_cast hg
 calc ((ρ:ℝ)/6)^B.rank*Fintype.card G≤((ρ:ℝ)/6)^B.rank*((3*(m:ℝ))^B.rank*B.carrier.card) :=
         mul_le_mul_of_nonneg_left hgR (by positivity)
      _=(((ρ:ℝ)/6)*(3*m))^B.rank*B.carrier.card:=by rw [mul_pow ((ρ:ℝ)/6) (3*(m:ℝ)),mul_assoc]
      _≤1*(B.carrier.card:ℝ):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply pow_le_one₀ (by positivity)
        nlinarith
      _=_:=one_mul _
end Erdos787Beker.BohrSet
namespace Erdos787Beker
open Finset
variable {X Y Z:Type*} [Fintype Z] [DecidableEq Z]
noncomputable def survivors (B:Finset X) (N:X→Finset Z) {p:ℕ} (t:Fin p→Z) :=
 B.filter fun x => ∀ i,t i∈N x
theorem sum_card_survivors (B:Finset X) (N:X→Finset Z) (p:ℕ) :
   ∑ t:Fin p→Z,(survivors B N t).card = ∑ x∈B,(N x).card ^ p:=by
 classical
 have counts (t:Fin p→Z):(survivors B N t).card = ∑ x∈B,if (∀ i,t i∈N x) then 1 else 0 :=
   (Finset.sum_boole (R:=ℕ) _ _).symm
 simp_rw [counts]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro x _
 rw [Finset.sum_boole]
 have he:univ.filter (fun t:Fin p→Z => ∀ i,t i∈N x) =
     Fintype.piFinset (fun _:Fin p => N x):=by ext; simp
 rw [he,Fintype.card_piFinset_const]
 rfl
private theorem survivor_mass {V:Type*} (F:Finset V) (n:V→Finset Z) (p:ℕ) :
     ∑ t:Fin p→Z,((survivors F n t).card:ℝ) = ∑ v∈F,((n v).card:ℝ)^p:=by
 exact_mod_cast sum_card_survivors F n p
theorem sift_rectangle [DecidableEq X] [DecidableEq Y]
   (B:Finset X) (D:Finset Y) (L:X→Finset Z) (R:Y→Finset Z)
   (E:Finset (X × Y)) (p:ℕ) (a b δ:ℝ) (ha:0≤a) (hb:0≤b) (hδ:0<δ)
   (hgain:δ*(a*(∑ y∈D,((R y).card:ℝ)^p)+b*(∑ x∈B,((L x).card:ℝ)^p)) +
       (∑ e∈E,(((L e.1∩R e.2).card:ℝ)^p)) <
     δ*(∑ e∈B ×ˢ D,(((L e.1∩R e.2).card:ℝ)^p))) :
   ∃ S⊆B,∃ T⊆D,a<S.card∧b<T.card ∧
     (((S ×ˢ T)∩E).card:ℝ)<δ*S.card*T.card:=by
 classical
 let N (e:X × Y):=L e.1∩R e.2
 have hrect (t:Fin p→Z):survivors (B ×ˢ D) N t = survivors B L t ×ˢ survivors D R t:=by
   ext e
   simp only [survivors,N,mem_filter,mem_product,mem_inter]
   grind
 have hexc (t:Fin p→Z) :
     (survivors B L t ×ˢ survivors D R t)∩E ⊆ survivors E N t:=by
   intro e he
   obtain ⟨hu,hv⟩:=mem_inter.mp he
   obtain ⟨hl,hr⟩:=mem_product.mp hu
   exact mem_filter.mpr ⟨hv,fun i => mem_inter.mpr ⟨(mem_filter.mp hl).2 i,(mem_filter.mp hr).2 i⟩⟩
 change δ*(a*_+b*_)+(∑ e∈E,((N e).card:ℝ)^p) <
   δ*(∑ e∈B ×ˢ D,((N e).card:ℝ)^p) at hgain
 rw [← survivor_mass D R p,← survivor_mass B L p,← survivor_mass E N p,← survivor_mass (B ×ˢ D) N p] at hgain
 simp only [Finset.mul_sum,← Finset.sum_add_distrib,hrect,card_product,Nat.cast_mul] at hgain
 obtain ⟨t,_,ht⟩:=Finset.exists_lt_of_sum_lt hgain
 let S:=survivors B L t
 let T:=survivors D R t
 change δ*(a*T.card+b*S.card)+((survivors E N t).card:ℝ) <
   δ*(S.card*T.card) at ht
 have hE:=Nat.cast_nonneg (survivors E N t).card (α:=ℝ)
 have hA:=mul_nonneg ha (Nat.cast_nonneg T.card (α:=ℝ))
 have hB:=mul_nonneg hb (Nat.cast_nonneg S.card (α:=ℝ))
 have hlt:a*T.card+b*S.card<(S.card:ℝ)*T.card:=by
   by_contra! h
   linarith only [ht,hE,mul_le_mul_of_nonneg_left h hδ.le]
 refine ⟨S,filter_subset _ _,T,filter_subset _ _,?_,?_,?_⟩
 · by_contra! hx
   linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg T.card (α:=ℝ))]
 · by_contra! hy
   linarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg S.card (α:=ℝ))]
 · have hh:(((S ×ˢ T)∩E).card:ℝ)≤(survivors E N t).card:=by
     exact_mod_cast card_le_card (hexc t)
   linarith [mul_nonneg hδ.le (add_nonneg hA hB),mul_assoc δ (S.card:ℝ) (T.card:ℝ)]
end Erdos787Beker
namespace Erdos787Beker
open Finset
variable {Z:Type*}
private theorem marginal {V:Type*} (F:Finset V) (n:V→Finset Z) (v:ℝ) (p:ℕ)
   (hv:∀ x∈F,((n x).card:ℝ)≤v) :
   ∑ x∈F,((n x).card:ℝ)^p≤F.card*v^p:=by
 calc _ ≤ ∑ _x∈F,v^p:=sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (hv x hx) _
      _=_:=by simp
theorem asymmetric_sifting {X Y Z:Type*} [Fintype Z] [DecidableEq Z]
   [DecidableEq X] [DecidableEq Y] (B:Finset X) (D:Finset Y)
   (hB:B.Nonempty) (hD:D.Nonempty) (L:X→Finset Z) (R:Y→Finset Z)
   (p:ℕ) {l r M δ:ℝ} (hl:0<l) (hr:0<r) (hM:0<M) (hδ:0<δ)
   (hL:∀ x∈B,((L x).card:ℝ)≤l) (hR:∀ y∈D,((R y).card:ℝ)≤r)
   (hmom:B.card*(D.card:ℝ)*M ≤ ∑ e∈B ×ˢ D,((L e.1∩R e.2).card:ℝ)^p) :
   ∃ S⊆B,∃ T⊆D,B.card*M/(4*r^p)<S.card∧D.card*M/(4*l^p)<T.card ∧
     (((S ×ˢ T).filter (fun e => ((L e.1∩R e.2).card:ℝ)^p<δ*M/2)).card:ℝ)
       < δ*S.card*T.card:=by
 classical
 let E:=(B ×ˢ D).filter (fun e => ((L e.1∩R e.2).card:ℝ)^p<δ*M/2)
 let w (e:X × Y):=((L e.1∩R e.2).card:ℝ)^p
 have hu:∑ e∈E,w e<B.card*(D.card:ℝ)*(δ*M/2):=by
   change ∑ e∈(B ×ˢ D).filter (fun e => w e<δ*M/2),w e<_
   rw [Finset.sum_filter]
   calc _ < ∑ _e∈B ×ˢ D,δ*M/2:=by
              apply Finset.sum_lt_sum_of_nonempty (hB.product hD)
              intro e _
              split_ifs with h
              · exact h
              · positivity
        _=_:=by simp [card_product]
 let a:=B.card*M/(4*r^p)
 let b:=D.card*M/(4*l^p)
 have ha:0≤a:=by dsimp [a]; positivity
 have hb:0≤b:=by dsimp [b]; positivity
 have hLM:=mul_le_mul_of_nonneg_left (marginal B L l p hL) hb
 have hRM:=mul_le_mul_of_nonneg_left (marginal D R r p hR) ha
 have hab:a*(D.card*r^p)+b*(B.card*l^p)=B.card*(D.card:ℝ)*M/2:=by
   dsimp [a,b]
   field_simp
   ring
 have hm:=mul_le_mul_of_nonneg_left ((add_le_add hRM hLM).trans hab.le) hδ.le
 obtain ⟨S,hS,T,hT,h₁,h₂,h₃⟩:=sift_rectangle B D L R E p a b δ ha hb hδ (by
   change _+(∑ e∈E,w e)<_
   linarith only [hm,hu,mul_le_mul_of_nonneg_left hmom hδ.le])
 refine ⟨S,hS,T,hT,h₁,h₂,?_⟩
 have heq:(S ×ˢ T)∩E=(S ×ˢ T).filter (fun e => ((L e.1∩R e.2).card:ℝ)^p<δ*M/2):=by
   ext e
   simp only [E,mem_inter,mem_product,mem_filter]
   grind
 rwa [heq] at h₃
end Erdos787Beker
namespace Erdos787Beker
open Finset
noncomputable def configurationTuples {G:Type*} [AddCommGroup G] [Fintype G]
   (k:ℕ) (T:Finset G):Finset (Fin k→G):=by
 classical
 exact univ.filter (fun x => (∀ i,x i∈T) ∧
   ∀ i j,i ≠ j → ∃ z∈T,x i+x j=z+z)
private theorem mem_configurationTuples {G:Type*} [AddCommGroup G] [Fintype G]
   {k:ℕ} {T:Finset G} {x:Fin k→G} (hx:x∈configurationTuples k T) :
   (∀ i,x i∈T) ∧ ∀ i j,i ≠ j → ∃ z∈T,x i+x j=z+z:=by
 classical
 exact (mem_filter.mp hx).2
theorem cyclicDensity_of_configuration_count
   (H:∃ C:ℝ,0<C ∧ ∀ k:ℕ,2≤k → ∀ (P:ℕ) [NeZero P],P.Prime→2<P →
     ∀ T:Finset (ZMod P),T.Nonempty →
       Real.exp (-(C*(k:ℝ)^68*Real.log (2*P/(T.card:ℝ))^16))*(P:ℝ)^k ≤
         (configurationTuples k T).card):CyclicDensityEstimate:=by
 classical
 obtain ⟨C,hC,H⟩:=H
 refine ⟨C+65536,by linarith,?_⟩
 intro k hk P hP hP2 T hT hfree
 let:NeZero P:=⟨hP.ne_zero⟩
 let L:=Real.log (2*P/(T.card:ℝ))
 have hn:0<(T.card:ℝ):=by exact_mod_cast hT.card_pos
 have hp:0<(P:ℝ):=by exact_mod_cast hP.pos
 have hk':1≤(k:ℝ):=by exact_mod_cast (by omega:1≤k)
 have hcard:T.card≤P:=by simpa only [ZMod.card] using T.card_le_univ
 have hL:(1/2:ℝ)≤L:=by
   apply le_trans (b:=Real.log 2) (by linarith [Real.log_two_gt_d9])
   apply Real.log_le_log (by norm_num)
   rw [le_div_iff₀ hn]
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
 have hl16:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) hL 16
 norm_num at hl16
 have hcoll:=configuration_count_le k T hfree (configurationTuples k T)
   (fun _ hx => (mem_configurationTuples hx).1) (fun _ hx => (mem_configurationTuples hx).2)
 rw [ZMod.card] at hcoll
 have hcnt:=H k hk P hP hP2 T hT
 let M:=C*(k:ℝ)^68*L^16
 change Real.exp (-M)*(P:ℝ)^k≤_ at hcnt
 have hcolR:((configurationTuples k T).card:ℝ) ≤
     (k:ℝ)*k*(P:ℝ)^(k-1):=by
   exact_mod_cast hcoll.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (Nat.sub_le _ _)))
 have hbound:=hcnt.trans hcolR
 have he:(P:ℝ)^k=P*(P:ℝ)^(k-1):=by
   conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]
 rw [he,← mul_assoc] at hbound
 have hred:=le_of_mul_le_mul_right hbound (pow_pos hp _)
 have hPbound:(P:ℝ)≤Real.exp M*((k:ℝ)*k):=by
   rw [Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)] at hred
   linarith
 have hk2:(k:ℝ)*k≤(k:ℝ)^68:=by
   rw [← sq]
   exact pow_le_pow_right₀ hk' (by decide)
 have hfac:(k:ℝ)^68≤65536*(k:ℝ)^68*L^16:=by
   have hv:=mul_le_mul_of_nonneg_left hl16 (pow_nonneg (by positivity:0≤(k:ℝ)) 68)
   linarith
 have hpoly:=(hk2.trans hfac).trans (by linarith [Real.add_one_le_exp (65536*(k:ℝ)^68*L^16)]:65536*(k:ℝ)^68*L^16≤Real.exp (65536*(k:ℝ)^68*L^16))
 calc (P:ℝ)≤Real.exp M*((k:ℝ)*k):=hPbound
      _≤Real.exp M*Real.exp (65536*(k:ℝ)^68*L^16):=by gcongr
      _=_:=by rw [← Real.exp_add]; congr 1; dsimp [M,L]; ring
end Erdos787Beker
namespace Erdos787Beker
open Finset
variable {G:Type*} [AddCommGroup G] [Fintype G]
noncomputable def selfCorrelation (f:G→ℝ) (x:G):=∑ t,f (t+x)*f t
def PositiveKernel (K:G→ℝ):Prop :=
 ∀ w:G→ℝ,0 ≤ ∑ a,∑ b,w a*w b*K (a-b)
private theorem shifted_correlation (f:G→ℝ) (a b:G) :
   selfCorrelation f (a-b) = ∑ t,f (t+a)*f (t+b):=by
 unfold selfCorrelation
 symm
 apply Fintype.sum_equiv (Equiv.addRight b)
 intro t
 change f (t+a)*f (t+b)=f ((t+b)+(a-b))*f (t+b)
 rw [show t+b+(a-b)=t+a by abel]
theorem positiveKernel_one:PositiveKernel (fun _:G => 1):=by
 intro w
 simp only [mul_one,← Finset.mul_sum,← Finset.sum_mul]
 exact mul_self_nonneg _
theorem PositiveKernel.mul_correlation {K:G→ℝ} (hK:PositiveKernel K) (f:G→ℝ) :
   PositiveKernel (fun x => K x * selfCorrelation f x):=by
 intro w
 simp_rw [shifted_correlation,Finset.mul_sum]
 calc 0 ≤ ∑ t:G,∑ a,∑ b,(w a*f (t+a))*(w b*f (t+b))*K (a-b) :=
         Finset.sum_nonneg fun t _ => hK (fun a => w a*f (t+a))
      _=_:=by
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro a _
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro b _
         apply Finset.sum_congr rfl
         intro t _
         ring
theorem positiveKernel_correlation_pow (f:G→ℝ) (p:ℕ) :
   PositiveKernel (fun x => selfCorrelation f x ^ p):=by
 induction p with
 | zero => simpa using (positiveKernel_one (G:=G))
 | succ p ih => simpa only [pow_succ] using ih.mul_correlation f
theorem correlation_moment_nonneg (f h:G→ℝ) (p:ℕ) :
   0 ≤ ∑ x,selfCorrelation h x * selfCorrelation f x ^ p:=by
 calc 0 ≤ ∑ a,∑ b,h a*h b * selfCorrelation f (a-b)^p :=
         positiveKernel_correlation_pow f p h
      _=_:=by
         symm
         change ∑ x,(∑ t,h (t+x)*h t) * selfCorrelation f x ^ p=_
         simp_rw [Finset.sum_mul]
         rw [Finset.sum_comm,Finset.sum_comm (s:=univ) (t:=univ)
           (f:=fun a b => h a*h b * selfCorrelation f (a-b)^p)]
         apply Finset.sum_congr rfl
         intro b _
         apply Fintype.sum_equiv (Equiv.addRight b)
         intro a
         simp [add_comm]
end Erdos787Beker
namespace Erdos787Beker
open Finset
private noncomputable def tensorRow {V Z:Type*} {p:ℕ} [Fintype V] (v:V→ℝ) (K:V→Z→ℝ) (t:Fin p→Z) :=
 ∑ x,v x * ∏ i,K x (t i)
private theorem expand_moment {Z:Type*} [Fintype Z] {p:ℕ} (v:Z→ℝ):(∑ z,v z)^p = ∑ t:Fin p→Z,∏ i,v (t i):=by
 simpa using (Fintype.prod_sum (f:=fun (_:Fin p) (z:Z) => v z))
private theorem tensor_identity {V W Z:Type*} [Fintype Z] (p:ℕ) [Fintype V] [Fintype W] (v:V→ℝ) (w:W→ℝ)
   (K:V→Z→ℝ) (J:W→Z→ℝ) :
   (∑ x,∑ y,v x*w y*(∑ z,K x z*J y z)^p) =
     ∑ t:Fin p→Z,tensorRow v K t*tensorRow w J t:=by
 simp_rw [expand_moment (p:=p) (fun z => _*_),Finset.prod_mul_distrib,Finset.mul_sum]
 calc _ = ∑ x,∑ t:Fin p→Z,∑ y,v x*w y*((∏ i,K x (t i)) * ∏ i,J y (t i)) :=
            sum_congr rfl fun _ _ => sum_comm
      _=_:=by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        simp only [tensorRow,Finset.sum_mul,Finset.mul_sum]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        ring
theorem decouple_moments {X Y Z:Type*} [Fintype X] [Fintype Y] [Fintype Z]
   (a:X→ℝ) (b:Y→ℝ) (F:X→Z→ℝ) (H:Y→Z→ℝ) (p:ℕ) :
   (∑ x,∑ y,a x*b y*(∑ z,F x z*H y z)^p) ≤
   max (∑ x,∑ y,a x*a y*(∑ z,F x z*F y z)^p)
       (∑ x,∑ y,b x*b y*(∑ z,H x z*H y z)^p):=by
 classical
 rw [tensor_identity p a b F H,tensor_identity p a a F F,tensor_identity p b b H H]
 have h:=Finset.sum_le_sum (s:=univ) (fun (t:Fin p→Z) _ =>
   show 2*(tensorRow a F t*tensorRow b H t)≤tensorRow a F t*tensorRow a F t+tensorRow b H t*tensorRow b H t by
     nlinarith [sq_nonneg (tensorRow a F t - tensorRow b H t)])
 rw [← Finset.mul_sum,sum_add_distrib] at h
 exact le_max_iff.mpr (by by_contra! hn; linarith [hn.1,hn.2])
end Erdos787Beker
namespace Erdos787Beker
open Finset
variable {X:Type*} [Fintype X]
private theorem moment_block_lower (w f:X→ℝ)
   (hn:∀ j:ℕ,0 ≤ ∑ x,w x*f x ^ j) {s:ℕ} (hs:0 < s) (r m:ℕ) :
   (s:ℝ)^r*(∑ x,w x*f x ^ (m+r)) ≤
     ∑ x,w x*f x ^ m*(f x+1) ^ (s*r):=by
 induction r generalizing m with
 | zero => simp
 | succ r ih =>
   let A (i:ℕ):=∑ x,w x*f x ^ (m+i)*(f x+1)^(s*r)
   have hnA (i:ℕ):0≤A i :=
     (mul_nonneg (by positivity) (hn _)).trans (ih _)
   have hexpand:(∑ x,w x*f x ^ m*(f x+1)^(s*(r+1))) =
       ∑ i∈range (s+1),(s.choose i:ℝ)*A i:=by
     simp only [Nat.mul_succ,pow_add,add_pow (f _) 1 s,one_pow,mul_one,
       Finset.mul_sum,A]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro x _
     ring
   rw [hexpand]
   have hi:1∈range (s+1):=by simp [hs]
   have hone:=Finset.single_le_sum (f:=fun i => (s.choose i:ℝ)*A i)
     (fun i _ => mul_nonneg (by positivity) (hnA i)) hi
   simp only [Nat.choose_one_right] at hone
   apply le_trans _ hone
   have h:=mul_le_mul_of_nonneg_left (ih (m+1)) (Nat.cast_nonneg s (α:=ℝ))
   simpa only [A,Nat.add_right_comm m r 1,Nat.add_assoc,Nat.add_comm 1 r,
     pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
theorem unbalance_even_moment (w f:X→ℝ) {ε:ℝ} (hε:0<ε) (hε₁:ε≤1)
   {p:ℕ} (hp:0<p) (heven:Even p)
   (hn:∀ j:ℕ,0 ≤ ∑ x,w x*f x ^ j)
   (hmom:ε^p ≤ ∑ x,w x * |f x|^p) :
   ∃ q:ℕ,0<q∧Even q∧(q:ℝ)≤3*p/ε ∧
     (1+ε/8)^q ≤ ∑ x,w x*(f x+1)^q:=by
 let s:ℕ:=⌈2/ε⌉₊
 have hs:0 < s:=Nat.ceil_pos.mpr (by positivity)
 have hs₁:2/ε≤(s:ℝ):=Nat.le_ceil _
 have hs₂:(s:ℝ)<2/ε+1:=Nat.ceil_lt_add_one (by positivity)
 have hse:(s:ℝ)*ε≤3:=by
   have hi:=(lt_div_iff₀ hε).mp (show (s:ℝ)-1<2/ε by linarith)
   linarith
 have hse':2≤(s:ℝ)*ε:=(div_le_iff₀ hε).mp hs₁
 refine ⟨s*p,Nat.mul_pos hs hp,heven.mul_left s,?_,?_⟩
 · rw [le_div_iff₀ hε,Nat.cast_mul]
   linarith [mul_le_mul_of_nonneg_right hse (Nat.cast_nonneg p (α:=ℝ))]
 have hbase:(1+ε/8)^s≤(2:ℝ):=by
   calc (1+ε/8)^s≤(Real.exp (ε/8))^s:=by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (ε/8)]
        _=Real.exp ((s:ℝ)*(ε/8)):=(Real.exp_nat_mul _ _).symm
        _≤Real.exp (Real.log 2):=Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
        _=_:=Real.exp_log (by norm_num)
 have he:=moment_block_lower w f hn hs p 0
 simp only [zero_add,pow_zero,mul_one] at he
 simp_rw [heven.pow_abs] at hmom
 calc (1+ε/8)^(s*p)≤(2:ℝ)^p:=by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) hbase _
      _≤((s:ℝ)*ε)^p:=pow_le_pow_left₀ (by norm_num) hse' _
      _=(s:ℝ)^p*ε^p:=mul_pow _ _ _
      _≤_:=(mul_le_mul_of_nonneg_left hmom (by positivity)).trans he
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
omit [AddCommGroup G] [Fintype G] in
private lemma uniformMass_nonneg (A:Finset G) (y:G):0≤uniformMass A y:=by
 unfold uniformMass
 split_ifs <;> positivity
omit [AddCommGroup G] in
private lemma sum_uniformMass {A:Finset G} (hA:A.Nonempty):∑ y,uniformMass A y=1:=by
 simp [uniformMass,hA.card_ne_zero]
omit [DecidableEq G] in
private lemma massConv_comm (f g:G→ℝ) (x:G):massConv f g x = massConv g f x:=by
 unfold massConv
 apply Fintype.sum_equiv (Equiv.subLeft x)
 intro y
 simp [mul_comm]
theorem BohrSet.uniformMass_conv_error (B:BohrSet G) (hB:B.Regular)
   (A:Finset G) (hA:A.Nonempty) (hAB:A⊆B.carrier)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) {x:G}
   (hx:x∈(B.dilate τ).carrier) :
   |massConv (uniformMass B.carrier) (uniformMass A) x - (B.carrier.card:ℝ)⁻¹| ≤
     (200*((max B.rank 1:ℕ):ℝ)*τ)*(A.card:ℝ)⁻¹:=by
 have he (y:G):uniformMass B.carrier (x-y)=uniformMass B.carrier (y-x):=by
   rw [show x-y = -(y-x) by abel]
   simp only [uniformMass,BohrSet.neg_mem_iff]
 have hid:∑ y,uniformMass B.carrier y*uniformMass A y=(B.carrier.card:ℝ)⁻¹:=by
   convert (congrArg ((B.carrier.card:ℝ)⁻¹ * ·) (sum_uniformMass hA)) using 1
   · rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro y _
     by_cases h:y∈A
     · simp [uniformMass,hAB h]
     · simp [uniformMass,h]
   · simp
 rw [← hid,massConv,← sum_sub_distrib]
 simp_rw [he,← sub_mul]
 calc _ ≤ ∑ y,|(uniformMass B.carrier (y-x) - uniformMass B.carrier y)*uniformMass A y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y,|uniformMass B.carrier (y-x) - uniformMass B.carrier y| * (A.card:ℝ)⁻¹:=by
          apply sum_le_sum
          intro y _
          rw [abs_mul,abs_of_nonneg (uniformMass_nonneg _ _)]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          unfold uniformMass
          split_ifs <;> first | rfl | positivity
      _≤_:=by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (BohrSet.regular_translate_variation hB hτ hx) (by positivity)
theorem subset_moment_lifting {X:Type*} (C D:Finset X) (hC:C.Nonempty) (hCD:C⊆D)
   {p:ℕ} (he:Even p) (hsize:D.card≤2^p*C.card) (f:X→ℝ) :
   (D.card:ℝ)*(|(∑ x∈C,f x)/C.card| / 2)^p ≤ ∑ x∈D,|f x|^p:=by
 classical
 have hc:0<(C.card:ℝ):=by exact_mod_cast hC.card_pos
 have hw:∑ _x∈C,(C.card:ℝ)⁻¹=1:=by simp [hc.ne']
 have hj:=Real.pow_arith_mean_le_arith_mean_pow_of_even C (fun _ => (C.card:ℝ)⁻¹) f
     (fun _ _ => by positivity) hw he
 simp only [← div_eq_inv_mul] at hj
 rw [← sum_div,← sum_div] at hj
 have hD:(D.card:ℝ)≤2^p*(C.card:ℝ):=by exact_mod_cast hsize
 calc (D.card:ℝ)*(|(∑ x∈C,f x)/C.card|/2)^p ≤
         (2^p*(C.card:ℝ))*(|(∑ x∈C,f x)/C.card|/2)^p :=
           mul_le_mul_of_nonneg_right hD (by positivity)
      _=(C.card:ℝ)*((∑ x∈C,f x)/C.card)^p:=by
        rw [div_pow,he.pow_abs]; field_simp
      _ ≤ ∑ x∈C,(f x)^p:=by linarith [(le_div_iff₀ hc).mp hj]
      _ ≤ ∑ x∈D,|f x|^p:=by
        simp_rw [he.pow_abs]
        exact sum_le_sum_of_subset_of_nonneg hCD (fun i _ _ => he.pow_nonneg _)
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
theorem BohrSet.centering_error (B:BohrSet G) (hB:B.Regular)
   {A D:Finset G} (ha:A.Nonempty) (hd:D.Nonempty)
   (hA:A⊆B.carrier) (hD:D⊆B.carrier)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) {x:G}
   (hx:x∈(B.dilate τ).carrier) :
   |massConv (uniformMass A) (uniformMass D) x - (B.carrier.card:ℝ)⁻¹ -
     massConv (uniformMass A - uniformMass B.carrier) (uniformMass D - uniformMass B.carrier) x| ≤
     (200*((max B.rank 1:ℕ):ℝ)*τ) *
       ((A.card:ℝ)⁻¹+(D.card:ℝ)⁻¹+(B.carrier.card:ℝ)⁻¹):=by
 let μ:=uniformMass B.carrier
 let c:=(B.carrier.card:ℝ)⁻¹
 let eA:=massConv (uniformMass A) μ x - c
 let eD:=massConv μ (uniformMass D) x - c
 let eB:=massConv μ μ x - c
 have h1:=B.uniformMass_conv_error hB A ha hA hτ hx
 rw [massConv_comm] at h1
 have h2:=B.uniformMass_conv_error hB D hd hD hτ hx
 have h3:=B.uniformMass_conv_error hB B.carrier B.carrier_nonempty (fun _ h => h) hτ hx
 have heq:massConv (uniformMass A) (uniformMass D) x - c -
     massConv (uniformMass A - μ) (uniformMass D - μ) x=eA+eD - eB:=by
   dsimp only [eA,eD,eB,massConv,Pi.sub_apply]
   simp_rw [sub_mul,mul_sub,sum_sub_distrib]
   ring
 change |massConv (uniformMass A) (uniformMass D) x - c -
     massConv (uniformMass A - μ) (uniformMass D - μ) x| ≤ _
 rw [heq]
 calc _ ≤ |eA| + |eD| + |eB|:=(abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _≤_:=by dsimp [eA,eD,eB,μ,c]; linarith only [h1,h2,h3]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped BigOperators
private theorem grid_avg_pair {U V:Type*} [Fintype U] [Fintype V] (f:U × V→ℝ) :
   (𝔼 z,f z)=𝔼 u,𝔼 v,f (u,v):=by
 simpa using expect_product (univ:Finset U) (univ:Finset V) f
private theorem grid_refresh {I X:Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
   (i:I) (f:(I→X)→ℝ) :
   (𝔼 x,f x)=𝔼 x,𝔼 a,f (Function.update x i a):=by
 classical
 let swap:((I→X) × X)→((I→X) × X):=fun z => (Function.update z.1 i z.2,z.1 i)
 have hinv:Function.Involutive swap:=by
   rintro ⟨x,a⟩
   simp [swap]
 let e:((I→X) × X) ≃ ((I→X) × X):=hinv.toPerm
 calc
   _=𝔼 x:I→X,𝔼 _a:X,f x:=by simp [expect_const]
   _=𝔼 z:(I→X) × X,f z.1:=(grid_avg_pair (fun z:(I→X) × X => f z.1)).symm
   _=𝔼 z:(I→X) × X,f (Function.update z.1 i z.2) :=
     Fintype.expect_equiv e _ _ (by
       rintro ⟨x,a⟩
       change f x=f (Function.update (Function.update x i a) i (x i))
       simp)
   _=_:=grid_avg_pair (fun z:(I→X) × X => f (Function.update z.1 i z.2))
private noncomputable def gridEvent {I J X Y:Type*}
   (A:X→Y→Prop) (E:Finset (I × J)) (x:I→X) (y:J→Y):ℝ:=by
 classical
 exact if ∀ e∈E,A (x e.1) (y e.2) then 1 else 0
noncomputable def gridCount {I J X Y:Type*} [Fintype I] [Fintype J] [Fintype X]
   [Fintype Y] [DecidableEq I] [DecidableEq J] (A:X→Y→Prop) (E:Finset (I × J)):ℝ :=
 𝔼 x:I→X,𝔼 y:J→Y,gridEvent A E x y
private theorem gridCount_refresh {I J X Y:Type*} [Fintype I] [Fintype J] [Fintype X]
   [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq I] [DecidableEq J]
   (i:I) (j:J) (f:(I→X)→(J→Y)→ℝ) :
   (𝔼 x,𝔼 y,f x y) =
   𝔼 x,𝔼 y,𝔼 a,𝔼 b,f (Function.update x i a) (Function.update y j b):=by
 rw [grid_refresh i (fun x => 𝔼 y,f x y)]
 apply expect_congr rfl
 intro x _
 simp_rw [grid_refresh j (f (Function.update x i _))]
 rw [expect_comm]
private noncomputable def rectMass {X Y:Type*} [Fintype X] [Fintype Y]
   (A:X→Y→Prop) (S:Finset X) (T:Finset Y):ℝ:=by
 classical
 exact 𝔼 a,𝔼 b,if a∈S∧b∈T∧A a b then 1 else 0
private theorem grid_slice {I J X Y:Type*} [DecidableEq I] [DecidableEq J]
   [Fintype X] [Fintype Y] (A:X→Y→Prop) (E:Finset (I × J))
   (i:I) (j:J) (h:(i,j) ∉ E) (x:I→X) (y:J→Y) :
   ∃ (S:Finset X) (T:Finset Y),
     (𝔼 a,𝔼 b,gridEvent A E (Function.update x i a) (Function.update y j b)) =
       rectMass (fun _ _ => True) S T ∧
     (𝔼 a,𝔼 b,gridEvent A (insert (i,j) E) (Function.update x i a) (Function.update y j b)) =
       rectMass A S T:=by
 classical
 let S:=univ.filter fun a => ∀ e∈E,e.2 ≠ j→A (Function.update x i a e.1) (y e.2)
 let T:=univ.filter fun b => ∀ e∈E,e.2=j→A (x e.1) b
 have eqv (a:X) (b:Y) :
     (∀ e∈E,A (Function.update x i a e.1) (Function.update y j b e.2))↔a∈S∧b∈T:=by
   simp only [S,T,mem_filter,mem_univ,true_and]
   have hn (e:I × J) (he:e∈E) (hj:e.2=j):e.1 ≠ i:=by
     rintro hi
     have heq:e=(i,j):=Prod.ext hi hj
     exact h (heq ▸ he)
   constructor
   · intro H
     exact ⟨fun e he hj => by simpa [Function.update_of_ne hj] using H e he,
       fun e he hj => by simpa [Function.update_of_ne (hn e he hj),hj] using H e he⟩
   · rintro ⟨H,K⟩ e he
     by_cases hj:e.2=j
     · simpa [Function.update_of_ne (hn e he hj),hj] using K e he hj
     · simpa [Function.update_of_ne hj] using H e he hj
 refine ⟨S,T,?_,?_⟩
 · simp only [rectMass,gridEvent,eqv,and_true]
 · simp only [rectMass,gridEvent,forall_mem_insert,eqv,Function.update_self,and_comm,and_left_comm]
private theorem grid_insert_bound {I J X Y:Type*} [Fintype I] [Fintype J] [Fintype X]
   [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq I] [DecidableEq J]
   (A:X→Y→Prop) (E:Finset (I × J)) (i:I) (j:J) (h:(i,j) ∉ E)
   {c η:ℝ} (H:∀ (S:Finset X) (T:Finset Y),
     rectMass A S T≤c*rectMass (fun _ _ => True) S T+η) :
   gridCount A (insert (i,j) E)≤c*gridCount A E+η:=by
 classical
 unfold gridCount
 rw [gridCount_refresh i j (gridEvent A (insert (i,j) E)),gridCount_refresh i j (gridEvent A E)]
 simp_rw [mul_expect]
 calc
   _≤𝔼 x,𝔼 y,(c*(𝔼 a,𝔼 b,gridEvent A E (Function.update x i a) (Function.update y j b))+η):=by
     apply expect_le_expect
     intro x _
     apply expect_le_expect
     intro y _
     obtain ⟨S,T,h₁,h₂⟩:=grid_slice A E i j h x y
     rw [h₁,h₂]
     exact H S T
   _=_:=by simp [expect_add_distrib,mul_expect,expect_const]
private theorem grid_upper {I J X Y:Type*} [Fintype I] [Fintype J] [Fintype X]
   [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq I] [DecidableEq J] (A:X→Y→Prop)
   {c η:ℝ} (hc:0≤c) (hc₁:c≤1) (hη:0≤η)
   (H:∀ (S:Finset X) (T:Finset Y),
     rectMass A S T≤c*rectMass (fun _ _ => True) S T+η) (E:Finset (I × J)) :
   gridCount A E≤c^E.card+E.card*η:=by
 classical
 induction E using Finset.induction_on with
 | empty => simp [gridCount,gridEvent,expect_const]
 | insert e E he ih =>
   obtain ⟨i,j⟩:=e
   calc
     _≤c*gridCount A E+η:=grid_insert_bound A E i j he H
     _≤c*(c^E.card+E.card*η)+η:=by gcongr
     _≤_:=by
       rw [card_insert_of_notMem he,pow_succ,Nat.cast_add,Nat.cast_one]
       nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) (mul_nonneg (Nat.cast_nonneg E.card) hη)]
noncomputable def rectAverage {X Y:Type*} (A:X→Y→Prop) (S:Finset X)
   (T:Finset Y):ℝ:=by
 classical
 exact 𝔼 a∈S,𝔼 b∈T,if A a b then 1 else 0
private theorem rect_factor {X Y:Type*} [Fintype X] [Fintype Y]
   (A:X→Y→Prop) (S:Finset X) (T:Finset Y) :
   rectMass A S T=(S.dens:ℝ)*(T.dens:ℝ)*rectAverage A S T:=by
 classical
 have pt (a:X) (b:Y):(if a∈S∧b∈T∧A a b then (1:ℝ) else 0) =
     if a∈S then (if b∈T then (if A a b then 1 else 0) else 0) else 0:=by
   split_ifs <;> tauto
 simp only [rectMass,pt]
 have row (a:X):(𝔼 b,if a∈S then (if b∈T then (if A a b then (1:ℝ) else 0) else 0) else 0)
     = if a∈S then (T.dens:ℝ)*(𝔼 b∈T,if A a b then 1 else 0) else 0:=by
   by_cases h:a∈S <;> simp [h,Algebra.smul_def]
 simp_rw [row]
 rw [Fintype.expect_ite_mem,← mul_expect]
 simp [rectAverage,Algebra.smul_def,mul_assoc]
theorem dense_rectangle_of_grid_count {I J X Y:Type*} [Fintype I] [Fintype J]
   [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq I] [DecidableEq J] (A:X→Y→Prop)
   (E:Finset (I × J)) {c η:ℝ} (hc:0≤c) (hc₁:c≤1) (hη:0<η)
   (hgrid:c^E.card+E.card*η<gridCount A E) :
   ∃ (S:Finset X) (T:Finset Y),η<(S.dens:ℝ)∧η<(T.dens:ℝ) ∧
     c<rectAverage A S T:=by
 classical
 have hex:∃ (S:Finset X) (T:Finset Y),
     c*rectMass (fun _ _ => True) S T+η<rectMass A S T:=by
   by_contra! h
   exact (not_lt_of_ge (grid_upper A hc hc₁ hη.le h E)) hgrid
 obtain ⟨S,T,h⟩:=hex
 have full:rectMass (fun _ _ => True) S T=(S.dens:ℝ)*(T.dens:ℝ):=by
   by_cases hs:S.Nonempty
   · by_cases ht:T.Nonempty
     · simp [rect_factor,rectAverage,expect_const hs,expect_const ht]
     · simp [not_nonempty_iff_eq_empty.mp ht,rect_factor]
   · simp [not_nonempty_iff_eq_empty.mp hs,rect_factor]
 rw [full,rect_factor] at h
 have hs₀:0≤(S.dens:ℝ):=by positivity
 have ht₀:0≤(T.dens:ℝ):=by positivity
 have hs₁:(S.dens:ℝ)≤1:=by exact_mod_cast S.dens_le_one
 have ht₁:(T.dens:ℝ)≤1:=by exact_mod_cast T.dens_le_one
 have havg:rectAverage A S T≤1:=by
   by_cases hs:S.Nonempty
   · by_cases ht:T.Nonempty
     · exact expect_le hs fun a _ => expect_le ht fun b _ => by split_ifs <;> norm_num
     · simp [rectAverage,not_nonempty_iff_eq_empty.mp ht]
   · simp [rectAverage,not_nonempty_iff_eq_empty.mp hs]
 have hv:=mul_le_mul_of_nonneg_left havg (mul_nonneg hs₀ ht₀)
 have hst:η<(S.dens:ℝ)*(T.dens:ℝ):=by
   linarith [mul_nonneg hc (mul_nonneg hs₀ ht₀)]
 refine ⟨S,T,hst.trans_le (mul_le_of_le_one_right hs₀ ht₁),
   hst.trans_le (mul_le_of_le_one_left ht₀ hs₁),?_⟩
 by_contra! hh
 linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hs₀ ht₀)]
theorem dense_rectangle_of_grid_gain {I J X Y:Type*} [Fintype I] [Fintype J]
   [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq I] [DecidableEq J] (A:X→Y→Prop)
   (E:Finset (I × J)) (hE:E.Nonempty) {α δ:ℝ} (ha:0<α) (hd:0<δ)
   (hgrid:((1+δ)*α)^E.card≤gridCount A E) :
   ∃ (S:Finset X) (T:Finset Y),δ/4*α^E.card<(S.dens:ℝ) ∧
     δ/4*α^E.card<(T.dens:ℝ)∧(1+δ/2)*α<rectAverage A S T:=by
 classical
 have hcount:gridCount A E≤1:=by
   apply expect_le univ_nonempty
   intro x _
   apply expect_le univ_nonempty
   intro y _
   unfold gridEvent
   split_ifs <;> norm_num
 have hroot:(1+δ)*α≤1:=by
   by_contra! hh
   exact (not_lt_of_ge (hgrid.trans hcount)) (one_lt_pow₀ hh hE.card_pos.ne')
 have hgap (n:ℕ):(1+δ/2)^n+(n:ℝ)*(δ/2)≤(1+δ)^n:=by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [pow_succ,pow_succ,Nat.cast_succ]
     have hu:1≤(1+δ/2)^n:=one_le_pow₀ (by linarith)
     have hmul:=mul_le_mul_of_nonneg_right ih (show 0≤1+δ by linarith)
     nlinarith [mul_nonneg (sub_nonneg.mpr hu) hd.le,
       mul_nonneg (Nat.cast_nonneg n:0≤(n:ℝ)) (sq_nonneg δ)]
 apply dense_rectangle_of_grid_count A E (by positivity) (by nlinarith) (by positivity)
 apply lt_of_lt_of_le _ hgrid
 rw [mul_pow,mul_pow]
 have hn:0<(E.card:ℝ):=by exact_mod_cast hE.card_pos
 have hp:0<α^E.card:=pow_pos ha _
 have hh:=mul_le_mul_of_nonneg_right (hgap E.card) hp.le
 nlinarith [mul_pos (mul_pos hn hd) hp]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped ZMod
theorem cyclic_fourier_smoothing {P:ℕ} [NeZero P] (W F:ZMod P→ℂ)
   (r:ℕ) {ν:ℝ} (hν:0≤ν) (t:ZMod P) (hW:∀ k,‖W k‖ ≤ 1)
   (ht:∀ k,1/2 ≤ ‖W k‖ → ‖ZMod.stdAddChar (k*t) - 1‖ ≤ ν) (x:ZMod P) :
   ‖ZMod.dft.symm (fun k => W k ^ r*F k) (x+t) -
     ZMod.dft.symm (fun k => W k ^ r*F k) x‖ ≤
     (P:ℝ)⁻¹*((ν+2*(1/2:ℝ)^r) * ∑ k,‖F k‖):=by
 let χ:=ZMod.stdAddChar (N:=P)
 have unit (a:ZMod P):‖χ a‖ = 1:=Circle.norm_coe _
 have cutoff (k:ZMod P):‖χ (k*t) - 1‖ * ‖W k‖^r≤ν+2*(1/2:ℝ)^r:=by
   by_cases h:1/2 ≤ ‖W k‖
   · have hw:‖W k‖^r≤1:=pow_le_one₀ (norm_nonneg _) (hW k)
     exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans ((ht k h).trans (le_add_of_nonneg_right (by positivity)))
   · have hc:‖χ (k*t) - 1‖ ≤ 2:=by
       have hh:=norm_sub_le (χ (k*t)) 1
       rw [unit,norm_one] at hh
       linarith
     have hw:=pow_le_pow_left₀ (norm_nonneg (W k)) (le_of_not_ge h) r
     exact (mul_le_mul hc hw (pow_nonneg (norm_nonneg _) _) (by norm_num)).trans (by linarith)
 simp only [ZMod.invDFT_apply,smul_eq_mul,← mul_sub,← sum_sub_distrib,norm_mul,norm_inv,
   Complex.norm_natCast]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 calc
   _ ≤ ∑ k:ZMod P,‖χ (k*(x+t))*(W k^r*F k) - χ (k*x)*(W k^r*F k)‖ :=
     norm_sum_le _ _
   _ ≤ ∑ k,(ν+2*(1/2:ℝ)^r) * ‖F k‖:=by
     apply sum_le_sum
     intro k _
     rw [mul_add,AddChar.map_add_eq_mul,
       show χ (k*x)*χ (k*t)*(W k^r*F k) - χ (k*x)*(W k^r*F k) =
         χ (k*x)*(χ (k*t) - 1)*W k^r*F k by ring]
     simp only [norm_mul,norm_pow,unit,one_mul]
     exact mul_le_mul_of_nonneg_right (cutoff k) (norm_nonneg _)
   _=_:=(mul_sum ..).symm
end Erdos787Beker
namespace Erdos787Beker
theorem density_increment_path {S:Type*} (density:S→ℝ) (step:S→S→Prop)
   (good:S→Prop) {g:ℝ} (hg:0<g) (hg₁:g≤1)
   (hcap:∀ x,density x≤1)
   (hstep:∀ x,¬ good x → ∃ y,step x y∧(1+g)*density x≤density y)
   (start:S) (hstart:0<density start) :
   ∃ (t:ℕ) (path:ℕ→S),path 0 = start∧good (path t) ∧
     (∀ n<t,step (path n) (path (n+1))∧(1+g)*density (path n)≤density (path (n+1))) ∧
     (t:ℝ)*g≤2*Real.log ((density start)⁻¹):=by
 classical
 let next (x:S):=if h:¬good x then (hstep x h).choose else x
 let path (n:ℕ):=next^[n] start
 have pstep (n:ℕ) (h:¬good (path n)):step (path n) (path (n+1)) ∧
     (1+g)*density (path n)≤density (path (n+1)):=by
   have he:path (n+1)=next (path n):=Function.iterate_succ_apply' _ _ _
   rw [he]
   simpa [next,h] using (hstep (path n) h).choose_spec
 have growth (n:ℕ) (h:∀ j<n,¬good (path j)) :
     (1+g)^n*density start≤density (path n):=by
   induction n with
   | zero => simp [path]
   | succ n ih =>
     calc
       _=(1+g)*((1+g)^n*density start):=by rw [pow_succ]; ring
       _≤(1+g)*density (path n) :=
         mul_le_mul_of_nonneg_left (ih fun j hj => h j (by omega)) (by linarith)
       _≤_:=(pstep n (h n (by omega))).2
 have bound (n:ℕ) (h:∀ j<n,¬good (path j)) :
     (n:ℝ)*g≤2*Real.log ((density start)⁻¹):=by
   have hbase:0<1+g:=by linarith
   have v:=Real.log_le_log (mul_pos (pow_pos hbase n) hstart) ((growth n h).trans (hcap _))
   rw [Real.log_mul (pow_pos hbase n).ne' hstart.ne',Real.log_pow,Real.log_one] at v
   have u:=Real.le_log_one_add_of_nonneg hg.le
   have hl:g/2≤Real.log (1+g):=by
     apply le_trans _ u
     apply (le_div_iff₀ (by linarith:0<g+2)).2
     nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
   rw [Real.log_inv]
   linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n:(0:ℝ)≤n)]
 have hex:∃ n,good (path n):=by
   by_contra! h
   obtain ⟨n,hn⟩:=exists_nat_gt (2*Real.log ((density start)⁻¹)/g)
   exact (not_lt_of_ge (bound n fun j _ => h j)) ((div_lt_iff₀ hg).mp hn)
 let t:=Nat.find hex
 have hbefore (j:ℕ) (hj:j<t):¬good (path j):=Nat.find_min hex hj
 exact ⟨t,path,rfl,Nat.find_spec hex,fun j hj => pstep j (hbefore j hj),bound t hbefore⟩
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped ComplexConjugate
theorem cyclic_parseval {P:ℕ} [NeZero P] (f:ZMod P→ℂ) :
   (∑ k,‖ZMod.dft f k‖^2)=(P:ℝ)* ∑ x,‖f x‖^2:=by
 let F:=ZMod.dft f
 let χ:=ZMod.stdAddChar (N:=P)
 have inv (x:ZMod P):∑ k,χ (k*x)*F k=(P:ℂ)*f x:=by
   have hx:=congrFun (ZMod.dft.symm_apply_apply f) x
   rw [ZMod.invDFT_apply,smul_eq_mul] at hx
   simp only [smul_eq_mul] at hx
   exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (NeZero.ne P))).mp hx
 have adj (x:ZMod P):∑ k,χ (-(x*k))*conj (F k)=(P:ℂ)*conj (f x):=by
   have hx:=congrArg (starRingEnd ℂ) (inv x)
   simpa only [map_sum,map_mul,map_natCast,← AddChar.map_neg_eq_conj,mul_comm _ x] using hx
 have heq:∑ k,F k*conj (F k)=(P:ℂ) * ∑ x,f x*conj (f x):=by
   calc
     _ = ∑ k,∑ x,f x*(χ (-(x*k))*conj (F k)):=by
       apply sum_congr rfl
       intro k _
       conv_lhs => lhs; rw [show F k = ∑ x,χ (-(x*k))*f x by simp [F,χ,ZMod.dft_apply]]
       rw [sum_mul]
       apply sum_congr rfl
       intro x _
       ring
     _=_:=by
       rw [sum_comm,mul_sum]
       apply sum_congr rfl
       intro x _
       rw [← mul_sum,adj]
       ring
 simpa only [Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum,
   ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_inj] using heq
end Erdos787Beker
namespace Erdos787Beker
open Finset
variable {X Y:Type*} [Fintype X] [Fintype Y]
noncomputable def rowGram (J:X→Y→ℝ) (x z:X):ℝ :=
 (∑ y,J x y*J z y)/Fintype.card Y
noncomputable def twoRowGridMoment (J:X→Y→ℝ) (p:ℕ):ℝ :=
 ∑ u:X × X,((Fintype.card X:ℝ)^2)⁻¹*rowGram J u.1 u.2 ^ p
theorem twoRowGridMoment_nonneg (J:X→Y→ℝ) (p:ℕ):0≤twoRowGridMoment J p:=by
 classical
 have h:=tensor_identity p (fun _:X => (1:ℝ)) (fun _:X => (1:ℝ)) J J
 simp only [one_mul] at h
 have hsum:0 ≤ ∑ x,∑ z,(∑ y,J x y*J z y)^p:=by
   rw [h]
   exact sum_nonneg fun _ _ => mul_self_nonneg _
 unfold twoRowGridMoment rowGram
 rw [Fintype.sum_prod_type]
 simp_rw [div_pow,div_eq_mul_inv,← mul_assoc,← sum_mul,← mul_sum]
 positivity
theorem centered_grid_boost [Nonempty Y] (J:X→Y→ℝ) (hJ:∀ x,∑ y,J x y=0)
   {p:ℕ} (hp:0<p) (he:Even p) {η:ℝ} (hη:0<η) (hη₁:η≤1)
   (hlarge:η^(2*p)≤twoRowGridMoment J p) :
   ∃ q:ℕ,0<q∧Even q∧(q:ℝ)≤3*p/η^2 ∧
     (1+η^2/20)^(2*q)≤twoRowGridMoment (fun x y => J x y+1) q:=by
 classical
 let w:=fun _:X × X => ((Fintype.card X:ℝ)^2)⁻¹
 let f:=fun z:X × X => rowGram J z.1 z.2
 have hgram (u v:X):rowGram (fun x y => J x y+1) u v=rowGram J u v+1:=by
   simp only [rowGram,add_mul,mul_add,one_mul,mul_one,sum_add_distrib,hJ,
     sum_const,card_univ,nsmul_eq_mul,zero_add,add_zero]
   field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α:=Y))]
 have hpos:0<η^2:=by positivity
 have hle:η^2≤1:=pow_le_one₀ hη.le hη₁
 have hm:(η^2)^p ≤ ∑ x,w x * |f x|^p:=by
   simpa only [twoRowGridMoment,w,f,he.pow_abs,pow_mul] using hlarge
 obtain ⟨q,hq,hev,hq',h⟩:=unbalance_even_moment w f hpos hle hp he
   (fun j => twoRowGridMoment_nonneg J j) hm
 refine ⟨q,hq,hev,hq',?_⟩
 rw [twoRowGridMoment]
 simp_rw [hgram]
 apply le_trans _ h
 rw [pow_mul]
 apply pow_le_pow_left₀ (by positivity)
 nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hle)]
end Erdos787Beker
namespace Erdos787Beker
theorem density_increment_budget {K L C:ℝ} (hK:1≤K) (hL:1≤L) (hC:1≤C)
   (t:ℕ) (ht:(t:ℝ)≤C*K^5*L) (d w:ℕ→ℝ)
   (hd₁:∀ s≤t,1≤d s)
   (hd:∀ s≤t,d s≤(2*s+1:ℝ)*(s+1)* (C*K^46*L^11))
   (hstart:w 0≤0)
   (hw:∀ s<t,w (s+1)≤w s+C*(K*(1+Real.log (d s)+L)+K^6*L^2)) :
   C*(K^2*Real.log K)*d t*(1+Real.log (d t)+L)+2*K*d t*w t ≤
     3000*C^8*K^68*L^16:=by
 have hK₀:0<K:=by linarith
 have hL₀:0<L:=by linarith
 have hC₀:0<C:=by linarith
 have hM:1≤C*K^5*L:=one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK)) hL
 have hrank (s:ℕ) (hs:s≤t):d s≤6*C^3*K^56*L^13:=by
   have hs':=(Nat.cast_le.mpr hs:(s:ℝ)≤t).trans ht
   calc
     _≤_:=hd s hs
     _≤(3*(C*K^5*L))*(2*(C*K^5*L))*(C*K^46*L^11):=by gcongr <;> linarith
     _=_:=by ring
 have hCL:C*K*L≥1:=one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le hC hK) hL
 have hCLc:C≤C*K*L:=by
   calc C=C*1*1:=by ring
        _≤_:=by gcongr
 have hCLk:K≤C*K*L:=by
   calc K=1*K*1:=by ring
        _≤_:=by gcongr
 have hCLl:L≤C*K*L:=by
   calc L=1*1*L:=by ring
        _≤_:=by gcongr
 have hlog (s:ℕ) (hs:s≤t):1+Real.log (d s)+L≤80*C*K*L:=by
   have H:=Real.log_le_log (lt_of_lt_of_le zero_lt_one (hd₁ s hs)) (hrank s hs)
   rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
     Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at H
   have hc:=Real.log_le_sub_one_of_pos hC₀
   have hk:=Real.log_le_sub_one_of_pos hK₀
   have hl:=Real.log_le_sub_one_of_pos hL₀
   have h6:=Real.log_le_sub_one_of_pos (by norm_num:0<(6:ℝ))
   push_cast at H
   linarith
 have hK26:K^2≤K^6:=pow_le_pow_right₀ hK (by decide)
 have hL12:L≤L^2:=by simpa using pow_le_pow_right₀ hL (show 1≤2 by decide)
 have hlocal (s:ℕ) (hs:s<t) :
     w (s+1)≤w s+81*C^2*K^6*L^2:=by
   apply (hw s hs).trans
   apply add_le_add_right
   calc
     _≤C*(K*(80*C*K*L)+K^6*L^2):=by gcongr; exact hlog s hs.le
     _=C*(80*C*(K^2)*L+1*(K^6)*L^2):=by ring
     _≤C*(80*C*(K^6)*L^2+C*(K^6)*L^2):=by gcongr
     _=_:=by ring
 have htelescope (s:ℕ) (hs:s≤t):w s≤(s:ℝ)*(81*C^2*K^6*L^2):=by
   induction s with
   | zero => simpa using hstart
   | succ s ih =>
     rw [Nat.cast_succ,add_mul,one_mul]
     exact (hlocal s hs).trans (add_le_add_left (ih (by omega)) _)
 have hwidth:w t≤81*C^3*K^11*L^3:=by
   calc
     _≤_:=htelescope t le_rfl
     _≤(C*K^5*L)*(81*C^2*K^6*L^2):=by gcongr
     _=_:=by ring
 have hg:0≤1+Real.log (d t)+L:=by
   linarith [Real.log_nonneg (hd₁ t le_rfl)]
 have hcost:C*(K^2*Real.log K)*d t*(1+Real.log (d t)+L)≤480*C^5*K^60*L^14:=by
   calc
     _≤C*(K^2*K)*(6*C^3*K^56*L^13)*(80*C*K*L):=by
       gcongr
       all_goals first | exact (Real.log_le_sub_one_of_pos hK₀).trans (by linarith)
                       | exact hrank t le_rfl | exact hlog t le_rfl | linarith [hd₁ t le_rfl]
     _=_:=by ring
 have hterminal:2*K*d t*w t≤972*C^6*K^68*L^16:=by
   calc
     _≤2*K*d t*(81*C^3*K^11*L^3):=by
       apply mul_le_mul_of_nonneg_left hwidth
       exact mul_nonneg (by positivity) ((hd₁ t le_rfl).trans' zero_le_one)
     _≤2*K*(6*C^3*K^56*L^13)*(81*C^3*K^11*L^3):=by gcongr; exact hrank t le_rfl
     _=_:=by ring
 have h1:480*C^5*K^60*L^14≤480*C^8*K^68*L^16:=by gcongr <;> norm_num
 have h2:972*C^6*K^68*L^16≤972*C^8*K^68*L^16:=by gcongr; norm_num
 linarith [hcost.trans h1,hterminal.trans h2,show 0≤C^8*K^68*L^16 by positivity]
end Erdos787Beker
namespace Erdos787Beker
open Finset
theorem count_of_density_increment {S F:Type*} [DecidableEq F]
   (freq:S→Finset F) (density loss count:S→ℝ)
   (shift:ℤ→F→F) (hz:∀ x,shift 0 x=x)
   (hadd:∀ a b x,shift a (shift b x) = shift (a+b) x)
   (start:S) {K L C:ℝ} (hK:1≤K) (hL:1≤L) (hC:1≤C)
   (hstart:0<density start) (hL₀:Real.log ((density start)⁻¹)≤L)
   (hcap:∀ x,density x≤1) (hfreq:∀ x,(freq x).Nonempty)
   (hseed:(freq start).card=1) (hloss:loss start≤0)
   (H:∀ x,(Real.exp (-(C*(K^2*Real.log K)*(freq x).card*
         (1+Real.log (freq x).card+L)+2*K*(freq x).card*loss x))≤count x) ∨
     ∃ y,count y≤count x∧(1+(C*K^5)⁻¹)*density x≤density y ∧
       loss y≤loss x+C*(K*(1+Real.log (freq x).card+L)+K^6*L^2) ∧
       ∃ D:Finset F,(D.card:ℝ)≤C*K^46*L^11 ∧
         ∀ f∈freq y,f∈D ∨ ∃ z∈freq x,∃ j:ℤ,-1≤j∧j≤1∧f = shift j z) :
   Real.exp (-(3000*(2*C)^8*K^68*L^16))≤count start:=by
 classical
 let good (x:S):=Real.exp (-(C*(K^2*Real.log K)*(freq x).card*
     (1+Real.log (freq x).card+L)+2*K*(freq x).card*loss x))≤count x
 let seeds (x y:S) (D:Finset F):=(D.card:ℝ)≤C*K^46*L^11 ∧
     ∀ f∈freq y,f∈D ∨ ∃ z∈freq x,∃ j:ℤ,-1≤j∧j≤1∧f = shift j z
 let step (x y:S):=count y≤count x ∧
     loss y≤loss x+C*(K*(1+Real.log (freq x).card+L)+K^6*L^2) ∧ ∃ D,seeds x y D
 have hcK:1≤C*K^5:=one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK)
 have hcK':0<C*K^5:=zero_lt_one.trans_le hcK
 obtain ⟨t,path,h0,hgood,hsteps,ht⟩:=density_increment_path density step good
   (inv_pos.mpr hcK') (inv_le_one_of_one_le₀ hcK) hcap (fun x h => by
     obtain ⟨y,hy,hg,hw,hD⟩:=(H x).resolve_left h
     exact ⟨y,⟨hy,hw,hD⟩,hg⟩) start hstart
 have hs (s:ℕ) (hs:s<t):=(hsteps s hs).1
 let Δ:ℕ→Finset F
   | 0 => freq start
   | n+1 => if h:n<t then ((hs n h).2.2).choose else ∅
 have hΔ (n:ℕ) (hn:n<t):seeds (path n) (path (n+1)) (Δ (n+1)):=by
   simpa only [Δ,dif_pos hn] using ((hs n hn).2.2).choose_spec
 have hnum:1≤C*K^46*L^11:=one_le_mul_of_one_le_of_one_le
   (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK)) (one_le_pow₀ hL)
 let M:=⌊C*K^46*L^11⌋₊
 have hM:(M:ℝ)≤C*K^46*L^11:=Nat.floor_le (zero_le_one.trans hnum)
 have hcard (s:ℕ) (hs':s≤t):(Δ s).card≤M:=by
   apply Nat.le_floor
   cases s with
   | zero => simpa only [Δ,hseed,Nat.cast_one] using hnum
   | succ n => exact (hΔ n (by omega)).1
 let Γ (n:ℕ):=freq (path (min n t))
 have hΓ (n:ℕ) (hn:n≤t):Γ n=freq (path n):=by simp [Γ,hn]
 have hbound (s:ℕ) (hst:s≤t) :
     ((freq (path s)).card:ℝ)≤(2*s+1:ℝ)*(s+1)*((2*C)*K^46*L^11):=by
   have hh:=frequency_rank_bound shift hz hadd Γ Δ (by simp [Γ,h0,Δ]) (fun n f hf => by
     by_cases hn:n<t
     · rw [hΓ _ (by omega)] at hf
       rw [hΓ _ hn.le]
       exact (hΔ n hn).2 f hf
     · have heq:Γ (n+1)=Γ n:=by simp [Γ,min_eq_right (by omega:t≤n+1),min_eq_right (by omega:t≤n)]
       exact Or.inr ⟨f,heq ▸ hf,0,by decide,by decide,(hz f).symm⟩)
     s M (fun j hj => hcard j (hj.trans hst))
   rw [hΓ s hst] at hh
   have hh':((freq (path s)).card:ℝ)≤(2*s+1:ℝ)*(s+1)*M:=by exact_mod_cast hh
   apply hh'.trans
   gcongr
   exact hM.trans (by gcongr; linarith)
 have hc (s:ℕ) (hst:s≤t):count (path s)≤count start:=by
   induction s with
   | zero => rw [h0]
   | succ n ih => exact (hs n hst).1.trans (ih (by omega))
 have h2C:1≤2*C:=by linarith
 have htime:(t:ℝ)≤(2*C)*K^5*L:=by
   rw [← div_eq_mul_inv] at ht
   have h:=(div_le_iff₀ hcK').mp ht
   nlinarith [mul_le_mul_of_nonneg_right hL₀ hcK'.le]
 have hbudget:=density_increment_budget hK hL h2C t htime
   (fun n => ((freq (path n)).card:ℝ)) (fun n => loss (path n))
   (fun n _ => by exact_mod_cast (hfreq (path n)).card_pos) hbound
   (by simpa only [h0] using hloss) (fun n hn => by
     apply (hs n hn).2.1.trans
     have hlog:=Real.log_nonneg (by exact_mod_cast (hfreq (path n)).card_pos :
       1≤((freq (path n)).card:ℝ))
     gcongr; first | positivity | linarith)
 refine (Real.exp_le_exp.mpr (neg_le_neg (le_trans ?_ hbudget))).trans (hgood.trans (hc t le_rfl))
 have hlog:=Real.log_nonneg (by exact_mod_cast (hfreq (path t)).card_pos :
   1≤((freq (path t)).card:ℝ))
 have hklog:=Real.log_nonneg hK
 gcongr; first | positivity | linarith [Real.log_nonneg hK]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G]
theorem configurationTuples_translate_le (k:ℕ) {S T:Finset G} (a:G)
   (ha:∀ x∈S,x+a∈T):(configurationTuples k S).card≤(configurationTuples k T).card:=by
 classical
 apply card_le_card_of_injOn (fun x:Fin k→G => fun i => x i+a)
 · intro x hx
   change (fun i => x i+a)∈(configurationTuples k T)
   unfold configurationTuples at hx ⊢
   obtain ⟨hmem,hpair⟩:=(mem_filter.mp hx).2
   refine mem_filter.mpr ⟨mem_univ _,fun i => ha _ (hmem i),?_⟩
   intro i j hij
   obtain ⟨z,hz,heq⟩:=hpair i j hij
   exact ⟨z+a,ha _ hz,by dsimp; rw [add_add_add_comm (x i),heq]; abel⟩
 · intro x hx y hy h
   exact funext fun i => add_right_cancel (congrFun h i)
structure LocalConfigurationSet (G:Type*) [AddCommGroup G] [Fintype G] where
  ambient:BohrSet G
  radius:ℝ≥0
  radius_pos:0<radius
  radius_le_one:radius≤1
  flat:∀ γ∈ambient.frequencies,ambient.width γ=radius
  regular:ambient.Regular
  frequency_nonempty:ambient.frequencies.Nonempty
  points:Finset G
  inside:points⊆ambient.carrier
  nonempty:points.Nonempty
namespace LocalConfigurationSet
noncomputable def density (s:LocalConfigurationSet G):ℝ :=
 (s.points.card:ℝ) / s.ambient.carrier.card
theorem density_pos (s:LocalConfigurationSet G):0 < s.density :=
 div_pos (Nat.cast_pos.mpr s.nonempty.card_pos)
   (Nat.cast_pos.mpr s.ambient.carrier_nonempty.card_pos)
theorem density_le_one (s:LocalConfigurationSet G):s.density≤1:=by
 apply (div_le_one (Nat.cast_pos.mpr s.ambient.carrier_nonempty.card_pos)).mpr
 exact_mod_cast card_le_card s.inside
private noncomputable def initialBohr (G:Type*) [AddCommGroup G]:BohrSet G :=
 ⟨{0},fun _ => 1⟩
private theorem initial_full (r:ℝ≥0) :
   (((initialBohr G).dilate r).carrier)=univ:=by
 ext x
 simp [BohrSet.mem_carrier,initialBohr]
private theorem initial_carrier:(initialBohr G).carrier=univ:=by
 simpa using (initial_full (G:=G) 1)
noncomputable def initial (T:Finset G) (hT:T.Nonempty):LocalConfigurationSet G where
  ambient:=initialBohr G
  radius:=1
  radius_pos:=by norm_num
  radius_le_one:=le_rfl
  flat:=by simp [initialBohr]
  regular:=by
    intro r hr
    rw [initial_full,initial_full,initial_carrier]
    constructor <;> nlinarith only [show 0≤100*((max (initialBohr G).rank 1:ℕ):ℝ) *
      (r:ℝ)*((univ:Finset G).card:ℝ) by positivity]
  frequency_nonempty:=singleton_nonempty _
  points:=T
  inside:=by rw [initial_carrier]; exact subset_univ _
  nonempty:=hT
end LocalConfigurationSet
def LocalIncrementEstimate:Prop :=
 ∃ C:ℝ,1≤C ∧ ∀ k:ℕ,2≤k → ∀ (P:ℕ) [NeZero P],P.Prime→2<P →
   ∃ perm:Equiv.Perm (AddCharacter (ZMod P)),∀ s:LocalConfigurationSet (ZMod P),
     ∀ L:ℝ,1≤L→Real.log s.density⁻¹≤L →
     Real.exp (-(C*((k:ℝ)^2*Real.log k)*s.ambient.rank*(1+Real.log s.ambient.rank+L) +
       2*k*s.ambient.rank*(-Real.log s.radius))) ≤
         (configurationTuples k s.points).card/(P:ℝ)^k ∨
     ∃ y:LocalConfigurationSet (ZMod P),(∃ a,∀ z∈y.points,z+a ∈ s.points) ∧
       (1+(C*(k:ℝ)^5)⁻¹)*s.density≤y.density ∧
       -Real.log y.radius ≤ -Real.log s.radius +
         C*(k*(1+Real.log s.ambient.rank+L)+(k:ℝ)^6*L^2) ∧
       ∃ D:Finset (AddCharacter (ZMod P)),(D.card:ℝ)≤C*(k:ℝ)^46*L^11 ∧
         ∀ f∈y.ambient.frequencies,f∈D ∨
           ∃ z ∈ s.ambient.frequencies,∃ j:ℤ,-1≤j∧j≤1∧f=(perm^j) z
theorem cyclicDensity_of_local_increment (H:LocalIncrementEstimate):CyclicDensityEstimate:=by
 classical
 obtain ⟨C,hC,H⟩:=H
 have hCp:0<C:=by linarith
 apply cyclicDensity_of_configuration_count
 refine ⟨3000*(2*C)^8*2^16,by positivity,?_⟩
 intro k hk P _ hp hp₂ T hT
 obtain ⟨perm,H⟩:=H k hk P hp hp₂
 let s₀:=LocalConfigurationSet.initial T hT
 let L:=2*Real.log (2*P/(T.card:ℝ))
 have hP:0<(P:ℝ):=Nat.cast_pos.mpr hp.pos
 have hpos:0<(T.card:ℝ):=Nat.cast_pos.mpr hT.card_pos
 have hcard:(T.card:ℝ)≤P:=by
   exact_mod_cast (show T.card≤P by simpa only [ZMod.card] using T.card_le_univ)
 have hratio:2≤2*P/(T.card:ℝ):=(le_div_iff₀ hpos).mpr (by linarith)
 have hL:1≤L:=by
   dsimp [L]
   linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num) hratio]
 have hden:s₀.density=(T.card:ℝ)/P:=by
   simp [s₀,LocalConfigurationSet.density,LocalConfigurationSet.initial,
     LocalConfigurationSet.initial_carrier,ZMod.card]
 have hlog:Real.log s₀.density⁻¹≤L:=by
   rw [hden,inv_div]
   dsimp [L]
   have hratio₁:(P:ℝ)/T.card≤2*P/(T.card:ℝ):=by gcongr; linarith
   linarith [Real.log_le_log (div_pos hP hpos) hratio₁,
     Real.log_nonneg (by linarith:1≤2*P/(T.card:ℝ))]
 let State:={s:LocalConfigurationSet (ZMod P) // s₀.density ≤ s.density}
 let start:State:=⟨s₀,le_rfl⟩
 let cnt (s:State):=((configurationTuples k s.1.points).card:ℝ)/(P:ℝ)^k
 have h:=count_of_density_increment (fun s:State => s.1.ambient.frequencies)
   (fun s => s.1.density) (fun s => -Real.log s.1.radius) cnt
   (fun j f => (perm ^ j) f) (by simp) (by intro a b z; simp [zpow_add])
   start (K:=k) (L:=L) (C:=C) (by exact_mod_cast (show 1≤k by omega)) hL hC
   s₀.density_pos hlog (fun s => s.1.density_le_one) (fun s => s.1.frequency_nonempty)
   (by exact card_singleton _) (by simp [start,s₀,LocalConfigurationSet.initial]) (fun s => by
     have hlog':Real.log s.1.density⁻¹≤L:=(Real.log_le_log (inv_pos.mpr s.1.density_pos)
       (inv_anti₀ s₀.density_pos s.2)).trans hlog
     rcases H s.1 L hL hlog' with hwin | ⟨y,⟨a,ha⟩,hinc,hw,D,hD,hshift⟩
     · exact Or.inl hwin
     · have hge:s.1.density≤y.density:=le_trans (by
         nlinarith [mul_nonneg (show 0≤(C*(k:ℝ)^5)⁻¹ by positivity) s.1.density_pos.le]) hinc
       refine Or.inr ⟨⟨y,s.2.trans hge⟩,?_,hinc,hw,D,hD,hshift⟩
       apply div_le_div_of_nonneg_right _ (by positivity)
       exact_mod_cast configurationTuples_translate_le k a ha)
 have hcount:=(le_div_iff₀ (pow_pos hP k)).mp h
 dsimp only [L] at hcount
 change Real.exp (-(3000*(2*C)^8*(k:ℝ)^68*(2*Real.log (2*P/(T.card:ℝ)))^16))*(P:ℝ)^k≤_ at hcount
 rw [show 3000*(2*C)^8*2^16*(k:ℝ)^68*Real.log (2*P/(T.card:ℝ))^16 =
   3000*(2*C)^8*(k:ℝ)^68*(2*Real.log (2*P/(T.card:ℝ)))^16 by ring]
 exact hcount
end Erdos787Beker
namespace Erdos787Beker
open Finset
variable {G:Type*} [AddCommGroup G] [Fintype G]
noncomputable def smoothedPairing (w g f:G→ℝ) (b:G):ℝ :=
 ∑ z,w z*(∑ y,g y*f (y+z-b))
theorem density_gain_of_smoothed_pairing [DecidableEq G] (w g f:G→ℝ) (B S:Finset G)
   (hB:B.Nonempty) (hw:∀ z,0≤w z) (hg:∀ y,0≤g y) (hf:∀ x,0≤f x)
   (hwm:∑ z,w z=1) (hgm:∑ y,g y=1) {ε m:ℝ}
   (hε:0<ε) (hε₁:ε≤1) (hm:0 ≤ m)
   (hS:1-ε/8 ≤ ∑ z∈S,w z)
   (hspike:∀ z∈S,(1+3*ε/4)*m ≤ ∑ y,g y*f (y+z))
   (htrans:∀ b∈B,|smoothedPairing w g f b - smoothedPairing w g f 0| ≤ ε*m/32) :
   ∃ x,(1+ε/2)*m ≤ massConv f (uniformMass B) x:=by
 classical
 have hinit:(1+17*ε/32)*m ≤ smoothedPairing w g f 0:=by
   calc
     _≤(1-ε/8)*((1+3*ε/4)*m):=by
       rw [← mul_assoc]
       apply mul_le_mul_of_nonneg_right _ hm
       nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
     _≤(∑ z∈S,w z)*((1+3*ε/4)*m):=by gcongr
     _ ≤ ∑ z∈S,w z*(∑ y,g y*f (y+z)):=by
       rw [sum_mul]
       exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hspike z hz) (hw z)
     _ ≤ smoothedPairing w g f 0:=by
       simp only [smoothedPairing,sub_zero]
       apply sum_le_univ_sum_of_nonneg
       intro z
       exact mul_nonneg (hw z) (sum_nonneg fun y _ => mul_nonneg (hg y) (hf _))
 have hpt (b:G) (hb:b∈B):(1+ε/2)*m ≤ smoothedPairing w g f b:=by
   linarith [(abs_le.mp (htrans b hb)).1]
 have hmean:(1+ε/2)*m ≤ ∑ b,uniformMass B b * smoothedPairing w g f b:=by
   have hs:∑ b,uniformMass B b=1:=by simp [uniformMass,hB.card_ne_zero]
   calc
     _=(∑ b,uniformMass B b)*((1+ε/2)*m):=by rw [hs,one_mul]
     _≤_:=by
       rw [sum_mul]
       apply sum_le_sum
       intro b _
       by_cases hb:b∈B
       · apply mul_le_mul_of_nonneg_left (hpt b hb)
         simp [uniformMass,hb]
       · simp [uniformMass,hb]
 obtain ⟨x,_,hx⟩:=exists_max_image univ (massConv f (uniformMass B)) univ_nonempty
 refine ⟨x,hmean.trans ?_⟩
 calc
   _ = ∑ z,w z * ∑ y,g y * massConv f (uniformMass B) (y+z):=by
     simp only [smoothedPairing,massConv,mul_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro z _
     rw [sum_comm]
     apply sum_congr rfl
     intro y _
     apply sum_congr rfl
     intro b _
     ring
   _ ≤ ∑ z,w z * ∑ y,g y * massConv f (uniformMass B) x:=by
     apply sum_le_sum
     intro z _
     apply mul_le_mul_of_nonneg_left _ (hw z)
     apply sum_le_sum
     intro y _
     exact mul_le_mul_of_nonneg_left (hx _ (mem_univ _)) (hg y)
   _=_:=by simp only [← sum_mul,hgm,hwm,one_mul]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped BigOperators
private theorem exp_cost_le_power {a M:ℝ} (ha:0<a) (ha₁:a≤1) {p:ℕ}
   (hp:(p:ℝ)≤M):Real.exp (-M*Real.log a⁻¹)≤a^p:=by
 rw [Real.log_inv,neg_mul_neg,← Real.exp_log (pow_pos ha p),Real.log_pow]
 apply Real.exp_le_exp.mpr
 exact mul_le_mul_of_nonpos_right hp (Real.log_nonpos ha.le ha₁)
private theorem exp_rectangle_cost {a δ M:ℝ} (ha:0<a) (ha₁:a≤1) (hδ:0<δ)
   {p:ℕ} (hp:(p:ℝ)≤M) :
   Real.exp (-(4/δ+M*Real.log a⁻¹))≤δ/4*a^p:=by
 rw [neg_add,←neg_mul,Real.exp_add]
 apply mul_le_mul _ (exp_cost_le_power ha ha₁ hp) (Real.exp_pos _).le (by positivity)
 rw [← Real.exp_log (by positivity:0<δ/4)]
 apply Real.exp_le_exp.mpr
 have H:=Real.log_le_sub_one_of_pos (by positivity:0<4/δ)
 rw [show δ/4=(4/δ)⁻¹ by field_simp,Real.log_inv]
 linarith
private theorem exp_tail_cost {a M:ℝ} (ha:0<a) (ha₁:a≤1) {p:ℕ}
   (hp:(p:ℝ)≤M):Real.exp (-(Real.log 4+M*Real.log a⁻¹))≤a^p/4:=by
 rw [neg_add,←neg_mul,Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num:0<(4:ℝ)),
   div_eq_inv_mul]
 exact mul_le_mul_of_nonneg_left (exp_cost_le_power ha ha₁ hp) (by norm_num)
theorem graph_alternatives_of_edge_moments {X Y:Type*} [Fintype X] [Fintype Y]
   [Nonempty X] [Nonempty Y] (A:X→Y→Prop) [∀ x y,Decidable (A x y)]
   {a δ M:ℝ} (ha:0<a) (ha₁:a≤1) (hδ:0<δ) (hδ₁:δ≤1)
   (row:X→ℝ) (hrow:∀ x,row x=𝔼 y,if A x y then 1 else 0)
   (hm:(∃ r p:ℕ,0<r∧0<p∧((r*p:ℕ):ℝ)≤M ∧
     ((1+δ)*a)^(r*p)≤gridCount A (univ:Finset (Fin r × Fin p))) ∨
     (∃ p:ℕ,0<p∧(p:ℝ)≤M∧(δ*a)^p*Fintype.card X ≤ ∑ x,|row x-a|^p)) :
   (∃ (S:Finset X) (T:Finset Y),
     Real.exp (-(4/δ+M*Real.log a⁻¹))≤(S.dens:ℝ) ∧
     Real.exp (-(4/δ+M*Real.log a⁻¹))≤(T.dens:ℝ)∧(1+δ/4)*a≤rectAverage A S T) ∨
   (∃ S:Finset X,Real.exp (-(Real.log 4+M*Real.log δ⁻¹))*Fintype.card X≤S.card ∧
     ∀ x∈S,row x≤(1-δ/4)*a) ∨
   (∃ S:Finset X,Real.exp (-(Real.log 4+M*Real.log (δ*a)⁻¹))*Fintype.card X≤S.card ∧
     ∀ x∈S,(1+δ/4)*a≤row x):=by
 classical
 rcases hm with ⟨r,p,hr,hp,hM,hgrid⟩ | ⟨p,hp,hM,hdeg⟩
 · let E:=(univ:Finset (Fin r × Fin p))
   have hcard:E.card=r*p:=by simp [E]
   have he:E.Nonempty:=card_pos.mp (hcard ▸ Nat.mul_pos hr hp)
   obtain ⟨S,T,hS,hT,hgain⟩:=dense_rectangle_of_grid_gain A E he ha hδ (by simpa [hcard] using hgrid)
   rw [hcard] at hS hT
   have hc:=exp_rectangle_cost ha ha₁ hδ hM
   exact Or.inl ⟨S,T,hc.trans hS.le,hc.trans hT.le,by nlinarith [mul_pos hδ ha]⟩
 · have hbounds (x:X):0≤row x∧row x≤1:=by
     rw [hrow]
     exact ⟨expect_nonneg fun y _ => by split_ifs <;> norm_num,
       expect_le univ_nonempty fun y _ => by split_ifs <;> norm_num⟩
   obtain ⟨S,hS | hS⟩:=degree_tail_of_moment row hp ha ha₁ hδ hbounds hdeg
   · right; right
     have h:=exp_tail_cost (mul_pos hδ ha) (mul_le_one₀ hδ₁ ha.le ha₁) hM
     refine ⟨S,le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) ?_,hS.2⟩
     linarith [hS.1]
   · right; left
     have h:=exp_tail_cost hδ hδ₁ hM
     refine ⟨S,le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) ?_,hS.2⟩
     linarith [hS.1]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped BigOperators
private theorem grid_expect_sum {V:Type*} [Fintype V] (f:V→ℝ) :
   (𝔼 x,f x)=(∑ x,f x)/Fintype.card V:=by
 simp [expect,Algebra.smul_def,div_eq_mul_inv,mul_comm]
private theorem independent_row_product {I:Type*} [Fintype I] [DecidableEq I]
   {X:I→Type*} [∀ i,Fintype (X i)] (f:∀ i,X i→ℝ) :
   (𝔼 x:(∀ i,X i),∏ i,f i (x i)) = ∏ i,𝔼 a,f i a:=by
 simp_rw [grid_expect_sum]
 rw [prod_div_distrib,Fintype.card_pi,Nat.cast_prod,Fintype.prod_sum]
private theorem grid_expect_pow {Y:Type*} [Fintype Y] (p:ℕ) (f:Y→ℝ) :
   (𝔼 y,f y)^p=𝔼 t:Fin p→Y,∏ j,f (t j):=by
 simpa using (independent_row_product (I:=Fin p) (fun _ => f)).symm
theorem star_moment_identity {I Y:Type*} [Fintype I] [DecidableEq I] [Fintype Y]
   {X:I→Type*} [∀ i,Fintype (X i)] (J:∀ i,X i→Y→ℝ) (p:ℕ) :
   (𝔼 x:(∀ i,X i),(𝔼 y,∏ i,J i (x i) y)^p) =
     𝔼 t:Fin p→Y,∏ i,𝔼 a,∏ j,J i a (t j):=by
 simp_rw [grid_expect_pow]
 rw [expect_comm]
 apply expect_congr rfl
 intro t _
 simp_rw [Finset.prod_comm (s:=(univ:Finset (Fin p))) (t:=(univ:Finset I))]
 exact independent_row_product (I:=I) (X:=X) (fun i a => ∏ j,J i a (t j))
private theorem grid_holder {I V:Type*} [Fintype I] [Fintype V] (q:I→ℕ)
   (hq:∀ i,0<q i) (hsum:∑ i,((q i:ℝ))⁻¹=1)
   (f:I→V→ℝ) (hf:∀ i,(𝔼 t,|f i t|^(q i))≤1) :
   (𝔼 t,∏ i,f i t)≤1:=by
 classical
 have point (t:V):∏ i,f i t ≤ ∑ i,((q i:ℝ))⁻¹ * |f i t|^q i:=by
   have h:=Real.geom_mean_le_arith_mean_weighted univ (fun i => ((q i:ℝ))⁻¹)
     (fun i => |f i t|^q i) (fun i _ => by positivity) hsum (fun i _ => by positivity)
   have eq (i:I):(|f i t|^q i)^((q i:ℝ)⁻¹) = |f i t|:=by
     rw [← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _),mul_inv_cancel₀
       (Nat.cast_ne_zero.mpr (hq i).ne'),Real.rpow_one]
   simp_rw [eq] at h
   exact ((le_abs_self _).trans_eq (Finset.abs_prod ..)).trans h
 calc
   _≤𝔼 t,∑ i,((q i:ℝ))⁻¹ * |f i t|^q i:=expect_le_expect fun t _ => point t
   _ = ∑ i,((q i:ℝ))⁻¹*(𝔼 t,|f i t|^q i):=by
     rw [expect_sum_comm]
     simp_rw [← mul_expect]
   _ ≤ ∑ i,((q i:ℝ))⁻¹*1:=by gcongr with i; exact hf i
   _=1:=by simpa using hsum
theorem star_moment_le_of_grid_bounds {I Y:Type*} [Fintype I] [DecidableEq I] [Fintype Y]
   {X:I→Type*} [∀ i,Fintype (X i)] (J:∀ i,X i→Y→ℝ) (p:ℕ)
   (q:I→ℕ) (hq:∀ i,0<q i) (he:∀ i,Even (q i))
   (hsum:∑ i,((q i:ℝ))⁻¹=1)
   (hgrid:∀ i,(𝔼 t:Fin p→Y,(𝔼 a,∏ j,J i a (t j))^(q i))≤1) :
   (𝔼 x:(∀ i,X i),(𝔼 y,∏ i,J i (x i) y)^p)≤1:=by
 rw [star_moment_identity]
 apply grid_holder q hq hsum
 intro i
 simpa only [(he i).pow_abs] using hgrid i
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped BigOperators
theorem grid_moment_swap {X Y:Type*} [Fintype X] [Fintype Y]
   (J:X→Y→ℝ) (r p:ℕ) :
   (𝔼 x:Fin r→X,(𝔼 y,∏ i,J (x i) y)^p) =
     𝔼 y:Fin p→Y,(𝔼 x,∏ j,J x (y j))^r:=by
 simpa using star_moment_identity (I:=Fin r) (fun _:Fin r => J) p
theorem twoRowGridMoment_eq {X Y:Type*} [Fintype X] [Fintype Y]
   (J:X→Y→ℝ) (p:ℕ) :
   twoRowGridMoment J p=𝔼 y:Fin p→Y,(𝔼 x,∏ j,J x (y j))^2:=by
 rw [← grid_moment_swap]
 have eq:=Fintype.expect_equiv (finTwoArrowEquiv X)
   (fun u:Fin 2→X => (𝔼 y,∏ i,J (u i) y)^p)
   (fun z:X × X => rowGram J z.1 z.2 ^ p) (fun u => by
     simp [Fin.prod_univ_two,grid_expect_sum,rowGram,finTwoArrowEquiv])
 rw [eq,grid_expect_sum,Fintype.card_prod,Nat.cast_mul]
 rw [twoRowGridMoment,← mul_sum,sq,div_eq_mul_inv,mul_comm]
theorem complete_grid_count_eq {X Y:Type*} [Fintype X] [Fintype Y]
   (A:X→Y→Prop) [∀ x y,Decidable (A x y)] (r p:ℕ) :
   gridCount A (univ:Finset (Fin r × Fin p)) =
     𝔼 y:Fin p→Y,(𝔼 x,∏ j,if A x (y j) then (1:ℝ) else 0)^r:=by
 rw [← grid_moment_swap (fun x y => if A x y then (1:ℝ) else 0) r p]
 unfold gridCount
 apply expect_congr rfl
 intro x _
 rw [grid_expect_pow]
 apply expect_congr rfl
 intro y _
 classical
 unfold gridEvent
 simp only [Fintype.prod_boole,mem_univ,true_implies,Prod.forall]
 by_cases h:∀ i j,A (x i) (y j)
 · simp [h]
 · rw [if_neg h]
   push Not at h
   obtain ⟨i,j,hij⟩:=h
   apply Eq.symm
   exact prod_eq_zero (mem_univ j) (if_neg (fun H => hij (H i)))
end Erdos787Beker
/-
The Croot–Sisask sampling argument and the local Chang–Sanders spectrum
argument below are adapted from the Apache-2.0 Open Math Agents proof
Erdos3.erdos_3.variants.kelley_meka.lean. That proof ports plby/lean-proofs
(src/latest/ErdosProblems/Erdos140,commit 8822f7dd),incorporating
YaelDillies/LeanAPAP and AddCombi. The regular-dilate step reuses
BohrSet.exists_regular_dilate above.
-/
open MeasureTheory
section
open scoped Pointwise
section
variable {G ip:Type*}
section yF
variable [One ip] [Zero ip] [AddGroup G]
@[simp] lemma FF (s:Set G) (a:G):(Set.indicator (-s) fun _↦(1:ip)) a=(Set.indicator s fun _↦(1:_)) (-a):=by
 classical simp[Set.indicator_apply]
end yF
end
end
section
section
open ENNReal
namespace MeasureTheory
variable {𝕜 α:Type*} {m:MeasurableSpace α} {μ:Measure α} [NormedRing 𝕜]
lemma qS {p q r:ℝ≥0∞} {f g:α→𝕜} (hf:AEStronglyMeasurable f μ)
  (hg:AEStronglyMeasurable g μ) [HolderTriple p q r] :
  eLpNorm (f*g) r μ≤eLpNorm f p μ*eLpNorm g q μ:=by
 simpa using eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r) hf hg
end MeasureTheory
end
end
section
section
open Finset Fintype Function
open scoped ComplexConjugate NNReal Pointwise translate
variable {G H R S:Type*} [DecidableEq G] [AddCommGroup G]
section CommSemiring
variable [CommSemiring R]
def uK:G→R:=fun a↦if a=0 then 1 else 0
variable [StarRing R]
end CommSemiring
variable [Fintype G]
section CommSemiring
variable [CommSemiring R] {f g:G→R}
def countConv (f g:G→R):G→R:=fun a↦ ∑ x:G × G with x.1+x.2=a ,f x.1*g x.2
lemma f7 (f g:G→R) (a:G) :
 ((countConv f g)) a= ∑ x:G × G with x.1+x.2=a,f x.1*g x.2:=rfl
lemma CF (f g h:G→R):(countConv ((f+g)) h)=(countConv f h)+(countConv g h):=by
 ext; simp[f7,add_mul,sum_add_distrib]
lemma tj [DistribSMul H R] [IsScalarTower H R R] (c:H) (f g:G→R) :
 (countConv (c•f) g)=c•((countConv f g)):=by ext a; simp[f7,smul_sum,smul_mul_assoc]
lemma Bw [DistribSMul H R] [SMulCommClass H R R] (c:H) (f g:G→R) :
 (countConv f (c•g))=c•((countConv f g)):=by ext a; simp[f7,smul_sum,mul_smul_comm]
@[simp] lemma FN (a:G) (f g:G→R):(countConv (τ a f) g)=τ a ((countConv f g)) :=
 funext fun b↦sum_equiv ((Equiv.subRight a).prodCongr<| Equiv.refl _)
  (by simp[sub_add_eq_add_sub]) (by simp)
lemma fA (f g:G→R):(countConv f g)=(countConv g f) :=
 funext fun a↦sum_equiv (Equiv.prodComm _ _) (by simp[add_comm])<| by simp[mul_comm]
lemma uL [Monoid H] [DistribMulAction H R] [IsScalarTower H R R]
  [SMulCommClass H R R] (c d:H) (f g:G→R):(c*d)•((countConv f g))=(countConv (c•f) (d•g)):=by
 rw[tj,Bw,mul_smul]
lemma rg (f g:G→R) (a:G):((countConv f g)) a= ∑ t,f (a-t)*g t:=by
 rw[f7]; apply sum_nbij' Prod.snd (fun b↦(a-b,b))<;>aesop
lemma cR (f g:G→R) (a:G):((countConv f g)) a= ∑ t,f t*g (a-t):=by
 rw[fA,rg]; simp_rw[mul_comm]
variable [StarRing R]
def al (f g:G→R):G→R:=fun a↦ ∑ x:G × G with x.1-x.2=a,f x.1*conj g x.2
end CommSemiring
section CommRing
variable [CommRing R]
@[simp] lemma CI (f g:G→R):(countConv (-f) g)= -((countConv f g)):=by ext; simp[f7]
lemma CJ (f g h:G→R):(countConv ((f-g)) h)=(countConv f h)-(countConv g h):=by
 simp only[sub_eq_add_neg,CF,CI]
variable [StarRing R]
end CommRing
section CommSemiring
variable [CommSemiring R] {f g:G→R} {n:ℕ}
def convPow (f:G→R):ℕ→G→R
 | 0=>uK
 | n+1=>(countConv (convPow f n) f)
@[simp] lemma IV (f:G→R):(convPow f 0)=uK:=rfl
lemma vi (f:G→R) (n:ℕ):(convPow f ((n+1)))=(countConv ((convPow f n)) f):=rfl
lemma yI (f:G→R) (n:ℕ):(convPow f ((n+1)))=(countConv f ((convPow f n))):=fA _ _
@[simp] lemma vj [Monoid H] [DistribMulAction H R] [IsScalarTower H R R]
  [SMulCommClass H R R] (c:H) (f:G→R): ∀ n,(convPow ((c•f)) n)=c^n•(convPow f n)
 | 0=>by simp
 | n+1=>by simp_rw[vi,vj _ _ n,pow_succ,uL]
variable [StarRing R]
end CommSemiring
end
end
section
open Finset Function
open Fintype (card)
open scoped BigOperators ComplexConjugate Pointwise translate
section
variable {K L α G:Type*}
section DivisionSemiring
variable [DivisionSemiring K] [DivisionSemiring L] {s:Finset α}
noncomputable def setMass (s:Finset α):α→K:=(#s:K)⁻¹ •(Set.indicator s fun _↦(1:_))
lemma mu_apply [DecidableEq α] (x:α):setMass s x=(#s:K)⁻¹ *ite (x∈s) 1 0:=by
 simp[setMass,Set.indicator_apply]
variable (K)
lemma l1 [CharZero K] (s:Finset α): #s•(@setMass K _ _) s=(Set.indicator s fun _↦(1:_)):=by
 classical
 ext x:1
 simp only[Pi.smul_apply,mu_apply,mul_ite,mul_one,mul_zero,smul_ite,nsmul_eq_mul,
  Set.indicator_apply,SetLike.mem_coe]
 split_ifs with h
 ·have:s.Nonempty:=⟨_,h⟩
  simp[this.ne_empty]
 ·simp
section Group
variable [AddGroup G] [AddAction G α] [DecidableEq α]
@[simp] lemma ND (g:G) (s:Finset α) (a:α):(@setMass K _ _) (g+ᵥ s) a=setMass s (-g+ᵥ a):=by
 simp[mu_apply,neg_vadd_mem_iff]
end Group
section Group
variable [AddGroup α] [DecidableEq α]
@[simp] lemma N7 (s:Finset α) (a:α):(@setMass K _ _) (-s) a=setMass s (-a):=by simp[setMass]
end Group
end DivisionSemiring
end
end
section
section
open Finset Fintype Function
open scoped BigOperators ComplexConjugate NNReal Pointwise translate
variable {G R γ:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
section CommSemiring
variable [CommSemiring R] {f g:G→R} {n:ℕ}
lemma jZ (s:Finset G) :
  ∀ (n:ℕ) (a:G),((convPow ((Set.indicator s fun _↦(1:R))) n)) a= #{x∈(Fintype.piFinset fun _:Fin n↦s) | ∑ i,x i=a}
 | 0,a=>by simp[apply_ite card,eq_comm,uK]
 | n+1,a=>by
  simp_rw[yI,cR,jZ,Set.indicator_apply,
   boole_mul,sum_ite,mem_coe,filter_univ_mem,sum_const_zero,add_zero,←Nat.cast_sum,
   ←Finset.card_sigma]
  congr 1
  refine card_equiv ((Equiv.sigmaEquivProd ..).trans<| Fin.consEquiv fun _↦G) ?_
  aesop (add simp[Fin.sum_cons,Fin.forall_fin_succ])
lemma ph (s:Finset G) (n:ℕ) (f:G→R) :
  (countConv ((convPow ((Set.indicator s fun _↦(1:_))) n)) f)= ∑ a∈(Fintype.piFinset fun _:Fin n↦s),τ (∑ i,a i) f:=by
 ext b
 simp only[cR,jZ,Finset.sum_apply,translate_apply,
  ←nsmul_eq_mul,←sum_const,Finset.sum_fiberwise']
variable [StarRing R]
end CommSemiring
section Semifield
variable [Semifield R] [CharZero R]
lemma vI (s:Finset G) (n:ℕ) (f:G→R) :
  (countConv ((convPow (setMass s) n)) f)=𝔼 a∈piFinset (fun _:Fin n↦s),τ (∑ i,a i) f:=by
 simp only[setMass,vj,inv_pow,tj,ph,expect,
  card_piFinset_const,Nat.cast_pow]
 rw[←NNRat.cast_smul_eq_nnqsmul R]
 push_cast
 rfl
variable [StarRing R]
end Semifield
end
end
section
section
open Finset hiding card
open Function ProbabilityTheory Real
open Fintype (card)
open scoped BigOperators ComplexConjugate ENNReal NNReal translate
variable {α 𝕜 R E:Type*} [MeasurableSpace α]
namespace MeasureTheory
section NormedAddCommGroup
variable [NormedAddCommGroup E] {p q:ℝ≥0∞} {f g h:α→E}
noncomputable def c2 (p:ℝ≥0∞) (f:α→E):ℝ:=lpNorm f p (uniformOn .univ)
variable [Finite α]
omit [Finite α]
variable [DiscreteMeasurableSpace α] [Fintype α]
omit [Fintype α]
variable [Finite α]
omit [Finite α]
end NormedAddCommGroup
end MeasureTheory
end
end
section
section
open Finset Function Real
open scoped BigOperators ComplexConjugate ENNReal NNReal NNRat
variable {α 𝕜 R E:Type*} [MeasurableSpace α]
namespace MeasureTheory
variable [NormedAddCommGroup E] {p q:ℝ≥0∞} {f g h:α→E}
noncomputable def countLp (p:ℝ≥0∞) (f:α→E):ℝ:=lpNorm f p .count
@[simp] lemma d8:0≤(countLp p f):=by simp[countLp]
@[simp] lemma n1 (f:α→E):(countLp 0 f)=0:=by simp[countLp]
@[simp] lemma Af (p:ℝ≥0∞):(countLp p ((0:α→E)))=0:=by simp[countLp]
lemma r5 (f g:α→E) (p:ℝ≥0∞):(countLp p (f-g))=(countLp p (g-f)):=by
 simp[countLp,lpNorm_sub_comm]
section NormedField
variable [NormedField 𝕜] {p:ℝ≥0∞} {f g:α→𝕜}
lemma vJ [Module 𝕜 E] [NormSMulClass 𝕜 E] (c:𝕜) (f:α→E) :
 (countLp p (c•f))= ‖c‖ *(countLp p f):=by simp[countLp,lpNorm_const_smul]
lemma zI [NormedSpace ℝ E] (n:ℕ) (f:α→E) (p:ℝ≥0∞) :
 (countLp p (n•f))=n•(countLp p f):=by simp[countLp,lpNorm_nsmul]
variable [NormedSpace ℝ 𝕜]
end NormedField
section DiscreteMeasurableSpace
variable [DiscreteMeasurableSpace α] [Finite α]
lemma yL (hp:1≤p):(countLp p (f+g))≤(countLp p f)+(countLp p g) :=
 lpNorm_add_le .of_discrete hp
lemma yM (hp:1≤p):(countLp p (f-g))≤(countLp p f)+(countLp p g) :=
 lpNorm_sub_le .of_discrete hp
lemma wS [Module ℚ≥0 E] [NormedSpace ℝ E] {ι:Type*} {s:Finset ι} {f:ι→α→E}
  (hp:1≤p):(countLp p (𝔼 i∈s,f i))≤𝔼 i∈s,(countLp p (f i)) :=
 lpNorm_expect_le (fun _ _↦ .of_discrete) hp
lemma ep (hp:1≤p) :
  (countLp p (f-h))≤(countLp p (f-g))+(countLp p (g-h)) :=
 lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub .of_discrete .of_discrete hp
end DiscreteMeasurableSpace
variable [Fintype α]
variable [DiscreteMeasurableSpace α]
lemma iv (iu:p≠0) (hp:p≠∞) (f:α→E) :
  (countLp p f)=(∑ i,‖f i‖ ^p.toReal)^p.toReal⁻¹ :=by
 simp[countLp,lpNorm_eq_integral_norm_rpow_toReal iu hp .of_discrete,integral_fintype]
lemma lj {p:ℝ≥0} (hp:p≠0) (f:α→E) :
  (countLp p f)=(∑ i,‖f i‖ ^(p:ℝ))^(p⁻¹ :ℝ) :=
 iv (by simpa using hp) (by simp) _
lemma iU {p:ℝ≥0} (hp:p≠0) (f:α→E) :
  (countLp p f)^(p:ℝ)= ∑ i,‖f i‖ ^(p:ℝ):=by
 rw[lj hp,Real.rpow_inv_rpow (by positivity) (mod_cast hp)]
lemma gA {p:ℕ} (hp:p≠0) (f:α→E):(countLp p f)^p= ∑ i,‖f i‖ ^p:=by
 simpa using iU (Nat.cast_ne_zero.2 hp) f
lemma ej (f:α→E):(countLp 1 f)= ∑ i,‖f i‖ :=by simp[iv]
omit [Fintype α]
variable [Finite α]
lemma dw (f:α→E):(countLp (∞) f)= ⨆ i,‖f i‖ :=by
 cases isEmpty_or_nonempty α<;>simp[countLp,lpNorm_exponent_top_eq_essSup]
lemma vu {i:α}: ‖f i‖ ≤(countLp (∞) f):=by
 rw[dw]; exact le_ciSup (f:=fun i↦ ‖f i‖) (Finite.bddAbove_range _) i
omit [Finite α]
variable [Fintype α]
end MeasureTheory
end
end
section
section
open Finset Function Real
open scoped BigOperators ComplexConjugate ENNReal NNReal translate
namespace MeasureTheory
variable {ι G 𝕜 E R:Type*} [Finite ι] {I4:MeasurableSpace ι} [DiscreteMeasurableSpace ι]
section Indicator
variable [RCLike R] {s:Finset ι} {p:ℝ≥0}
lemma kV (hp:p≠0) (s:Finset ι) :
  (countLp p ((Set.indicator ((s:Set ι)) fun _↦(1:R))))^(p:ℝ)= #s:=by
 classical
 cases nonempty_fintype ι
 have: ∀ x,(ite (x∈s) 1 0:ℝ)^(p:ℝ) =
  ite (x∈s) (1^(p:ℝ)) (0^(p:ℝ)):=fun x↦by split_ifs<;>simp
 simp[iU,hp,Set.indicator_apply,apply_ite norm,-sum_const,
  card_eq_sum_ones]
lemma n2 (hp:p≠0) (s:Finset ι) :
  (countLp p ((Set.indicator ((s:Set ι)) fun _↦(1:R))))= #s^(p⁻¹ :ℝ):=by
 refine(eq_rpow_inv ?_ ?_ ?_).2 (kV ?_ _)<;>first | positivity | exact d8
lemma rx (hp:1≤p) (hs:s.Nonempty):(countLp p ((@setMass R _ _) s))= #s^((p:ℝ)⁻¹ -1):=by
 rw[setMass,vJ ((#s)⁻¹ :R) ((Set.indicator ((s:Set ι)) fun _↦(1:R))),n2,norm_inv,
  RCLike.norm_natCast,inv_mul_eq_div,←Real.rpow_sub_one]<;>positivity
@[simp] lemma uN (hs:s.Nonempty):(countLp 1 ((@setMass R _ _) s))=1:=by
 simpa using rx le_rfl hs
end Indicator
section countLp
variable {mG:MeasurableSpace G} [DiscreteMeasurableSpace G] [AddCommGroup G] [Finite G]
 {p:ℝ≥0∞}
@[simp] lemma jX [NormedAddCommGroup E] (a:G) (f:G→E):(countLp p (τ a f))=(countLp p f):=by
 cases nonempty_fintype G
 obtain p | p:=p
 ·simp only[dw,ENNReal.none_eq_top,translate_apply]
  exact(Equiv.subRight _).iSup_congr fun _↦rfl
 obtain rfl | hp:=eq_or_ne p 0
 ·simp only[n1,ENNReal.some_eq_coe,ENNReal.coe_zero]
 ·simp only[lj hp,ENNReal.some_eq_coe,translate_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight _) _ _ fun _↦rfl
lemma pJ [NormedAddCommGroup E] (hp:1≤p) {ι:Type*} (s:Finset ι)
  (a:ι→G) (f:G→E):(countLp p (τ (∑ i∈s,a i) f-f))≤ ∑ i∈s,(countLp p (τ (a i) f-f)):=by
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons i s ih hs =>
 calc
  _=(countLp p (τ (∑ j∈s,a j) (τ (a i) f-f)+(τ (∑ j∈s,a j) f-f))):=by
   rw[sum_cons,translate_add',translate_sub_right,sub_add_sub_cancel]
  _≤(countLp p (τ (∑ j∈s,a j) (τ (a i) f-f)))+ ∑ j∈s,(countLp p ((τ (a j) f-f))):=by
   grw[yL hp,hs]
  _=_:=by rw[jX,sum_cons]
end countLp
end MeasureTheory
end
end
section
section
open Finset Function MeasureTheory RCLike Real
open scoped ComplexConjugate ENNReal NNReal Pointwise translate
variable {G 𝕜:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
section RCLike
variable [RCLike 𝕜] {p:ℝ≥0∞}
variable [MeasurableSpace G] [DiscreteMeasurableSpace G]
lemma wU {p:ℝ≥0} (hp:1≤p) (f g:G→𝕜) :
  (countLp p ((countConv f g)))≤(countLp p f)*(countLp 1 g):=by
 obtain rfl | hp:=hp.eq_or_lt
 ·simp_rw[ENNReal.coe_one,ej,sum_mul_sum,cR]
  calc
   ∑ x,‖∑ y,f y*g (x-y)‖ ≤ ∑ x,∑ y,‖f y*g (x-y)‖ :=
    sum_le_sum fun x _↦norm_sum_le _ _
   _=_:= ?_
  rw[sum_comm]
  simp_rw[norm_mul]
  exact sum_congr rfl fun x _↦Fintype.sum_equiv (Equiv.subRight x) _ _ fun _↦rfl
 have iu:=zero_lt_one.trans hp
 have h1:=d8 (p:=(p:ℝ≥0∞)) (f:=countConv f g)
 have h2:=d8 (p:=(p:ℝ≥0∞)) (f:=f)
 have h3:=d8 (p:=1) (f:=g)
 rw[←rpow_le_rpow_iff _ _ iu,mul_rpow]
 any_goals positivity
 dsimp
 simp_rw[iU iu.ne',cR]
 have I5:(p:ℝ).HolderConjugate (1-(p:ℝ)⁻¹)⁻¹ :=
  ⟨by simp,mod_cast iu,by bound⟩
 have (x:G): ‖∑ y,f y*g (x-y)‖ ^(p:ℝ) ≤
   (∑ y,‖f y‖ ^(p:ℝ)* ‖g (x-y)‖)*(∑ y,‖g (x-y)‖)^(p-1:ℝ):=by
  rw[←le_rpow_inv_iff_of_pos,mul_rpow,←rpow_mul,sub_one_mul,mul_inv_cancel₀]
  any_goals positivity
  calc
   _≤ ∑ y,‖f y*g (x-y)‖ :=norm_sum_le _ _
   _= ∑ y,‖f y‖ * ‖g (x-y)‖ ^(p:ℝ)⁻¹ * ‖g (x-y)‖ ^(1-(p:ℝ)⁻¹):= ?_
   _≤_:=inner_le_Lp_mul_Lq _ _ _ I5
   _=_:= ?_
  ·congr with t
   rw[norm_mul,mul_assoc,←rpow_add' (by positivity),add_sub_cancel,rpow_one]
   simp
  ·have:1-(p:ℝ)⁻¹ ≠0:=sub_ne_zero.2 (inv_ne_one.2<| NNReal.coe_ne_one.2 hp.ne').symm
   simp[mul_rpow,rpow_nonneg,iu.ne',this,abs_rpow_of_nonneg]
 calc
  ∑ x,‖∑ y,f y*g (x-y)‖ ^(p:ℝ) ≤
    ∑ x,(∑ y,‖f y‖ ^(p:ℝ)* ‖g (x-y)‖)*(∑ y,‖g (x-y)‖)^(p-1:ℝ) :=
   sum_le_sum fun i _↦this _
  _=_:= ?_
 have hg: ∀ x,∑ y,‖g (x-y)‖ =(countLp 1 g):=by
  simp_rw[ej]
  exact fun x↦Fintype.sum_equiv (Equiv.subLeft _) _ _ fun _↦rfl
 have hg': ∀ y,∑ x,‖g (x-y)‖ =(countLp 1 g):=by
  simp_rw[ej]
  exact fun x↦Fintype.sum_equiv (Equiv.subRight _) _ _ fun _↦rfl
 simp_rw[hg]
 rw[←sum_mul,sum_comm]
 simp_rw[←mul_sum,hg']
 rw[←sum_mul,mul_assoc,←rpow_one_add' (by positivity),add_sub_cancel]
 rw[add_sub_cancel]
 positivity
end RCLike
end
end
section
section
open Finset Function MeasureTheory RCLike Real
open scoped ComplexConjugate ENNReal NNReal NNRat
variable {ι 𝕜 S:Type*} [Fintype ι]
namespace MeasureTheory
section mn
variable {α:Type*} {w2:MeasurableSpace α} [DiscreteMeasurableSpace α] [Fintype α] [RCLike 𝕜]
 {p q r:ℝ≥0∞} {f g:α→𝕜}
omit [Fintype α]
variable [Finite α]
lemma yP (p q:ℝ≥0∞) [p.HolderTriple q r]:(countLp r (f*g))≤(countLp p f)*(countLp q g):=by
 cases nonempty_fintype α
 change lpNorm (f*g) r .count≤lpNorm f p .count*lpNorm g q .count
 have N8:AEStronglyMeasurable (f*g) .count:= .of_discrete
 grw[←toReal_eLpNorm,←toReal_eLpNorm,←toReal_eLpNorm,
  ←ENNReal.toReal_mul,←qS (r:=r) .of_discrete .of_discrete]
 exact(ENNReal.mul_lt_top (eLpNorm_lt_top_of_finite .of_discrete) (eLpNorm_lt_top_of_finite .of_discrete)).ne
end mn
end MeasureTheory
end
end
section
open Finset Fintype Nat Real
variable {ι:Type*} {A:Finset ι} {m n:ℕ}
lemma step_one (hA:A.Nonempty) (f:ι→ℝ) (a:Fin n→ι)
  (hf: ∀ i,∑ a∈(Fintype.piFinset fun _:Fin n↦A),f (a i)=0) :
  |∑ i,f (a i)| ^(m+1) ≤
   (∑ b∈(Fintype.piFinset fun _:Fin n↦A),|∑ i,(f (a i)-f (b i))| ^(m+1))/ #A^n:=by
 let B:=(Fintype.piFinset fun _:Fin n↦A)
 calc
  |∑ i,f (a i)| ^(m+1)
   = |∑ i,(f (a i)-(∑ b∈B,f (b i))/ #B)| ^(m+1):=by
   simp only[B,hf,sub_zero,zero_div]
  _= |(∑ b∈B,∑ i,(f (a i)-f (b i)))/ #B| ^(m+1):=by
   simp only[sum_sub_distrib]
   rw[sum_const,sub_div,sum_comm,sum_div,nsmul_eq_mul,card_piFinset,prod_const,
    Finset.card_univ,Fintype.card_fin,Nat.cast_pow,mul_div_cancel_left₀]
   positivity
  _= |∑ b∈B,∑ i,(f (a i)-f (b i))| ^(m+1)/ #B^(m+1):=by
   rw[abs_div,div_pow,Nat.abs_cast]
  _≤(∑ b∈B,|∑ i,(f (a i)-f (b i))|)^(m+1)/ #B^(m+1):=by
   gcongr; exact IsAbsoluteValue.abv_sum _ _ _
  _=(∑ b∈B,|∑ i,(f (a i)-f (b i))|)^(m+1)/ #B^m/ #B:=by
   rw[div_div,←pow_succ]
  _≤(∑ b∈B,|∑ i,(f (a i)-f (b i))| ^(m+1))/ #B:=by
   gcongr; exact pow_sum_div_card_le_sum_pow (fun _ _↦abs_nonneg _) _
  _=_:=by simp[B]
lemma Ec (hA:A.Nonempty) (f:ι→ℝ) (hf: ∀ i,∑ a∈(Fintype.piFinset fun _:Fin n↦A),f (a i)=0) (m:ℕ)
  (a:Fin n→ι) :
  |∑ i,f (a i)| ^m≤(∑ b∈(Fintype.piFinset fun _:Fin n↦A),|∑ i,(f (a i)-f (b i))| ^m)/ #A^n:=by
 cases m
 ·simp only[pow_zero,sum_const,prod_const,Nat.smul_one_eq_cast,Finset.card_fin,
   card_piFinset,←Nat.cast_pow]
  rw[div_self]
  rw[Nat.cast_ne_zero,←pos_iff_ne_zero]
  exact pow_pos (Finset.card_pos.2 hA) _
 exact step_one hA f a hf
lemma Aj (A:Finset ι) (f:ι→ℝ) (ε:Fin n→ℝ)
  (hε:ε∈(Fintype.piFinset fun _:Fin n↦(({-1,1}:Finset ℝ)))) (g:(Fin n→ℝ)→ℝ) :
  ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),g (ε*(f ∘ a-f ∘ b)) =
   ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),g (f ∘ a-f ∘ b):=by
 rw[←sum_product',←sum_product']
 let n3:(Fin n→ι) × (Fin n→ι)→(Fin n→ι) × (Fin n→ι):=by
  intro xy
  exact(fun i↦if ε i=1 then xy.1 i else xy.2 i,fun i↦if ε i=1 then xy.2 i else xy.1 i)
 have h₁: ∀ a∈((Fintype.piFinset fun _:Fin n↦A)) ×ˢ ((Fintype.piFinset fun _:Fin n↦A)),n3 a∈((Fintype.piFinset fun _:Fin n↦A)) ×ˢ ((Fintype.piFinset fun _:Fin n↦A)):=by
  simp only[mem_product,mem_piFinset,←forall_and,n3]
  intro a h i
  split_ifs
  ·exact h i
  ·exact(h i).symm
 have h₂: ∀ a∈((Fintype.piFinset fun _:Fin n↦A)) ×ˢ ((Fintype.piFinset fun _:Fin n↦A)),n3 (n3 a)=a:=fun a _↦by
  ext<;>simp only[n3]<;>split_ifs<;>rfl
 refine sum_nbij' n3 n3 h₁ h₁ h₂ h₂ ?_
 ·rintro ⟨a,b⟩ _
  congr with i:1
  simp only[mem_piFinset,mem_insert,mem_singleton] at hε
  simp only[Pi.mul_apply,Pi.sub_apply,Function.comp_apply,n3]
  split_ifs with h
  ·simp[h]
  rw[(hε i).resolve_right h]
  ring
lemma FT (f:ι→ℝ) :
  ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,(f (a i)-f (b i)))^(2*m) =
   2⁻¹ ^n* ∑ ε∈(Fintype.piFinset fun _:Fin n↦(({-1,1}:Finset ℝ))),
    ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,ε i*(f (a i)-f (b i)))^(2*m):=by
 let B:=(Fintype.piFinset fun _:Fin n↦A)
 have: ∀ ε∈(Fintype.piFinset fun _:Fin n↦(({-1,1}:Finset ℝ))),
  ∑ a∈B,∑ b∈B,(∑ i,ε i*(f (a i)-f (b i)))^(2*m) =
   ∑ a∈B,∑ b∈B,(∑ i,(f (a i)-f (b i)))^(2*m) :=
  fun ε hε↦Aj A f _ hε fun z:Fin n→ℝ↦univ.sum z^(2*m)
 rw[Finset.sum_congr rfl this,sum_const,card_piFinset_const,card_pair,nsmul_eq_mul,
  Nat.cast_pow,Nat.cast_two,inv_pow,inv_mul_cancel_left₀]
 ·positivity
 ·norm_num
lemma CM (f:ι→ℝ) :
  ∑ ε∈(Fintype.piFinset fun _:Fin n↦(({-1,1}:Finset ℝ))),
   ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,ε i*(f (a i)-f (b i)))^(2*m) =
   ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),∑ k∈piAntidiag univ (2*m),
     (multinomial univ k* ∏ t,(f (a t)-f (b t))^k t) *
      ∑ ε∈(Fintype.piFinset fun _:Fin n↦(({-1,1}:Finset ℝ))),∏ t,ε t^k t:=by
 simp only[@sum_comm _ _ (Fin n→ℝ) _ _ ((Fintype.piFinset fun _:Fin n↦A)),sum_pow_eq_sum_piAntidiag]
 refine sum_congr rfl fun a _↦ ?_
 refine sum_congr rfl fun b _↦ ?_
 simp only[mul_pow,prod_mul_distrib,@sum_comm _ _ (Fin n→ℝ),←mul_sum,←sum_mul]
 refine sum_congr rfl fun k _↦ ?_
 rw[←mul_assoc,mul_right_comm]
lemma Ed {k:Fin n→ℕ} :
  ∑ ε∈(Fintype.piFinset fun _:Fin n↦(({-1,1}:Finset ℝ))),∏ t,ε t^k t=2^n*ite (∀ i,Even (k i)) 1 0:=by
 calc
  _= ∏ i,∑ j∈({-1,1}:Finset ℝ),j^k i:=by rw[←sum_prod_piFinset]
  _= ∏ i,if Even (k i) then 2 else 0:=by
   congr with i
   split_ifs<;>simp_all[sum_pair (show(-1:ℝ)≠1 by norm_num),one_add_one_eq_two]
  _=_:=by simp[Fintype.prod_ite_zero]
lemma FU {f:ι→ℝ} {a b:Fin n→ι} :
  ∑ k∈piAntidiag univ m,
    (multinomial univ fun a↦2*k a:ℝ)* ∏ i,(f (a i)-f (b i))^(2*k i) ≤
   m^m*(∑ i,(f (a i)-f (b i))^2)^m:=by
 rw[sum_pow_eq_sum_piAntidiag,mul_sum]
 refine sum_le_sum fun k hk↦ ?_
 rw[mem_piAntidiag] at hk
 simp only[←mul_assoc,pow_mul]
 gcongr
 norm_cast
 refine multinomial_two_mul_le_mul_multinomial.trans ?_
 rw[hk.1]
lemma CN {f:ι→ℝ} {a b:Fin n→ι} :
  m^m*(∑ i,(f (a i)-f (b i))^2:ℝ)^m ≤
   m^m*2^m*(∑ i,(f (a i)^2+f (b i)^2))^m:=by
 rw[←mul_pow,←mul_pow,←mul_pow,mul_assoc,mul_sum _ _ (2:ℝ)]
 gcongr with i
 exact add_sq_le.trans_eq (by simp)
lemma CO {f:ι→ℝ} {a b:Fin n→ι} :
  m^m*2^m*(∑ i,(f (a i)^2+f (b i)^2))^m ≤
   m^m*2^(m+(m-1)) *
    ((∑ i,f (a i)^2)^m+(∑ i,f (b i)^2)^m):=by
 rw[pow_add,←mul_assoc _ _ (2^_),mul_assoc _ (2^(m-1)),sum_add_distrib]
 gcongr
 refine add_pow_le ?_ ?_ m<;>positivity
lemma FV {f:ι→ℝ} (hm:1 ≤ m) (hA:A.Nonempty) :
   (∑ a∈(Fintype.piFinset fun _:Fin n ↦ A),∑ b∈(Fintype.piFinset fun _:Fin n ↦ A),∑ k∈piAntidiag univ m,
     ↑(multinomial univ fun i ↦ 2*k i) * ∏ t,(f (a t) - f (b t)) ^ (2*k t)) / #A ^ n
       ≤ (4 * m) ^ m * ∑ a∈(Fintype.piFinset fun _:Fin n ↦ A),(∑ i,f (a i) ^ 2) ^ m:=by
 let B:=(Fintype.piFinset fun _:Fin n ↦ A)
 calc
   (∑ a∈B,∑ b∈B,∑ k∈piAntidiag univ m,
     (multinomial univ fun i ↦ 2*k i:ℝ) * ∏ t,(f (a t) - f (b t)) ^ (2*k t)) / #A ^ n
   _≤(∑ a∈B,∑ b∈B,m ^ m*2 ^ (m+(m - 1)) *
         ((∑ i,f (a i) ^ 2) ^ m+(∑ i,f (b i) ^ 2) ^ m):ℝ) / #A ^ n:=by
     gcongr; exact FU.trans <| CN.trans CO
   _=_:=by
     simp only [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
     rw [← mul_add,← two_mul,← mul_assoc 2,← mul_assoc 2,mul_right_comm 2,← _root_.pow_succ',
       add_assoc,Nat.sub_add_cancel hm,pow_add,← mul_pow,← mul_pow,card_piFinset,prod_const,
       Finset.card_univ,Fintype.card_fin,Nat.cast_pow,mul_div_cancel_left₀]
     · norm_num
       dsimp [B]
     · positivity
section
namespace Real
lemma tp (m:ℕ) (f:ι→ℝ) (hf: ∀ i,∑ a∈(Fintype.piFinset fun _:Fin n↦A),f (a i)=0) :
  ∑ a∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,f (a i))^(2*m) ≤
   (4*m)^m* ∑ a∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,f (a i)^2)^m:=by
 obtain rfl | hm:=m.eq_zero_or_pos
 ·simp
 have w3:1≤ m:=by rwa[Nat.succ_le_iff]
 obtain rfl | hA:=A.eq_empty_or_nonempty
 ·cases n<;>cases m<;>simp
 let B:=(Fintype.piFinset fun _:Fin n↦A)
 calc
  ∑ a∈B,(∑ i,f (a i))^(2*m)
   ≤ ∑ a∈(Fintype.piFinset fun _:Fin n↦A),(∑ b∈B,|∑ i,(f (a i)-f (b i))| ^(2*m))/ #A^n:=by
   gcongr; simpa[pow_mul,sq_abs] using Ec hA f hf (2*m) _
  _=(∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),∑ k∈piAntidiag univ (2*m) with ∀ i,2∣k i,
    multinomial univ (fun i↦k i)* ∏ t,(f (a t)-f (b t))^k t)/ #A^n:=by
   rw[←sum_div]
   simp only[pow_mul,sq_abs]
   simp only[←pow_mul]
   rw[FT,CM,mul_comm,inv_pow,←div_eq_mul_inv,div_div]
   simp only[Ed,mul_ite,mul_zero,mul_one,←sum_filter,←sum_mul,even_iff_two_dvd]
   rw[mul_comm,mul_div_mul_left]
   positivity
  _=(∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),∑ k∈(piAntidiag univ m).map
     ⟨(2•·),fun _ _ h↦funext fun i↦mul_right_injective₀ two_ne_zero (congr_fun h i)⟩,
    multinomial univ (fun i↦k i)* ∏ t,(f (a t)-f (b t))^k t)/ #A^n:=by
   rw[map_nsmul_piAntidiag_univ m (ι:=Fin n) (n:=2) two_ne_zero]; congr!
  _=(∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ b∈(Fintype.piFinset fun _:Fin n↦A),∑ k∈piAntidiag univ m,
    multinomial univ (fun i↦2*k i)* ∏ t,(f (a t)-f (b t))^(2*k t))/ #A^n:=by
   simp
  _≤_:=FV w3 hA
lemma g9 (hm:m≠0) (f:ι→ℝ) (hf: ∀ i,∑ a∈(Fintype.piFinset fun _:Fin n↦A),f (a i)=0) :
  ∑ a∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,f (a i))^(2*m) ≤
   (4*m)^m*n^(m-1)* ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ i,f (a i)^(2*m):=by
 obtain _ | m:=m
 ·simp at hm
 obtain rfl | hn:=n.eq_zero_or_pos
 ·simp
 calc
  ∑ a∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,f (a i))^(2*(m+1))
   ≤ (4* ↑(m+1))^(m+1)* ∑ a∈(Fintype.piFinset fun _:Fin n↦A),(∑ i,f (a i)^2)^(m+1) :=
   tp _ f hf
  _≤(4* ↑(m+1))^(m+1)*(∑ a∈(Fintype.piFinset fun _:Fin n↦A),n^m* ∑ i,f (a i)^(2*(m+1))):= ?_
  _≤(4* ↑(m+1))^(m+1)*n^m* ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ i,f (a i)^(2*(m+1)):=by
   simp_rw[mul_assoc,mul_sum]; rfl
 gcongr with a
 rw[←div_le_iff₀' (by positivity)]
 simpa only[Finset.card_fin,pow_mul] using
  pow_sum_div_card_le_sum_pow (f:=fun i↦f (a i)^2) (s:=univ) (fun i _↦by positivity) m
end Real
namespace RCLike
variable {𝕜:Type*} [RCLike 𝕜]
lemma g9 (hm:m≠0) (f:ι→𝕜) (hf: ∀ i,∑ a∈(Fintype.piFinset fun _:Fin n↦A),f (a i)=0) :
  ∑ a∈(Fintype.piFinset fun _:Fin n↦A),‖∑ i,f (a i)‖ ^(2*m) ≤
   (8*m)^m*n^(m-1)* ∑ a∈(Fintype.piFinset fun _:Fin n↦A),∑ i,‖f (a i)‖ ^(2*m):=by
 let f₁ x:ℝ:=re (f x)
 let f₂ x:ℝ:=im (f x)
 let B:=(Fintype.piFinset fun _:Fin n↦A)
 have K1 i: ∑ a∈B,f₁ (a i)=0:=by rw[←map_sum,hf,map_zero]
 have K2 i: ∑ a∈B,f₂ (a i)=0:=by rw[←map_sum,hf,map_zero]
 have h₁:=Real.g9 hm _ K1
 have h₂:=Real.g9 hm _ K2
 simp only[pow_mul,RCLike.norm_sq_eq_def]
 simp only[←sq,map_sum,map_sum]
 calc
  ∑ a∈B,((∑ i,re (f (a i)))^2+(∑ i,im (f (a i)))^2)^m ≤
    ∑ a∈B,
     2^(m-1)*(((∑ i,re (f (a i)))^2)^m+((∑ i,im (f (a i)))^2)^m):=by
   gcongr with a; apply add_pow_le<;>positivity
  _=2^(m-1)*(∑ a∈B,(∑ i,re (f (a i)))^(2*m) +
     ∑ a∈B,(∑ i,im (f (a i)))^(2*m)):=by
   simp only[←sum_add_distrib,mul_sum,pow_mul]
  _≤2^(m-1)*((4*m)^m*n^(m-1) *
     ∑ a∈B,∑ i,re (f (a i))^(2*m)+(4*m)^m*n^(m-1) *
     ∑ a∈B,∑ i,im (f (a i))^(2*m)):=by gcongr
  _=2^(m-1)*((4*m)^m*n^(m-1) *
     ∑ a∈B,∑ i,(re (f (a i))^(2*m)+im (f (a i))^(2*m))):=by
   simp_rw[sum_add_distrib,mul_add]
  _≤2^(m-1)*((4*m)^m*n^(m-1) *
     ∑ a∈B,∑ i,2*(re (f (a i))^2+im (f (a i))^2)^m):=by
   simp_rw[pow_mul]; gcongr; apply pow_add_pow_le'<;>positivity
  _=(8*m)^m*n^(m-1)* ∑ a∈B,∑ i,(re (f (a i))^2+im (f (a i))^2)^m:=by
   simp_rw[←mul_sum,show(8:ℝ)=2*4 by norm_num,mul_pow,←pow_sub_one_mul hm (2:ℝ)]
   ring
end RCLike
end
end
section
open scoped Pointwise Combinatorics.Additive translate
section
variable {α:Type*} {g:α→ℝ} {c ε:ℝ} {A:Finset α}
open Finset
lemma Ee (hc:0<c) (hg: ∀ a∈A,0≤g a) (h: ∑ a∈A,g a≤ε*c* #A) :
  (1-ε)* #A≤ #{a∈A | g a≤c}:=by
 classical
 have:=h.trans'
  (sum_le_sum_of_subset_of_nonneg (filter_subset (¬g ·≤c) A) fun i hi _↦hg _ hi)
 have :=
  (card_nsmul_le_sum _ _ c (by simp+contextual [le_of_lt])).trans this
 rw[nsmul_eq_mul,mul_right_comm] at this
 have:=le_of_mul_le_mul_right this hc
 rw[filter_not,cast_card_sdiff (filter_subset _ _)] at this
 linarith only[this]
lemma x2 (hc:0≤c) (hε:0≤ε) (hg: ∀ a∈A,0≤g a)
  (h: ∑ a∈A,g a≤ε*c* #A):(1-ε)* #A≤ #{a∈A | g a≤c}:=by
 rcases hc.lt_or_eq with (hc | rfl)
 ·exact Ee hc hg h
 simp only[mul_zero,zero_mul] at h
 classical
 rw[one_sub_mul,sub_le_comm,←cast_card_sdiff (filter_subset _ A),←filter_not,
  filter_false_of_mem]
 ·simp only[card_empty,CharP.cast_eq_zero]; positivity
 intro i hi
 rw[(sum_eq_zero_iff_of_nonneg hg).1 (h.antisymm (sum_nonneg hg)) i hi]
 simp
end
open Finset Real
open scoped BigOperators Pointwise NNReal ENNReal
variable {G:Type*} [Fintype G] {A S:Finset G} {f:G→ℂ} {x ε K:ℝ} {k m:ℕ}
section
variable [MeasurableSpace G] [DiscreteMeasurableSpace G]
open MeasureTheory in
lemma BD (hε:0<ε) (hm:1≤ m) (hk:64*m/ε^2≤k) :
  (8*m)^m*k^(m-1)* #A^k*k*(2*(countLp (2*m) f):ℝ)^(2*m) ≤
   1/2*((k*ε)^(2*m)* ∑ i:G,‖f i‖ ^(2*m))* #A^k:=by
 have yQ:((2*m:ℕ):ℝ≥0∞)=2*m:=by rw[Nat.cast_mul,Nat.cast_two]
 have w3:2*m≠0:=by
  refine mul_ne_zero two_pos.ne' ?_
  rw[←pos_iff_ne_zero,←Nat.succ_le_iff]
  exact hm
 rw[mul_pow (2:ℝ),←yQ,←gA w3 f,←mul_assoc,←mul_assoc,
  mul_right_comm _ (#A^k:ℝ),mul_right_comm _ (#A^k:ℝ),
  mul_right_comm _ (#A^k:ℝ)]
 rw[div_le_iff₀' (by positivity)] at hk
 have Ob:=d8 (p:=((2*m:ℕ):ℝ≥0∞)) (f:=f)
 gcongr ?_*_*_
 calc
  (8*m:ℝ)^m*k^(m-1)*k*2^(2*m)
   = (8*m)^m*2^(2*m)*(k^(m-1)*k):=by ring
  _=(64*m*k/2)^m:=by rw[pow_sub_one_mul (by omega),pow_mul,←mul_pow]; ring
  _≤(ε^2*k*k/2)^m:=by gcongr
  _=(k*ε)^(2*m)/2^m:=by ring_nf; simp_rw[one_div]
  _≤(k*ε)^(2*m)/2^1:=by gcongr; norm_num
  _=1/2*(k*ε)^(2*m):=by ring
end
variable [DecidableEq G] [AddCommGroup G]
lemma xj (hm:1≤ m) (x:G) :
  ∑ a∈(Fintype.piFinset fun _:Fin k↦A),‖∑ i,f (x-a i)-(k•((countConv (setMass A) f))) x‖ ^(2*m) ≤
   (8*m)^m*k^(m-1) *
    ∑ a∈(Fintype.piFinset fun _:Fin k↦A),∑ i,‖f (x-a i)-((countConv (setMass A) f)) x‖ ^(2*m):=by
 let f':G→ℂ:=fun a↦f (x-a)-((countConv (setMass A) f)) x
 refine(RCLike.g9 (by linarith only[hm]) f' ?_).trans_eq' ?_
 ·intro i
  rw[Fintype.sum_piFinset_apply,sum_sub_distrib]
  simp only[sum_const]
  rw[←Pi.smul_apply (card A),←tj,l1,cR]
  simp only[boole_mul,Set.indicator_apply,mem_coe]
  rw[←sum_filter,filter_mem_eq_inter,univ_inter,sub_self,smul_zero]
 congr with a:1
 simp only[sum_sub_distrib,Pi.smul_apply,sum_const,card_fin,f']
variable [MeasurableSpace G]
namespace gl
def CP (k m:ℕ) (ε:ℝ) (f:G→ℂ) (A:Finset G) (a:Fin k→G):Prop :=
 (countLp (2*m) (fun x:G↦ ∑ i,f (x-a i)-(k•((countConv (setMass A) f))) x))≤k*ε*(countLp (2*m) f)
noncomputable instance:DecidablePred (CP k m ε f A):=Classical.decPred _
noncomputable def l (k m:ℕ) (ε:ℝ) (f:G→ℂ) (A:Finset G):Finset (Fin k→G) :=
 {x∈(Fintype.piFinset fun _:Fin k↦A) | CP k m ε f A x}
lemma yR (hε:0<ε) (hm:1≤ m)
  (h: ∑ a∈(Fintype.piFinset fun _:Fin k↦A),
    ((countLp (2*m) (fun x:G↦ ∑ i:Fin k,f (x-a i)-(k•((countConv (setMass A) f))) x))^(2*m):ℝ) ≤
   1/2*(k*ε*(countLp (2*m) f))^(2*m)* #A^k) :
  (#A^k:ℝ)/2≤ #(l k m ε f A):=by
 rw[←Nat.cast_pow,←Fintype.card_piFinset_const] at h
 have Ob:=d8 (p:=2*m) (f:=f)
 have:=x2 (by positivity) (by norm_num)
  (fun _ _↦pow_nonneg d8 _) h
 norm_num1 at this
 rw[Fintype.card_piFinset_const,mul_comm,mul_one_div,Nat.cast_pow] at this
 refine this.trans_eq ?_
 rw[l]
 congr with a:3
 refine pow_le_pow_iff_left₀ ?_ ?_ ?_<;>first | positivity | exact d8
variable [DiscreteMeasurableSpace G]
open MeasureTheory in
lemma xk (hm:1≤ m) (hA:A.Nonempty) :
  (8*m)^m*k^(m-1)* ∑ a∈(Fintype.piFinset fun _:Fin k↦A),∑ i,(countLp (2*m) (τ (a i) f-(countConv (setMass A) f)))^(2*m) ≤
   (8*m)^m*k^(m-1)* ∑ _a∈(Fintype.piFinset fun _:Fin k↦A),∑ _i:Fin k,(2*(countLp (2*m) f))^(2*m):=by
 have yQ:((2*m:ℕ):ℝ≥0∞)=2*m:=by rw[Nat.cast_mul,Nat.cast_two]
 have w3:1<2*m:=(Nat.mul_le_mul_left 2 hm).trans_lt'<| by norm_num1
 have MX:(1:ℝ≥0∞)≤2*m:=by rw[←yQ,Nat.one_le_cast]; exact w3.le
 gcongr
 ·exact d8
 refine(yM MX).trans ?_
 rw[jX,two_mul (countLp (2*m) f),add_le_add_iff_left]
 have K3:((2*m:ℝ≥0):ℝ≥0∞)=2*m:=by
  rw[ENNReal.coe_mul,ENNReal.coe_two,ENNReal.coe_natCast]
 have:(1:ℝ≥0)<2*m:=by
  rw[←Nat.cast_two,←Nat.cast_mul,Nat.one_lt_cast]
  exact w3
 rw[←K3,fA]
 refine(wU this.le _ _).trans ?_
 rw[uN hA,mul_one]
open MeasureTheory in
lemma Hp (hε:0<ε) (hm:1≤ m) (hk:(64:ℝ)*m/ε^2≤k) :
  (#A^k:ℝ)/2≤ #(l k m ε f A):=by
 have:0<k:=by
  rw[← @Nat.cast_pos ℝ]
  refine hk.trans_lt' ?_
  refine div_pos (mul_pos (by norm_num1) ?_) (pow_pos hε _)
  rw[Nat.cast_pos,←Nat.succ_le_iff]
  exact hm
 rcases A.eq_empty_or_nonempty with (rfl | hA)
 ·simp[zero_pow this.ne']
 refine yR hε hm ?_
 have w3:2*m≠0:=by linarith
 have yQ:((2*m:ℕ):ℝ≥0∞)=2*m:=by rw[Nat.cast_mul,Nat.cast_two]
 rw[←yQ,mul_pow]
 simp only[gA w3]
 rw[sum_comm]
 have: ∀ x:G,∑ a∈(Fintype.piFinset fun _:Fin k↦A),
   ‖∑ i,f (x-a i)-(k•((countConv (setMass A) f))) x‖ ^(2*m) ≤
  (8*m)^m*k^(m-1) *
   ∑ a∈(Fintype.piFinset fun _:Fin k↦A),∑ i,‖f (x-a i)-((countConv (setMass A) f)) x‖ ^(2*m) :=
  xj hm
 refine(sum_le_sum fun x _↦this x).trans ?_
 rw[←mul_sum]
 simp only[@sum_comm _ _ G]
 have (a:Fin k→G) (i:Fin k) :
   ∑ x,‖f (x-a i)-((countConv (setMass A) f)) x‖ ^(2*m)=(countLp (2*m) (τ (a i) f-(countConv (setMass A) f)))^(2*m):=by
  rw[←yQ,gA w3]
  simp only[Pi.sub_apply,translate_apply]
 simp only[this]
 have :
  (8*m)^m*k^(m-1)* ∑ a∈(Fintype.piFinset fun _:Fin k↦A),∑ i,(countLp (2*m) (τ (a i) f-(countConv (setMass A) f)))^(2*m) ≤
   (8*m)^m*k^(m-1)* ∑ a∈(Fintype.piFinset fun _:Fin k↦A),∑ i,(2*(countLp (2*m) f))^(2*m) :=
  xk hm hA
 refine le_trans (mod_cast this) ?_
 simpa[mul_assoc] using BD hε hm hk
open MeasureTheory in
lemma pK {t:G} {a:Fin k→G} (ha:a∈l k m ε f A)
  (mM:(a+fun _↦t)∈l k m ε f A) (hk:0<k) (hm:1≤ m) :
  (countLp (2*m) (τ (-t) ((countConv (setMass A) f))-(countConv (setMass A) f)))≤2*ε*(countLp (2*m) f):=by
 let f₁:G→ℂ:=fun x↦ ∑ i,f (x-a i)
 let f₂:G→ℂ:=fun x↦ ∑ i,f (x-a i-t)
 have hp:(1:ℝ≥0∞)≤2*m:=by norm_cast; linarith
 have h₁:(countLp (2*m) (f₁-k•((countConv (setMass A) f))))≤k*ε*(countLp (2*m) f):=by
  rw[l,Finset.mem_filter] at ha ; exact ha.2
 have h₂:(countLp (2*m) (f₂-k•((countConv (setMass A) f))))≤k*ε*(countLp (2*m) f):=by
  rw[l,Finset.mem_filter,CP] at mM
  refine mM.2.trans_eq' ?_
  congr with i:1
  simp[sub_sub,f₂]
 have h₃:f₂=τ t f₁:=by
  ext i:1
  rw[translate_apply]
  refine Finset.sum_congr rfl fun j _↦ ?_
  rw[sub_right_comm]
 have Hq:(countLp (2*m) (τ t f₁-k•((countConv (setMass A) f))))=(countLp (2*m) (τ (-t) (τ t f₁-k•((countConv (setMass A) f))))):=by
  rw[jX]
 have MY:(countLp (2*m) (τ t f₁-k•((countConv (setMass A) f))))=(countLp (2*m) (f₁-τ (-t) (k•((countConv (setMass A) f))))):=by
  rw[Hq,translate_sub_right,translate_translate]
  simp
 have NH:(countLp (2*m) (τ (-t) (k•((countConv (setMass A) f)))-f₁))≤k*ε*(countLp (2*m) f):=by
  rwa[r5,←MY,←h₃]
 have:(0:ℝ)<k:=by positivity
 refine le_of_mul_le_mul_left ?_ this
 rw[←nsmul_eq_mul,←zI _ (_-(countConv (setMass A) f)),nsmul_sub,←
  translate_smul_right (-t) ((countConv (setMass A) f)) k,mul_assoc,mul_left_comm,two_mul ((k:ℝ)*_),←
  mul_assoc]
 calc
  (countLp (2*m) (τ (-t) (k•((countConv (setMass A) f)))-k•((countConv (setMass A) f))))
   ≤ (countLp (2*m) (τ (-t) (k•((countConv (setMass A) f)))-f₁))+(countLp (2*m) (f₁-k•((countConv (setMass A) f)))) :=
   ep (mod_cast hp)
  _≤k*ε*(countLp (2*m) f)+k*ε*(countLp (2*m) f):=by gcongr
end gl
end
section
section
open Finset Function Real MeasureTheory
open scoped ComplexConjugate ENNReal NNReal translate
variable {α 𝕜 E:Type*} [MeasurableSpace α]
section NormedAddCommGroup
variable [NormedAddCommGroup E] {p q:ℝ≥0∞} {w:α→ℝ≥0} {f g h:α→E}
noncomputable def b0 (p:ℝ≥0∞) (w:α→ℝ≥0) (f:α→E):ℝ :=
 lpNorm f p<| .sum fun i↦w i• .dirac i
variable [Finite α]
variable [Fintype α] [DiscreteMeasurableSpace α]
omit [Fintype α]
end NormedAddCommGroup
end
end
section
section
open Finset Fintype Function MeasureTheory RCLike Real
open scoped ENNReal NNReal Pointwise
variable {G:Type*} [DecidableEq G] [Fintype G] [AddCommGroup G] {p:ℕ} {aL a0 A:Finset G}
 {ε δ:ℝ}
private def c (p:ℕ) (A:Finset G) (s:Fin p→G):Finset G:=univ.inf fun i↦s i+ᵥ A
variable [MeasurableSpace G]
noncomputable def s (p:ℝ≥0) (ε:ℝ) (aL a0 A:Finset G):Finset G :=
 {x | (1-ε)*(b0 p ((al (setMass aL) (setMass a0))) ((al ((Set.indicator ((A:Set G)) fun _↦(1:(ℝ)))) ((Set.indicator A fun _↦(1:_))))))<((al ((Set.indicator A fun _↦(1:_))) ((Set.indicator A fun _↦(1:_))))) x}
variable [DiscreteMeasurableSpace G]
end
end
section
open scoped BigOperators
namespace BekerAnalytic
open Finset
abbrev AddCharacter (G:Type*) [AddCommGroup G]:=G→+ AddCircle (1:ℝ)
structure aj (G:Type*) [AddCommGroup G] where
 eX:Finset (AddCharacter G)
 width:AddCharacter G→NNReal
namespace aj
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H]
def rank (B:aj G):ℕ:=B.eX.card
def ai (B:aj G) (t:NNReal):aj G where
 eX:=B.eX
 width γ:=t*B.width γ
@[simp] lemma oC (B:aj G) (t:NNReal) (γ:AddCharacter G) :
  (B.ai t).width γ=t*B.width γ:=rfl
@[simp] lemma oD (B:aj G):B.ai 1=B:=by
 cases B
 simp[ai]
@[simp] lemma vl (B:aj G) (s t:NNReal) :
  (B.ai s).ai t=B.ai (t*s):=by
 cases B
 simp[ai,mul_assoc]
noncomputable def carrier [Fintype G] (B:aj G):Finset G:=by
 classical
 exact Finset.univ.filter fun x ↦
  ∀ γ∈B.eX,‖γ x‖ ≤(B.width γ:ℝ)
@[simp] lemma mem_carrier [Fintype G] (B:aj G) (x:G) :
  x∈B.carrier↔ ∀ γ∈B.eX,‖γ x‖ ≤(B.width γ:ℝ):=by
 classical
 simp[carrier]
lemma sb [Fintype G] (B:aj G):0∈B.carrier:=by
 rw[mem_carrier]
 intro γ n4
 simp
lemma aE [Fintype G] (B:aj G):B.carrier.Nonempty :=
 ⟨0,B.sb⟩
lemma ec [Fintype G] {B:aj G} {x:G} :
  -x∈B.carrier↔x∈B.carrier:=by
 simp only[mem_carrier]
 constructor<;>intro hx γ n4
 ·simpa only[map_neg,norm_neg] using hx γ n4
 ·simpa only[map_neg,norm_neg] using hx γ n4
lemma b5 [Fintype G] {B:aj G} {s t:NNReal} (pA:s≤t) :
  (B.ai s).carrier⊆(B.ai t).carrier:=by
 intro x hx
 rw[mem_carrier] at hx ⊢
 intro γ n4
 have d5:(s:ℝ)*(B.width γ:ℝ) ≤
   (t:ℝ)*(B.width γ:ℝ):=by
  gcongr
 exact(hx γ n4).trans d5
lemma e7 [Fintype G] {B:aj G} {s t:NNReal} {x y:G}
  (hx:x∈(B.ai s).carrier) (hy:y∈(B.ai t).carrier) :
  x+y∈(B.ai (s+t)).carrier:=by
 rw[mem_carrier] at hx hy ⊢
 intro γ n4
 rw[map_add]
 calc
  ‖γ x+γ y‖ ≤ ‖γ x‖ + ‖γ y‖ :=norm_add_le _ _
  _≤(s:ℝ)*(B.width γ:ℝ)+(t:ℝ)*(B.width γ:ℝ) :=
   add_le_add (hx γ n4) (hy γ n4)
  _=((s+t:NNReal):ℝ)*(B.width γ:ℝ):=by
   push_cast
   ring
lemma j0 [Fintype G] {B:aj G} {s t:NNReal} {x y:G}
  (hx:x∈(B.ai s).carrier) (hy:y∈(B.ai t).carrier) :
  x-y∈(B.ai (s+t)).carrier:=by
 rw[sub_eq_add_neg]
 exact e7 hx (ec.mpr hy)
noncomputable def map (B:aj G) (e:G ≃+ H):aj H:=by
 classical
 exact
   { eX:=B.eX.image fun γ↦γ.comp e.symm.toAddMonoidHom
     width:=fun δ↦B.width (δ.comp e.toAddMonoidHom) }
end aj
end BekerAnalytic
end
section
open Finset
open scoped NNReal
namespace BekerAnalytic.br
noncomputable section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
structure aY (G:Type*) [AddCommGroup G] [Fintype G]
  [DecidableEq G] where
 ba:aj G
 outer:ℝ≥0
 inner:ℝ≥0
 regular:0< inner∧inner≤outer ∧
  (ba.ai (outer+inner)).carrier.card ≤
   2*(ba.ai (outer-inner)).carrier.card
 set:Finset G
 nonempty:set.Nonempty
 mo:set⊆(ba.ai outer).carrier
namespace aY
def e8 (s:aY G):Finset G :=
 (s.ba.ai s.outer).carrier
def density (s:aY G):ℝ :=
 (s.set.card:ℝ)/s.e8.card
def rank (s:aY G):ℕ:=s.ba.rank
def card (s:aY G):ℕ:=s.e8.card
end aY
def dk (q:ℝ) (aq:ℕ) (aU:ℝ)
  (s t:aY G):Prop :=
 q*s.density≤t.density ∧
  t.rank≤ s.rank+aq ∧
  Real.exp (-aU)*(s.card:ℝ)≤(t.card:ℝ)
inductive et (q:ℝ) (aq:ℕ) (aU:ℝ) :
  ℕ→aY G→aY G→Prop
 | nil (s:aY G):et q aq aU 0 s s
 | cons {n:ℕ} {s t u:aY G}
   (pA:dk q aq aU s t)
   (x5:et q aq aU n t u) :
   et q aq aU (n+1) s u
end
end BekerAnalytic.br
end
section
open Finset Function
open scoped BigOperators translate
namespace BekerAnalytic
noncomputable section
section BF
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def af (A:Finset G) (x:G):ℝ :=
 if x∈A then (#A:ℝ)⁻¹ else 0
def ao (f g:G→ℝ) (x:G):ℝ :=
 ∑ y:G,f y*g (x-y)
omit [AddCommGroup G] [Fintype G] in
@[simp] lemma dj {A:Finset G} {x:G} (hx:x∈A) :
  af A x=(#A:ℝ)⁻¹ :=by
 simp[af,hx]
omit [AddCommGroup G] [Fintype G] in
lemma bO (A:Finset G) (x:G) :
  0≤af A x:=by
 unfold af
 split_ifs
 ·exact inv_nonneg.mpr (Nat.cast_nonneg _)
 ·exact le_rfl
omit [AddCommGroup G] [Fintype G] in
lemma d6 {A:Finset G} (hA:A.Nonempty) (x:G) :
  af A x≠0↔x∈A:=by
 unfold af
 split_ifs with hx
 ·simp[hx,hA.card_ne_zero]
 ·simp[hx]
omit [AddCommGroup G] in
lemma cf {A:Finset G} (hA:A.Nonempty) :
  ∑ x:G,af A x=1:=by
 change(∑ x∈(univ:Finset G),if x∈A then (#A:ℝ)⁻¹ else 0)=1
 rw[←Finset.sum_filter]
 have eI:univ.filter (fun x:G↦x∈A)=A:=by ext; simp
 rw[eI]
 simp[hA.card_ne_zero]
omit [DecidableEq G] in
lemma e9 {f g:G→ℝ}
  (hf: ∀ x,0≤f x) (hg: ∀ x,0≤g x) (z:G) :
  0≤ao f g z:=by
 exact sum_nonneg fun x _↦mul_nonneg (hf x) (hg (z-x))
end BF
section Algebra
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
omit [DecidableEq G] in
lemma fG (f g:G→ℝ) :
  ao f g=ao g f:=by
 funext x
 rw[ao,ao]
 refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y↦ ?_
 simp[mul_comm]
omit [DecidableEq G] in
lemma iz (f g:G→ℝ) :
  ∑ x:G,ao f g x=(∑ x:G,f x)* ∑ x:G,g x:=by
 simp_rw[ao,Finset.sum_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro y _
 rw[←Finset.mul_sum]
 congr 1
 exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x↦by simp
end Algebra
end
end BekerAnalytic
end
section
open Finset
open scoped BigOperators NNReal symmDiff
namespace BekerAnalytic
namespace aj
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def a1 (B:aj G):Prop :=
 let d:ℕ:=max B.rank 1
 ∀ aF:ℝ≥0,
  aF≤1/(100*(d:ℝ≥0)) →
   (1-100*(d:ℝ)*(aF:ℝ))*(B.carrier.card:ℝ) ≤
     ((B.ai (1-aF)).carrier.card:ℝ) ∧
   ((B.ai (1+aF)).carrier.card:ℝ) ≤
     (1+100*(d:ℝ)*(aF:ℝ))*(B.carrier.card:ℝ)
noncomputable def fp (A:Finset G) (t:G):Finset G :=
 A.map (Equiv.addRight t).toEmbedding
omit [DecidableEq G] [Fintype G] in
@[simp] lemma lr {A:Finset G} {t x:G} :
  x∈fp A t↔x-t∈A:=by
 simp[fp,sub_eq_add_neg]
lemma kY
  {B:aj G} {a8 eta:ℝ≥0} (fC:eta≤a8) {t:G}
  (ht:t∈(B.ai eta).carrier) :
  (fp (B.ai a8).carrier t) ∆ (B.ai a8).carrier ⊆
   (B.ai (a8+eta)).carrier \ (B.ai (a8-eta)).carrier:=by
 intro x hx
 rw[Finset.mem_symmDiff] at hx
 rw[Finset.mem_sdiff]
 constructor
 ·rcases hx with hx | hx
  ·rw[lr] at hx
   have Ay:=e7 hx.1 ht
   simpa using Ay
  ·exact b5 (le_add_of_nonneg_right (by positivity)) hx.1
 ·intro oG
  have zM:x∈(B.ai a8).carrier:=by
   exact b5 (tsub_le_self) oG
  have Jk:x-t∈(B.ai a8).carrier:=by
   have eY: -t∈(B.ai eta).carrier:=ec.mpr ht
   have xq:=e7 oG eY
   simpa[sub_eq_add_neg,tsub_add_cancel_of_le fC] using xq
  have xr:x∈fp (B.ai a8).carrier t:=by
   rwa[lr]
  rcases hx with hx | hx
  ·exact hx.2 zM
  ·exact hx.2 xr
lemma kB
  {B:aj G} {a8 eta:ℝ≥0} (fC:eta≤a8) {t:G}
  (ht:t∈(B.ai eta).carrier) :
  ((fp (B.ai a8).carrier t) ∆
    (B.ai a8).carrier).card ≤
   (B.ai (a8+eta)).carrier.card -
    (B.ai (a8-eta)).carrier.card:=by
 have sj :
   (B.ai (a8-eta)).carrier ⊆
    (B.ai (a8+eta)).carrier :=
  b5 ((tsub_le_self).trans (le_add_of_nonneg_right (by positivity)))
 calc
  ((fp (B.ai a8).carrier t) ∆
    (B.ai a8).carrier).card ≤
    ((B.ai (a8+eta)).carrier \
     (B.ai (a8-eta)).carrier).card :=
   Finset.card_le_card (kY fC ht)
  _=(B.ai (a8+eta)).carrier.card -
    (B.ai (a8-eta)).carrier.card :=
   Finset.card_sdiff_of_subset sj
lemma gY
  (A:Finset G) (t:G) :
  ∑ x:G,|af A (x-t)-af A x| =
   (((fp A t) ∆ A).card:ℝ)/(A.card:ℝ):=by
 have gX (x:G) :
   |af A (x-t)-af A x| =
    if x∈(fp A t) ∆ A then (A.card:ℝ)⁻¹ else 0:=by
  by_cases Ay:x-t∈A<;>by_cases hx:x∈A <;>
   simp[af,Finset.mem_symmDiff,lr,
    Ay,hx,abs_of_nonneg]
 simp_rw[gX]
 rw[←Finset.sum_filter]
 simp[div_eq_mul_inv]
lemma jf
  {B:aj G} {a8 eta:ℝ≥0} (fC:eta≤a8) {t:G}
  (ht:t∈(B.ai eta).carrier) :
  ∑ x:G,
    |af (B.ai a8).carrier (x-t) -
     af (B.ai a8).carrier x| ≤
   (((B.ai (a8+eta)).carrier.card -
    (B.ai (a8-eta)).carrier.card:ℕ):ℝ) /
     ((B.ai a8).carrier.card:ℝ):=by
 rw[gY]
 rw[div_eq_mul_inv,div_eq_mul_inv]
 gcongr
 exact_mod_cast kB fC ht
lemma cN
  {B:aj G} (dF:B.a1) {aF:ℝ≥0}
  (dy:aF≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
  {t:G} (ht:t∈(B.ai aF).carrier) :
  ∑ x:G,
    |af B.carrier (x-t) -
     af B.carrier x| ≤
   200*((max B.rank 1:ℕ):ℝ)*(aF:ℝ):=by
 let d:ℕ:=max B.rank 1
 have hd:0<d:=by simp[d]
 have Cd:aF≤1/(100*(d:ℝ≥0)):=by
  simpa[d] using dy
 have oH:aF≤1:=by
  apply Cd.trans
  rw[div_le_one]
  ·exact_mod_cast(show 1≤100*d by omega)
  ·positivity
 have El :=
  jf
   (B:=B) (a8:=(1:ℝ≥0)) (eta:=aF) oH ht
 simp only[oD] at El
 simp only[a1] at dF
 have jt:=dF aF (by simpa[d] using Cd)
 have sj :
   (B.ai (1-aF)).carrier.card ≤
    (B.ai (1+aF)).carrier.card :=
  Finset.card_le_card
   (b5
    (tsub_le_self.trans (le_add_of_nonneg_right (show 0≤aF by exact bot_le))))
 have BG:(0:ℝ)<B.carrier.card:=by
  exact_mod_cast B.aE.card_pos
 apply El.trans
 rw[Nat.cast_sub sj]
 rw[div_le_iff₀ BG]
 nlinarith[jt.1,jt.2]
end aj
end BekerAnalytic
end
section
open Finset
open scoped BigOperators NNReal
namespace BekerAnalytic
noncomputable section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def bs (A:Finset G) (x:G):ℝ :=
 if x∈A then 1 else 0
end
end BekerAnalytic
end
section
open Finset Function Real
open Complex (re)
open scoped BigOperators ComplexConjugate
namespace BekerAnalytic
namespace c5
variable {G:Type*} [Fintype G] [AddCommGroup G]
noncomputable def c6 (A:Finset G) (psi:AddChar G ℂ):ℂ :=
 ∑ x∈A,psi x
noncomputable def cj (A:Finset G) (eta:ℝ):Finset (AddChar G ℂ) :=
 Finset.univ.filter fun psi↦eta*A.card≤ ‖c6 A psi‖
@[simp] lemma gm {A:Finset G} {eta:ℝ} {psi:AddChar G ℂ} :
  psi∈cj A eta↔eta*A.card≤ ‖c6 A psi‖ :=by
 simp[cj]
end c5
end BekerAnalytic
end
section
open Finset
open scoped BigOperators NNReal
namespace BekerAnalytic
noncomputable section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def dd (f:G→ℝ):ℕ→G→ℝ
 | 0=>af {0}
 | n+1=>ao (dd f n) f
@[simp] lemma j2 (f:G→ℝ) (n:ℕ) :
  dd f (n+1) =
   ao (dd f n) f:=rfl
lemma sV {f:G→ℝ} (hf: ∀ x,0≤f x) :
  ∀ n x,0≤dd f n x:=by
 intro n
 induction n with
 | zero =>
   exact bO {0}
 | succ n AD =>
   exact e9 AD hf
lemma oI {f:G→ℝ} (hf: ∑ x:G,f x=1) :
  ∀ n,∑ x:G,dd f n x=1:=by
 intro n
 induction n with
 | zero =>
   exact cf (singleton_nonempty 0)
 | succ n AD =>
   rw[j2,iz,AD,hf,one_mul]
lemma jK
  (B:aj G) (σ:ℝ≥0) :
  ∀ n x,dd (af (B.ai σ).carrier) n x≠0 →
   x∈(B.ai ((n:ℝ≥0)*σ)).carrier:=by
 intro n
 induction n with
 | zero =>
   intro x hx
   have PV:x=0:=by
    simpa using
     (d6 (singleton_nonempty 0) x).mp hx
   subst x
   simp
 | succ n AD =>
   intro x hx
   rw[j2,ao] at hx
   obtain ⟨y,-,hy⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
   have Lf:dd (af (B.ai σ).carrier) n y≠0 :=
    (mul_ne_zero_iff.mp hy).1
   have HB:af (B.ai σ).carrier (x-y)≠0 :=
    (mul_ne_zero_iff.mp hy).2
   have Jp:=AD y Lf
   have F2:x-y∈(B.ai σ).carrier :=
    (d6
     (B.ai σ).aE (x-y)).mp HB
   have xq:=aj.e7 Jp F2
   have Lg:y+(x-y)=x:=by simp
   rw[Lg] at xq
   simpa[Nat.cast_add,Nat.cast_one,add_mul] using xq
def cG (w:G→ℝ) (ψ:AddChar G ℂ):ℂ :=
 ∑ x:G,(w x:ℂ)*ψ x
lemma jT (A:Finset G) (ψ:AddChar G ℂ) :
  cG (af A) ψ =
   ((A.card:ℝ)⁻¹ :ℂ)*c5.c6 A ψ:=by
 calc
  cG (af A) ψ =
    ∑ x∈A,((A.card:ℝ)⁻¹ :ℂ)*ψ x:=by
   rw[cG,←Finset.sum_subset (s₁:=A) (s₂:=Finset.univ)]
   ·apply Finset.sum_congr rfl
    intro x hx
    simp[af,hx]
   ·simp
   ·intro x MC Ep
    simp[af,Ep]
  _=((A.card:ℝ)⁻¹ :ℂ)*c5.c6 A ψ:=by
   rw[c5.c6,Finset.mul_sum]
lemma fy
  (C:aj G) (ψ:AddChar G ℂ)
  (Jq:ψ∉c5.cj C.carrier (1/2)) :
  ‖cG (af C.carrier) ψ‖ <1/2:=by
 have ch:(0:ℝ)<C.carrier.card:=by
  exact_mod_cast C.aE.card_pos
 have Er :
   ‖c5.c6 C.carrier ψ‖ <(1/2:ℝ)*C.carrier.card:=by
  apply lt_of_not_ge
  intro h
  exact Jq (c5.gm.mpr h)
 calc
  ‖cG (af C.carrier) ψ‖ =
    (C.carrier.card:ℝ)⁻¹ * ‖c5.c6 C.carrier ψ‖ :=by
   rw[jT,norm_mul]
   simp
  _<(C.carrier.card:ℝ)⁻¹ *
    ((1/2:ℝ)*C.carrier.card) :=
   mul_lt_mul_of_pos_left Er (inv_pos.mpr ch)
  _=1/2:=by field_simp
omit [DecidableEq G] in
lemma jb (f g:G→ℝ) (ψ:AddChar G ℂ) :
  cG (ao f g) ψ=cG f ψ*cG g ψ:=by
 unfold cG ao
 push_cast
 calc
  ∑ x:G,(∑ y:G,(f y:ℂ)*(g (x-y):ℂ))*ψ x =
    ∑ x:G,∑ y:G,(f y:ℂ)*(g (x-y):ℂ)*ψ x:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw[Finset.sum_mul]
  _= ∑ y:G,∑ x:G,(f y:ℂ)*(g (x-y):ℂ)*ψ x :=
   Finset.sum_comm
  _ =
    ∑ y:G,((f y:ℂ)*ψ y) *
     ∑ z:G,(g z:ℂ)*ψ z:=by
   apply Finset.sum_congr rfl
   intro y hy
   rw[Finset.mul_sum]
   refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun z↦ ?_
   have Jq:ψ z=ψ y*ψ (z-y):=by
    calc
     ψ z=ψ (y+(z-y)):=congrArg ψ (by simp)
     _=ψ y*ψ (z-y):=AddChar.map_add_eq_mul ψ y (z-y)
   simp only[Equiv.subRight_apply]
   rw[Jq]
   ring
  _=(∑ y:G,(f y:ℂ)*ψ y) *
    ∑ z:G,(g z:ℂ)*ψ z:=by
   simpa using
    (Finset.sum_mul (univ:Finset G) (fun y↦(f y:ℂ)*ψ y)
     (∑ z:G,(g z:ℂ)*ψ z)).symm
lemma qZ (f:G→ℝ) (ψ:AddChar G ℂ) :
  ∀ n,cG (dd f n) ψ=cG f ψ^n:=by
 intro n
 induction n with
 | zero =>
   unfold cG
   rw[Fintype.sum_eq_single 0]
   ·simp[dd,af]
   ·intro y hy
    simp[dd,af,hy]
 | succ n AD =>
   rw[j2,jb,AD,pow_succ]
omit [DecidableEq G] in
lemma tZ {w:G→ℝ} (hw: ∀ x,0≤w x)
  (ψ:AddChar G ℂ) :
  ‖cG w ψ‖ ≤ ∑ x:G,w x:=by
 unfold cG
 calc
  ‖∑ x:G,(w x:ℂ)*ψ x‖ ≤
    ∑ x:G,‖(w x:ℂ)*ψ x‖ :=norm_sum_le _ _
  _= ∑ x:G,w x:=by
   apply Finset.sum_congr rfl
   intro x hx
   simp[hw x]
def ed (B:aj G) (σ:ℝ≥0) (n:ℕ):G→ℝ :=
 ao
  (af (B.ai (1+(n:ℝ≥0)*σ)).carrier)
  (dd (af (B.ai σ).carrier) n)
lemma qw (B:aj G) (σ:ℝ≥0) (n:ℕ) (x:G) :
  0≤ed B σ n x:=by
 exact e9
  (bO _)
  (sV (bO _) n) x
lemma sm (B:aj G) (σ:ℝ≥0) (n:ℕ) :
  ∑ x:G,ed B σ n x=1:=by
 rw[ed,iz,
  cf (B.ai (1+(n:ℝ≥0)*σ)).aE,
  oI
   (cf (B.ai σ).aE),one_mul]
lemma nc
  (B:aj G) (σ:ℝ≥0) (n:ℕ) {x:G} (hx:x∈B.carrier) :
  ed B σ n x =
   (((B.ai (1+(n:ℝ≥0)*σ)).carrier.card:ℝ)⁻¹):=by
 rw[ed,fG]
 simp only[ao]
 calc
  ∑ t:G,dd (af (B.ai σ).carrier) n t *
     af (B.ai (1+(n:ℝ≥0)*σ)).carrier (x-t) =
    ∑ t:G,dd (af (B.ai σ).carrier) n t *
     (((B.ai (1+(n:ℝ≥0)*σ)).carrier.card:ℝ)⁻¹):=by
   apply Finset.sum_congr rfl
   intro t ht
   by_cases Jr :
     dd (af (B.ai σ).carrier) n t=0
   ·simp[Jr]
   ·have On:t∈(B.ai ((n:ℝ≥0)*σ)).carrier :=
     jK B σ n t Jr
    have Ay:x-t ∈
      (B.ai (1+(n:ℝ≥0)*σ)).carrier:=by
     exact aj.j0
      (B:=B) (s:=1) (t:=(n:ℝ≥0)*σ)
      (by simpa using hx) On
    rw[dj Ay]
  _=(∑ t:G,
     dd (af (B.ai σ).carrier) n t) *
    (((B.ai (1+(n:ℝ≥0)*σ)).carrier.card:ℝ)⁻¹):=by
   rw[Finset.sum_mul]
  _=(((B.ai (1+(n:ℝ≥0)*σ)).carrier.card:ℝ)⁻¹):=by
   rw[oI
    (cf (B.ai σ).aE)]
   simp
omit [DecidableEq G] in
lemma oJ
  {B:aj G} (dF:B.a1) {σ:ℝ≥0} (n:ℕ)
  (dV:(n:ℝ≥0)*σ ≤
   1/(100*(max B.rank 1:ℕ):ℝ≥0)) :
  (B.ai (1+(n:ℝ≥0)*σ)).carrier.card ≤
   2*B.carrier.card:=by
 let κ:ℝ≥0:=(n:ℝ≥0)*σ
 let d:ℕ:=max B.rank 1
 have jt:=dF κ (by simpa[κ,d] using dV)
 have n6:(1+100*(d:ℝ)*(κ:ℝ))≤2:=by
  have NM:(κ:ℝ)≤1/(100*(d:ℝ)):=by
   exact_mod_cast(show κ≤1/(100*(d:ℝ≥0)) by
    simpa[κ,d] using dV)
  have hd:(0:ℝ)<d:=by exact_mod_cast(show 0<d by simp[d])
  calc
   1+100*(d:ℝ)*(κ:ℝ) ≤
     1+100*(d:ℝ)*(1/(100*(d:ℝ))):=by gcongr
   _=2:=by field_simp; ring
 have Js :
   ((B.ai (1+κ)).carrier.card:ℝ) ≤
    2*(B.carrier.card:ℝ):=by
  calc
   ((B.ai (1+κ)).carrier.card:ℝ) ≤
     (1+100*(d:ℝ)*(κ:ℝ))*(B.carrier.card:ℝ):=by
    simpa[κ,d] using jt.2
   _≤2*(B.carrier.card:ℝ):=by gcongr
 exact_mod_cast Js
lemma lu
  (B:aj G) (σ:ℝ≥0) (n:ℕ) (ψ:AddChar G ℂ) :
  ‖cG (ed B σ n) ψ‖ ≤
   ‖cG (af (B.ai σ).carrier) ψ‖ ^n:=by
 rw[ed,jb,
  qZ,norm_mul,norm_pow]
 have ju :
   ‖cG (af
    (B.ai (1+(n:ℝ≥0)*σ)).carrier) ψ‖ ≤1:=by
  simpa[cf
   (B.ai (1+(n:ℝ≥0)*σ)).aE] using
   tZ
    (w:=af
     (B.ai (1+(n:ℝ≥0)*σ)).carrier)
    (bO _) ψ
 exact mul_le_of_le_one_left (by positivity) ju
end
end BekerAnalytic
end
section
open Finset
open scoped BigOperators NNReal
namespace BekerAnalytic
noncomputable section
namespace aj
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
omit [DecidableEq G] in
lemma eP (B:aj G) :
 ∃ a8:NNReal,1/2≤a8∧a8≤1 ∧
  (B.ai a8).a1:=by
 exact Erdos787Beker.BohrSet.exists_regular_dilate (G:=G) ⟨B.eX,B.width⟩
end aj
end
end BekerAnalytic
end
section
namespace BekerAnalytic
open Finset
open scoped BigOperators Pointwise translate ENNReal NNReal
noncomputable def samplingOrder (q:ℕ) (ε:ℝ):ℕ :=
 ⌈(64:ℝ)*q/(ε/2)^2⌉₊
lemma vx
  {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {A S:Finset G} (hA:A.Nonempty) (hS:S.Nonempty)
  (q:ℕ) (hq:1≤q) (ε:ℝ) (hε:0<ε) (f:G→ℂ) :
  let k:=samplingOrder q ε
  ∃ T:Finset G,
   T⊆S ∧
   T.Nonempty ∧
   (((#A:ℝ)^k/2* #S)/(#(A+S):ℝ)^k≤ #T) ∧
   ∀ s∈T,∀ t∈T,
    (countLp (2*q) (τ (t-s) ((countConv (setMass A) f))-(countConv (setMass A) f))) ≤
     ε*(countLp (2*q) f):=by
 classical
 let k:=samplingOrder q ε
 let L:=gl.l k q (ε/2) f A
 have Ci:(64:ℝ)*q/(ε/2)^2≤k:=by
  change(64:ℝ)*q/(ε/2)^2 ≤
   (↑⌈(64:ℝ)*q/(ε/2)^2⌉₊:ℝ)
  exact Nat.le_ceil _
 have Lk:0<k:=by
  rw[← @Nat.cast_pos ℝ]
  exact Ci.trans_lt'
   (div_pos (mul_pos (by norm_num) (by positivity)) (pow_pos (half_pos hε) 2))
 have Jw:(#A:ℝ)^k/2≤ #L :=
  gl.Hp (half_pos hε) hq Ci
 have M9:L.Nonempty:=by
  rw[←card_pos,← @Nat.cast_pos ℝ]
  exact Jw.trans_lt' (by positivity)
 let P:Finset ((Fin k→G) × G):=L ×ˢ S
 let X:Finset (Fin k→G):=(Fintype.piFinset fun _:Fin k↦((A+S)))
 let φ:((Fin k→G) × G)→(Fin k→G):=fun z↦z.1+fun _↦z.2
 have pP:X.Nonempty:=(hA.add hS).piFinset_const
 have AH: ∀ z∈P,φ z∈X:=by
  rintro ⟨l,s⟩ Jx
  simp only[P,mem_product] at Jx
  simp only[X,Fintype.mem_piFinset,φ,Pi.add_apply]
  have AI:l∈L:=Jx.1
  change l∈gl.l k q (ε/2) f A at AI
  rw[gl.l,mem_filter] at AI
  have hl:l∈(Fintype.piFinset fun _:Fin k↦A):=AI.1
  intro i
  exact Finset.add_mem_add (Fintype.mem_piFinset.1 hl i) Jx.2
 have Ew: #X= #(A+S)^k:=by simp[X]
 have HI:(#X:ℝ)=(#(A+S):ℝ)^k:=by
  rw[Ew]
  norm_cast
 have F5:(#X:ℝ)≠0:=by exact_mod_cast pP.card_ne_zero
 have HJ :
   ∃ x∈X,((#L:ℝ)* #S)/ #X ≤
    ∑ z∈P with φ z=x,(1:ℝ):=by
  refine Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum AH pP ?_
  simp only[nsmul_eq_mul,sum_const,P,card_product,Nat.cast_mul]
  rw[mul_comm (#X:ℝ),div_mul_cancel₀ _ F5,mul_one]
 obtain ⟨x,G9,hx⟩:=HJ
 let Q:Finset ((Fin k→G) × G):={z∈P | φ z=x}
 let T:Finset G:=Q.image Prod.snd
 have Ex:(#Q:ℝ)= ∑ z∈P with φ z=x,(1:ℝ):=by simp[Q]
 have HK:Set.InjOn Prod.snd (Q:Set ((Fin k→G) × G)):=by
  rintro ⟨Jy,s₁⟩ Ll ⟨Jz,s₂⟩ Lm hs
  have JA:(Jy,s₁)∈Q:=Ll
  have JC:(Jz,s₂)∈Q:=Lm
  have Ow:Jy+(fun _↦s₁)=Jz+fun _↦s₂ :=
   (mem_filter.1 JA).2.trans (mem_filter.1 JC).2.symm
  cases hs
  apply Prod.ext
  ·funext i
   exact add_right_cancel (congr_fun Ow i)
  ·rfl
 have nf: #T= #Q:=card_image_iff.mpr HK
 have Ln:(0:ℝ)< #Q:=by
  have Ey:0<((#L:ℝ)* #S)/ #X :=
   div_pos (mul_pos (by exact_mod_cast M9.card_pos) (by exact_mod_cast hS.card_pos))
    (by exact_mod_cast pP.card_pos)
  exact Ey.trans_le (by simpa[Ex] using hx)
 have uT:T.Nonempty:=by
  rw[←card_pos,← @Nat.cast_pos ℝ,nf]
  exact Ln
 refine ⟨T,?_,uT,?_,?_⟩
 ·intro s JE
  obtain ⟨z,Ox,rfl⟩:=mem_image.1 JE
  exact(mem_product.1 (mem_filter.1 Ox).1).2
 ·calc
   (((#A:ℝ)^k/2* #S)/(#(A+S):ℝ)^k)
     = (((#A:ℝ)^k/2* #S)/ #X):=by rw[HI]
   _≤((#L:ℝ)* #S)/ #X:=by gcongr
   _≤ #Q:=by simpa[Ex] using hx
   _= #T:=by exact_mod_cast nf.symm
 ·intro s JE t Oy
  obtain ⟨⟨a,s'⟩,JF,Oz⟩:=mem_image.1 JE
  obtain ⟨⟨b,t'⟩,JG,OA⟩:=mem_image.1 Oy
  simp only at Oz OA
  subst s'
  subst t'
  have OB:a∈L:=(mem_product.1 (mem_filter.1 JF).1).1
  have OC:b∈L:=(mem_product.1 (mem_filter.1 JG).1).1
  have OD:a+(fun _↦s)=x:=(mem_filter.1 JF).2
  have OE:b+(fun _↦t)=x:=(mem_filter.1 JG).2
  have hab:a+(fun _↦s-t)=b:=by
   funext i
   have ha:=congr_fun OD i
   have hb:=congr_fun OE i
   simp only[Pi.add_apply] at ha hb ⊢
   calc
    a i+(s-t)=(a i+s)-t:=by abel
    _=x i-t:=by rw[ha]
    _=b i:=by rw[←hb]; abel
  have HL:a+(fun _↦s-t)∈L:=by rw[hab]; exact OC
  have JH:=gl.pK
   (A:=A) (f:=f) (m:=q) (k:=k) (t:=s-t) OB HL Lk hq
  simpa[neg_sub,mul_div_cancel₀ _ (two_ne_zero' ℝ)] using JH
private lemma t5
  {G:Type*} (B C:Finset G) (hB:B.Nonempty) (hC:C.Nonempty)
  (q:ℕ) (hq:q=⌈1+Real.log (min 1 ((#C:ℝ)/ #B))⁻¹⌉₊) :
  ((#C:ℝ)/ #B)^(-((2*q:ℕ):ℝ)⁻¹)≤Real.exp 1:=by
 let r:ℝ:=min 1 ((#C:ℝ)/ #B)
 have s9:0<r:=by
  dsimp[r]
  exact lt_min one_pos (div_pos (by exact_mod_cast hC.card_pos) (by exact_mod_cast hB.card_pos))
 have xw:r≤1:=min_le_left _ _
 have sh:0<1+Real.log r⁻¹ :=by
  have Cj:0≤Real.log r⁻¹ :=
   Real.log_nonneg ((one_le_inv₀ s9).2 xw)
  linarith
 have ya:1≤q:=by
  rw[hq,Nat.one_le_ceil_iff]
  have Cj:0≤Real.log r⁻¹ :=
   Real.log_nonneg ((one_le_inv₀ s9).2 xw)
  dsimp[r] at Cj ⊢
  linarith
 calc
  ((#C:ℝ)/ #B)^(-((2*q:ℕ):ℝ)⁻¹)
    ≤ r^(-((2*q:ℕ):ℝ)⁻¹) :=
   Real.rpow_le_rpow_of_nonpos (by positivity) inf_le_right<| neg_nonpos.2<| by positivity
  _≤r^(-(1+Real.log r⁻¹)⁻¹) :=
   Real.rpow_le_rpow_of_exponent_ge (by positivity) xw<| neg_le_neg<| inv_anti₀
    sh<| (Nat.le_ceil _).trans<| by
     rw[←hq]
     exact_mod_cast Nat.le_mul_of_pos_left q (by norm_num:0<2)
  _≤r^(-(0+Real.log r⁻¹)⁻¹):=by
   obtain hr | hr:r=1∨r<1:=xw.eq_or_lt
   ·simp[hr]
   have:0<Real.log r⁻¹ :=Real.log_pos<| (one_lt_inv₀ s9).2 hr
   exact Real.rpow_le_rpow_of_exponent_ge (by positivity) xw
    (by gcongr; exact zero_le_one)
  _=r^(Real.log r)⁻¹ :=by simp[inv_neg]
  _≤Real.exp 1:=Real.rpow_inv_log_le_exp_one
private lemma sW
  {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {A:Finset G} (B C:Finset G) (u x:G) (q:ℕ) (ya:1≤q) :
  ‖(τ u ((countConv (((countConv (setMass A) (((Set.indicator B fun _↦(1:_)):G→ℂ))))) (setMass C))) -
   (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ) x‖ ≤
    (countLp (2*q) (τ u ((countConv (setMass A) (((Set.indicator B fun _↦(1:_)):G→ℂ))))-(countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) *
     (countLp (NNReal.conjExponent (2*q)) ((@setMass (ℂ) _ _) (x+ᵥ -C))):=by
 let M:ℕ:=2*q
 have z0:1<(M:ℝ≥0):=by
  norm_cast
  dsimp[M]
  omega
 have hM:(M:ℝ≥0).HolderConjugate _:=NNReal.HolderConjugate.conjExponent z0
 have PZ:(M:ℝ≥0∞).HolderConjugate _:=hM.coe_ennreal
 set F:G→ℂ:=τ u ((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))-(countConv (setMass A) ((Set.indicator B fun _↦(1:_))))
 have x8 :
   (τ u ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)))-(countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ) x =
    ((countConv F (setMass C))) x:=by simp[CJ,F]
 have hsum:((countConv F (setMass C))) x= ∑ y,F y*setMass (x+ᵥ -C) y:=by
  rw[cR]
  congr with y
  simp[neg_add_eq_sub]
 calc
  ‖(τ u ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))) -
    (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ) x‖
    = ‖∑ y,F y*setMass (x+ᵥ -C) y‖ :=by rw[x8,hsum]
  _≤ ∑ y,‖F y*setMass (x+ᵥ -C) y‖ :=norm_sum_le _ _
  _=(countLp 1 (F*setMass (x+ᵥ -C))):=by
   rw[ej]
   rfl
  _≤(countLp M F)*(countLp (NNReal.conjExponent M) ((@setMass (ℂ) _ _) (x+ᵥ -C))) :=
   yP _ _
  _=_:=by simp[F,M]
private lemma vy
  {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {A:Finset G} {ε:ℝ} (B C:Finset G)
  (hC:C.Nonempty) (u x:G) (q:ℕ) (ya:1≤q)
  (Da :
   (countLp (2*q) (τ u ((countConv (setMass A) (((Set.indicator B fun _↦(1:_)):G→ℂ))))-(countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) ≤
    ε/Real.exp 1*(countLp (2*q) (((Set.indicator B fun _↦(1:_)):G→ℂ)))) :
  ‖(τ u ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))) -
   (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ) x‖ ≤
    ε*(((#C:ℝ)/ #B)^(-((2*q:ℕ):ℝ)⁻¹)/Real.exp 1):=by
 let M:ℕ:=2*q
 have Lo:(M:ℝ≥0)≠0:=by positivity
 have z0:1<(M:ℝ≥0):=by
  norm_cast
  dsimp[M]
  omega
 have hM:(M:ℝ≥0).HolderConjugate _:=NNReal.HolderConjugate.conjExponent z0
 calc
  ‖(τ u ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))) -
    (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ) x‖
    ≤ (countLp M (τ u ((countConv (setMass A) (((Set.indicator B fun _↦(1:_)):G→ℂ))))-(countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) *
      (countLp (NNReal.conjExponent M) ((@setMass (ℂ) _ _) (x+ᵥ -C))):=by
     simpa[M] using sW B C u x q ya
  _≤ε/Real.exp 1* #B^(M:ℝ)⁻¹ *
     (countLp (NNReal.conjExponent M) ((@setMass (ℂ) _ _) (x+ᵥ -C))):=by
   gcongr
   ·exact d8
   have Lq :
     (countLp M (τ u ((countConv (setMass A) (((Set.indicator B fun _↦(1:_)):G→ℂ))))-(countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) ≤
      ε/Real.exp 1*(countLp M (((Set.indicator B fun _↦(1:_)):G→ℂ))):=by
    simpa only[M,Nat.cast_mul,Nat.cast_ofNat] using Da
   have F6:(countLp M (((Set.indicator B fun _↦(1:_)):G→ℂ)))=(#B:ℝ)^(M:ℝ)⁻¹ :=by
    rw[show(M:ℝ≥0∞)=((M:ℝ≥0):ℝ≥0∞) by norm_num,
     n2 Lo]
    norm_num
   rw[←F6]
   exact Lq
  _=ε*(((#C:ℝ)/ #B)^(-(M:ℝ)⁻¹)/Real.exp 1):=by
   rw[←mul_comm_div,rx hM.symm.lt.le hC.neg.vadd_finset,
    card_vadd_finset,card_neg,hM.symm.coe.inv_sub_one,Real.div_rpow,mul_assoc]
   any_goals positivity
   push_cast
   rw[Real.rpow_neg,Real.rpow_neg,←div_eq_mul_inv,inv_div_inv]
   all_goals positivity
  _=ε*(((#C:ℝ)/ #B)^(-((2*q:ℕ):ℝ)⁻¹)/Real.exp 1):=by
   simp[M]
private lemma sn
  {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {A:Finset G} {ε:ℝ} (hε:0<ε) (B C:Finset G)
  (hC:C.Nonempty) (u:G) (q:ℕ) (ya:1≤q)
  (eO:((#C:ℝ)/ #B)^(-((2*q:ℕ):ℝ)⁻¹)≤Real.exp 1)
  (Da :
   (countLp (2*q) (τ u ((countConv (setMass A) (((Set.indicator B fun _↦(1:_)):G→ℂ))))-(countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) ≤
    ε/Real.exp 1*(countLp (2*q) (((Set.indicator B fun _↦(1:_)):G→ℂ)))) :
  (countLp (∞) ((τ u ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))) -
   (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ)))≤ε:=by
 rw[dw]
 refine ciSup_le fun x↦(vy B C hC u x q ya Da).trans ?_
 refine mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 ?_)
 exact eO
lemma q2
  {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {A S:Finset G} (hA:A.Nonempty) (hS:S.Nonempty)
  (ε:ℝ) (hε:0<ε) (B C:Finset G) (hB:B.Nonempty) (hC:C.Nonempty) :
  let q:=⌈1+Real.log (min 1 ((#C:ℝ)/ #B))⁻¹⌉₊
  let k:=samplingOrder q (ε/Real.exp 1)
  ∃ T:Finset G,
   T⊆S∧T.Nonempty ∧
   (((#A:ℝ)^k/2* #S)/(#(A+S):ℝ)^k≤ #T) ∧
   ∀ s∈T,∀ t∈T,
    (countLp (∞) ((τ (t-s) ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))) -
     (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ)))≤ε:=by
 let r:ℝ:=min 1 ((#C:ℝ)/ #B)
 let m:ℝ:=1+Real.log r⁻¹
 have s9:0<r:=by
  dsimp[r]
  exact lt_min one_pos (div_pos (by exact_mod_cast hC.card_pos) (by exact_mod_cast hB.card_pos))
 have xw:r≤1:=min_le_left _ _
 have Pw:0< m:=by
  have:0≤Real.log r⁻¹ :=Real.log_nonneg ((one_le_inv₀ s9).2 xw)
  positivity
 have Ha:1≤⌈m⌉₊:=Nat.one_le_iff_ne_zero.2 (by positivity)
 obtain ⟨T,Ez,uT,ch,hT⟩ :=
  vx hA hS ⌈m⌉₊ Ha (ε/Real.exp 1) (by positivity)
   ((Set.indicator B fun _↦(1:_)):G→ℂ)
 refine ⟨T,Ez,uT,?_,?_⟩
 ·simpa[r,m] using ch
 ·intro s hs t ht
  apply sn hε B C hC (t-s) ⌈m⌉₊ Ha
   (t5 B C hB hC ⌈m⌉₊ (by simp[r,m]))
  simpa[r,m] using hT s hs t ht
theorem asymmetric_almost_periods
  {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {A S:Finset G} (hA:A.Nonempty) (hS:S.Nonempty)
  (ε:ℝ) (hε:0<ε) (m:ℕ) (hm:m≠0)
  (B C:Finset G) (hB:B.Nonempty) (hC:C.Nonempty) :
  let q:=⌈1+Real.log (min 1 ((#C:ℝ)/ #B))⁻¹⌉₊
  let k:=samplingOrder q ((ε/m)/Real.exp 1)
  ∃ (T:Finset G) (z:G),
   T⊆S∧z∈T ∧
   (-z+ᵥ T).Nonempty∧(-z+ᵥ T)⊆S-S ∧
   (((#A:ℝ)^k/2* #S)/(#(A+S):ℝ)^k≤ #T) ∧
   (countLp (∞) (((countConv ((convPow (setMass (-z+ᵥ T)) m)) (((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))))) -
    (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ)))≤ε:=by
 have G4:(0:ℝ)< m:=by exact_mod_cast(Nat.pos_iff_ne_zero.2 hm)
 have Ca:0<ε/(m:ℝ):=div_pos hε G4
 obtain ⟨T,Ez,uT,ch,jl⟩ :=
  q2 hA hS (ε/(m:ℝ)) Ca B C hB hC
 obtain ⟨z,hz⟩:=uT
 let X:Finset G:=-z+ᵥ T
 have pP:X.Nonempty:=by
  refine ⟨0,?_⟩
  change 0∈ -z+ᵥ T
  rw[mem_vadd_finset]
  exact ⟨z,hz,by simp⟩
 have F7: ∀ x∈X,
   (countLp (∞) ((τ x ((countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))) -
    (countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C)):G→ℂ)))≤ε/(m:ℝ):=by
  intro x hx
  change x∈ -z+ᵥ T at hx
  rw[mem_vadd_finset] at hx
  obtain ⟨t,ht,rfl⟩:=hx
  have hp:=jl z hz t ht
  simpa[sub_eq_add_neg,add_comm] using hp
 have Lr: -z+ᵥ T⊆S-S:=by
  intro x hx
  rw[mem_vadd_finset] at hx
  obtain ⟨t,ht,rfl⟩:=hx
  simpa[sub_eq_add_neg,add_comm] using sub_mem_sub (Ez ht) (Ez hz)
 set F:G→ℂ:=(countConv (((countConv (setMass A) ((Set.indicator B fun _↦(1:_)))))) (setMass C))
 refine ⟨T,z,Ez,hz,?_,Lr,?_,?_⟩
 ·simpa[X] using pP
 ·simpa using ch
 ·change(countLp (∞) ((countConv ((convPow (setMass X) m)) F)-F))≤ε
  calc
   ((countLp (∞) ((countConv ((convPow (setMass X) m)) F)-F)):ℝ)
     = (countLp (∞) (𝔼 a∈(Fintype.piFinset fun _:Fin m↦X),(τ (∑ i,a i) F-F))):=by
      rw[vI,expect_sub_distrib,expect_const pP.piFinset_const]
   _≤𝔼 a∈(Fintype.piFinset fun _:Fin m↦X),(countLp (∞) (τ (∑ i,a i) F-F)) :=
    wS le_top
   _≤𝔼 _a∈(Fintype.piFinset fun _:Fin m↦X),ε:=by
    refine expect_le_expect fun a ha↦ ?_
    calc
     ((countLp (∞) (τ (∑ i,a i) F-F)):ℝ)
       ≤ ∑ i,(countLp (∞) (τ (a i) F-F)) :=
        pJ le_top _ _ _
     _≤ ∑ _i,ε/(m:ℝ):=by
      gcongr
      simpa[F] using F7 (a _) (Fintype.mem_piFinset.1 ha _)
     _=ε:=by
      simp only[sum_const,card_fin,nsmul_eq_mul]
      rw[mul_div_cancel₀]
      exact_mod_cast hm
   _=ε:=by rw[expect_const pP.piFinset_const]
end BekerAnalytic
end
section
open AddChar Finset
open scoped BigOperators NNReal
namespace BekerAnalytic
noncomputable section
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
private lemma t7 (A:Finset G) (psi:AddChar G ℂ) :
  (∑ x:G,(af A x:ℂ)*psi x) =
   ((A.card:ℂ)⁻¹)*c5.c6 A psi:=by
 classical
 rw[c5.c6,Finset.mul_sum]
 calc
  (∑ x:G,(af A x:ℂ)*psi x) =
    ∑ x:G,if x∈A then ((A.card:ℂ)⁻¹)*psi x else 0:=by
   apply Finset.sum_congr rfl
   intro x _
   by_cases hx:x∈A<;>simp[af,hx]
  _= ∑ x∈A,((A.card:ℂ)⁻¹)*psi x:=by
   rw[←Finset.sum_filter]
   have eI :
     (Finset.univ.filter fun x:G↦x∈A)=A:=by
    ext x
    simp
   rw[eI]
private lemma pQ (A:Finset G)
  (psi:AddChar G ℂ) (t:G) :
  (1-psi t)*(∑ x:G,(af A x:ℂ)*psi x) =
   ∑ x:G,
    ((af A x-af A (x-t):ℝ):ℂ) *
     psi x:=by
 classical
 have kC :
   (∑ x:G,(af A (x-t):ℂ)*psi x) =
    psi t* ∑ x:G,(af A x:ℂ)*psi x:=by
  rw[←(Equiv.addRight t).sum_comp]
  ·change
    (∑ x:G,(af A ((x+t)-t):ℂ)*psi (x+t)) =
     psi t* ∑ x:G,(af A x:ℂ)*psi x
   simp_rw[add_sub_cancel_right,map_add_eq_mul]
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro x _
   ring
  ·simp
 push_cast
 simp_rw[sub_mul]
 rw[Finset.sum_sub_distrib,kC]
 ring
omit [DecidableEq G] in
lemma l3
  {C:aj G} (dF:C.a1) {eta:ℝ} (fC:0<eta)
  {sigma:ℝ≥0}
  (iX:sigma≤1/(100*(max C.rank 1:ℕ):ℝ≥0))
  {psi:AddChar G ℂ} (cT:psi∈c5.cj C.carrier eta)
  {t:G} (ht:t∈(C.ai sigma).carrier) :
  ‖1-psi t‖ ≤
   200*((max C.rank 1:ℕ):ℝ)*(sigma:ℝ)/eta:=by
 classical
 let F:ℂ:= ∑ x:G,(af C.carrier x:ℂ)*psi x
 have ch:(0:ℝ)<C.carrier.card:=by
  exact_mod_cast C.aE.card_pos
 have JI: ‖F‖ = ‖c5.c6 C.carrier psi‖ /C.carrier.card:=by
  dsimp[F]
  rw[t7,norm_mul]
  simp[div_eq_inv_mul]
 have iV:eta≤ ‖F‖ :=by
  rw[JI,le_div_iff₀ ch]
  exact c5.gm.mp cT
 have l4 :
   ‖1-psi t‖ * ‖F‖ ≤
    ∑ x:G,
     |af C.carrier (x-t) -
      af C.carrier x| :=by
  rw[←norm_mul,pQ C.carrier psi t]
  calc
   ‖∑ x:G,
     ((af C.carrier x -
       af C.carrier (x-t):ℝ):ℂ)*psi x‖ ≤
     ∑ x:G,
      ‖((af C.carrier x -
        af C.carrier (x-t):ℝ):ℂ)*psi x‖ :=
    norm_sum_le _ _
   _= ∑ x:G,
     |af C.carrier (x-t) -
      af C.carrier x| :=by
    apply Finset.sum_congr rfl
    intro x _
    rw[norm_mul]
    rw[Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    simp
 have AJ :=
  aj.cN
   dF iX ht
 have hmul :
   ‖1-psi t‖ *eta ≤
    200*((max C.rank 1:ℕ):ℝ)*(sigma:ℝ):=by
  calc
   ‖1-psi t‖ *eta≤ ‖1-psi t‖ * ‖F‖ :=
    mul_le_mul_of_nonneg_left iV (norm_nonneg _)
   _≤ ∑ x:G,
     |af C.carrier (x-t) -
      af C.carrier x| :=l4
   _≤200*((max C.rank 1:ℕ):ℝ)*(sigma:ℝ):=AJ
 exact(le_div_iff₀ fC).2 hmul
omit [DecidableEq G] in
lemma kj
  {C:aj G} (dF:C.a1) {sigma:ℝ≥0}
  (iX:sigma≤1/(100*(max C.rank 1:ℕ):ℝ≥0))
  {psi:AddChar G ℂ} (cT:psi∈c5.cj C.carrier (1/2))
  {t:G} (ht:t∈(C.ai sigma).carrier) :
  ‖1-psi t‖ ≤400*((max C.rank 1:ℕ):ℝ)*(sigma:ℝ):=by
 classical
 have h:=l3 dF (eta:=(1/2:ℝ))
  (by norm_num) iX cT ht
 convert h using 1
 ring
end
end BekerAnalytic
end
section
noncomputable section
open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal
namespace BekerAnalytic.LocalSpectrum
variable {G:Type*} [Fintype G] [AddCommGroup G]
def eV (setMass:G→ℝ) (K:ℝ)
  (Delta:Finset (AddChar G ℂ)):Prop :=
 ∀ u:AddChar G ℂ→ℂ,
  (∀ psi∈Delta,‖u psi‖ ≤1) →
   ∑ x:G,setMass x *
    ∏ psi∈Delta,(1+(u psi*psi x).re)≤exp K
def fO (setMass f:G→ℝ) (eta:ℝ) :
 Finset (AddChar G ℂ) :=
 Finset.univ.filter fun psi ↦
 eta*(∑ x:G,f x*setMass x) ≤
  ‖∑ x:G,(f x*setMass x:ℝ)*psi x‖
@[simp] lemma lN {setMass f:G→ℝ} {eta:ℝ}
  {psi:AddChar G ℂ} :
  psi∈fO setMass f eta ↔
   eta*(∑ x:G,f x*setMass x) ≤
    ‖∑ x:G,(f x*setMass x:ℝ)*psi x‖ :=by
 simp[fO]
end BekerAnalytic.LocalSpectrum
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators ComplexConjugate
namespace BekerAnalytic.LocalSpectrum
variable {G:Type*} [Fintype G] [AddCommGroup G]
def cy (S Delta:Finset (AddChar G ℂ)):Prop :=
 ∀ t u:Finset (AddChar G ℂ),t⊆Delta→u⊆Delta →
  Disjoint t u→(t∪u).Nonempty →
   (∑ psi∈t,psi)- ∑ psi∈u,psi∉S
omit [Fintype G] in
lemma sX (S:Finset (AddChar G ℂ)) :
  cy S ∅:=by
 intro t u ht hu x5 vE
 simp only[Finset.subset_empty] at ht hu
 subst t
 subst u
 simp at vE
omit [Fintype G] in
lemma cy.mono {S:Finset (AddChar G ℂ)}
  {Delta Gamma:Finset (AddChar G ℂ)}
  (h:cy S Delta) (l0:Gamma⊆Delta) :
  cy S Gamma:=by
 intro t u ht hu
 exact h t u (ht.trans l0) (hu.trans l0)
omit [Fintype G] in
lemma nO [Finite G]
  (S T:Finset (AddChar G ℂ))
  (hzero:0∈S)
  (hS: ∀ s,s∈S→ -s∈S) :
  ∃ Delta:Finset (AddChar G ℂ),
   Delta⊆T∧cy S Delta ∧
    ∀ psi∈T,∃ z∈Delta.addSpan,∃ s∈S,psi=z+s:=by
 let:=Fintype.ofFinite G
 classical
 let candidates:=T.powerset.filter (cy S)
 have BL:candidates.Nonempty:=by
  refine ⟨∅,?_⟩
  simp[candidates,sX]
 obtain ⟨Delta,Db,Dc⟩:=candidates.exists_maximal BL
 have dQ:=Finset.mem_filter.mp Db
 refine ⟨Delta,Finset.mem_powerset.mp dQ.1,dQ.2,?_⟩
 intro psi Lu
 by_cases zl:psi∈Delta
 ·exact ⟨psi,Finset.subset_addSpan zl,0,hzero,by simp⟩
 ·have yZ:insert psi Delta⊆T :=
   Finset.insert_subset Lu (Finset.mem_powerset.mp dQ.1)
  have hnot: ¬ cy S (insert psi Delta):=by
   intro Na
   have BM:insert psi Delta∈candidates:=by
    simp[candidates,yZ,Na]
   have l0:=Dc BM (Finset.subset_insert psi Delta)
   exact zl (l0 (Finset.mem_insert_self psi Delta))
  rw[cy] at hnot
  push Not at hnot
  obtain ⟨t,u,ht,hu,x5,vE,Dd⟩:=hnot
  have Ck:psi∈t∪u:=by
   by_contra cT
   have rU:t⊆Delta:=by
    intro a ha
    have mM:=ht ha
    rw[Finset.mem_insert] at mM
    exact mM.resolve_left (fun h↦cT (h▸Finset.mem_union_left u ha))
   have y0:u⊆Delta:=by
    intro a ha
    have mM:=hu ha
    rw[Finset.mem_insert] at mM
    exact mM.resolve_left (fun h↦cT (h▸Finset.mem_union_right t ha))
   exact dQ.2 t u rU y0 x5 vE Dd
  rw[Finset.mem_union] at Ck
  rcases Ck with EA | EB
  ·have De:psi∉u:=fun h↦Finset.disjoint_left.mp x5 EA h
   have HM:t.erase psi⊆Delta:=by
    intro a ha
    have mM:=ht (Finset.mem_of_mem_erase ha)
    rw[Finset.mem_insert] at mM
    exact mM.resolve_left (Finset.ne_of_mem_erase ha)
   have y0:u⊆Delta:=by
    intro a ha
    have mM:=hu ha
    rw[Finset.mem_insert] at mM
    exact mM.resolve_left (fun h↦De (h▸ha))
   let z:=(∑ a∈u,a)- ∑ a∈t.erase psi,a
   have hz:z∈Delta.addSpan:=by
    exact Finset.sum_sub_sum_mem_addSpan y0 HM
   refine ⟨z,hz,(∑ a∈t,a)- ∑ a∈u,a,Dd,?_⟩
   dsimp[z]
   rw[←Finset.sum_erase_add _ _ EA]
   abel
  ·have Df:psi∉t:=fun h↦Finset.disjoint_left.mp x5 h EB
   have HN:u.erase psi⊆Delta:=by
    intro a ha
    have mM:=hu (Finset.mem_of_mem_erase ha)
    rw[Finset.mem_insert] at mM
    exact mM.resolve_left (Finset.ne_of_mem_erase ha)
   have rU:t⊆Delta:=by
    intro a ha
    have mM:=ht ha
    rw[Finset.mem_insert] at mM
    exact mM.resolve_left (fun h↦Df (h▸ha))
   let z:=(∑ a∈t,a)- ∑ a∈u.erase psi,a
   have hz:z∈Delta.addSpan:=by
    exact Finset.sum_sub_sum_mem_addSpan rU HN
   let s:=-((∑ a∈t,a)- ∑ a∈u,a)
   have hs:s∈S:=hS _ Dd
   refine ⟨z,hz,s,hs,?_⟩
   dsimp[z,s]
   rw[←Finset.sum_erase_add _ _ EB]
   abel
private def fq (t u:Finset (AddChar G ℂ)):AddChar G ℂ :=
 (∑ psi∈u,psi)- ∑ psi∈t \ u,psi
private def ek (v:AddChar G ℂ→ℂ)
  (t u:Finset (AddChar G ℂ)):ℂ :=
 ((∏ psi∈u,v psi)* ∏ psi∈t \ u,conj (v psi)) /
  (2:ℂ)^t.card
omit [Fintype G] in
private lemma oa [Finite G]
  (Delta:Finset (AddChar G ℂ)) (v:AddChar G ℂ→ℂ) (x:G) :
  ∏ psi∈Delta,((1+(v psi*psi x).re:ℝ):ℂ) =
   ∑ t∈Delta.powerset,∑ u∈t.powerset,
    ek v t u*fq t u x:=by
 let:=Fintype.ofFinite G
 calc
  ∏ psi∈Delta,((1+(v psi*psi x).re:ℝ):ℂ) =
    ∏ psi∈Delta,
     (((v psi*psi x)+conj (v psi*psi x))/2+1):=by
   apply Finset.prod_congr rfl
   intro psi cT
   rw[add_comm,←Complex.re_eq_add_conj]
   push_cast
   rfl
  _= ∑ t∈Delta.powerset,
    ∏ psi∈t,((v psi*psi x)+conj (v psi*psi x))/2:=by
   rw[Finset.prod_add]
   simp
  _= ∑ t∈Delta.powerset,∑ u∈t.powerset,
    ek v t u*fq t u x:=by
   apply Finset.sum_congr rfl
   intro t ht
   rw[Finset.prod_div_distrib]
   rw[Finset.prod_add]
   rw[Finset.sum_div]
   apply Finset.sum_congr rfl
   intro u hu
   rw[ek,fq]
   simp only[AddChar.sum_apply,AddChar.sub_apply,
    AddChar.map_neg_eq_conj]
   simp only[Finset.prod_const]
   simp_rw[map_mul,Finset.prod_mul_distrib]
   rw[map_prod]
   ring
private lemma nP
  (w:G→ℝ) (Delta:Finset (AddChar G ℂ))
  (v:AddChar G ℂ→ℂ) :
  ((∑ x:G,w x *
    ∏ psi∈Delta,(1+(v psi*psi x).re)):ℂ) =
   ∑ t∈Delta.powerset,∑ u∈t.powerset,
    ek v t u *
     BekerAnalytic.cG w (fq t u):=by
 simp_rw[Complex.ofReal_prod]
 simp_rw[oa]
 simp_rw[Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro t ht
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro u hu
 rw[BekerAnalytic.cG,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro x hx
 ring
omit [Fintype G] in
private lemma sY
  {S Delta t u:Finset (AddChar G ℂ)}
  (dQ:cy S Delta)
  (ht:t⊆Delta) (JJ:t.Nonempty) (hu:u⊆t) :
  fq t u∉S:=by
 apply dQ u (t \ u)
 ·exact hu.trans ht
 ·exact Finset.sdiff_subset.trans ht
 ·rw[Finset.disjoint_left]
  intro psi Lv JK
  exact(Finset.mem_sdiff.mp JK).2 Lv
 ·simpa[Finset.union_sdiff_of_subset hu] using JJ
omit [Fintype G] in
private lemma rC
  {v:AddChar G ℂ→ℂ} {t u:Finset (AddChar G ℂ)}
  (hu:u⊆t) (hv: ∀ psi∈t,‖v psi‖ ≤1) :
  ‖ek v t u‖ ≤((2:ℝ)^t.card)⁻¹ :=by
 have OF: ‖∏ psi∈u,v psi‖ ≤1:=by
  rw[norm_prod]
  exact Finset.prod_le_one₀ (fun psi cT↦norm_nonneg _)
   (fun psi cT↦hv psi (hu cT))
 have Nb: ‖∏ psi∈t \ u,conj (v psi)‖ ≤1:=by
  rw[norm_prod]
  exact Finset.prod_le_one₀ (fun psi cT↦norm_nonneg _)
   (fun psi cT↦by
    rw[RCLike.norm_conj]
    exact hv psi (Finset.sdiff_subset cT))
 have kD :
   ‖(∏ psi∈u,v psi)* ∏ psi∈t \ u,conj (v psi)‖ ≤1:=by
  rw[norm_mul]
  calc
   _≤1*1:=mul_le_mul OF Nb (norm_nonneg _) (by norm_num)
   _=1:=by norm_num
 rw[ek,norm_div]
 calc
  _≤1/ ‖(2:ℂ)^t.card‖ :=
   div_le_div_of_nonneg_right kD (norm_nonneg _)
  _=((2:ℝ)^t.card)⁻¹ :=by
   rw[norm_pow]
   norm_num
lemma cy.ob
  {S Delta:Finset (AddChar G ℂ)} {w:G→ℝ} {q:ℝ}
  (dQ:cy S Delta)
  (_hw0: ∀ x,0≤w x) (AK: ∑ x:G,w x=1)
  (x1:0≤q)
  (hq: ∀ psi,psi∉S→ ‖BekerAnalytic.cG w psi‖ ≤q)
  (v:AddChar G ℂ→ℂ) (hv: ∀ psi∈Delta,‖v psi‖ ≤1) :
  ∑ x:G,w x* ∏ psi∈Delta,(1+(v psi*psi x).re) ≤
   1+q*(2:ℝ)^Delta.card:=by
 classical
 let F:Finset (AddChar G ℂ)→ℂ:=fun t ↦
  ∑ u∈t.powerset,ek v t u *
   BekerAnalytic.cG w (fq t u)
 let E:ℂ:= ∑ t∈Delta.powerset.erase ∅,F t
 have ss:(∅:Finset (AddChar G ℂ))∈Delta.powerset:=by simp
 have Nc: ∑ x:G,(w x:ℂ)=1:=by exact_mod_cast AK
 have HO:F ∅=1:=by
  simp[F,ek,fq,BekerAnalytic.cG,Nc]
 have l5 :
   ((∑ x:G,w x *
     ∏ psi∈Delta,(1+(v psi*psi x).re)):ℂ)=1+E:=by
  rw[nP]
  rw[←Finset.sum_erase_add _ _ ss]
  simp only[HO,E,F]
  ring
 have oG (t:Finset (AddChar G ℂ))
   (ht:t∈Delta.powerset.erase ∅): ‖F t‖ ≤q:=by
  have rU:t⊆Delta:=Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)
  have JJ:t.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht)
  calc
   ‖F t‖ ≤ ∑ u∈t.powerset,
     ‖ek v t u *
      BekerAnalytic.cG w (fq t u)‖ :=by
    exact norm_sum_le _ _
   _≤ ∑ _u∈t.powerset,((2:ℝ)^t.card)⁻¹ *q:=by
    apply Finset.sum_le_sum
    intro u hu
    rw[norm_mul]
    apply mul_le_mul
    ·exact rC (Finset.mem_powerset.mp hu)
      (fun psi cT↦hv psi (rU cT))
    ·exact hq _ (sY dQ rU JJ
      (Finset.mem_powerset.mp hu))
    ·exact norm_nonneg _
    ·exact inv_nonneg.mpr (pow_nonneg (by norm_num) _)
   _=q:=by
    rw[Finset.sum_const,Finset.card_powerset]
    simp
 have JL: ‖E‖ ≤q*(2:ℝ)^Delta.card:=by
  calc
   ‖E‖ ≤ ∑ t∈Delta.powerset.erase ∅,‖F t‖ :=norm_sum_le _ _
   _≤ ∑ _t∈Delta.powerset.erase ∅,q:=by
    exact Finset.sum_le_sum fun t ht↦oG t ht
   _≤ ∑ _t∈Delta.powerset,q:=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
     (fun _ _ _↦x1)
   _=q*(2:ℝ)^Delta.card:=by
    simp
    ring
 let R:ℝ :=
  ∑ x:G,w x* ∏ psi∈Delta,(1+(v psi*psi x).re)
 have Lw:(R:ℂ)=1+E:=by
  calc
   (R:ℂ)= ∑ x:G,(w x:ℂ) *
     (↑(∏ psi∈Delta,(1+(v psi*psi x).re)):ℂ):=by
    dsimp[R]
    push_cast
    rfl
   _=1+E:=l5
 have JM:R=1+E.re:=by
  have:=congrArg Complex.re Lw
  simpa using this
 change R≤1+q*(2:ℝ)^Delta.card
 calc
  R=1+E.re:=JM
  _≤1+ ‖E‖ :=add_le_add (le_refl 1) (Complex.re_le_norm E)
  _≤1+q*(2:ℝ)^Delta.card:=add_le_add (le_refl 1) JL
lemma cy.t8
  {S Delta:Finset (AddChar G ℂ)} {w:G→ℝ} {q:ℝ} {k:ℕ}
  (dQ:cy S Delta)
  (vm: ∀ x,0≤w x) (AK: ∑ x:G,w x=1)
  (x1:0≤q)
  (hq: ∀ psi,psi∉S→ ‖BekerAnalytic.cG w psi‖ ≤q)
  (ch:Delta.card≤k) (OG:q*(2:ℝ)^k≤1) :
  eV w 1 Delta:=by
 intro v hv
 have HP:2^Delta.card≤2^k :=
  Nat.pow_le_pow_right (by norm_num) ch
 have hpow:(2:ℝ)^Delta.card≤(2:ℝ)^k:=by
  exact_mod_cast HP
 have uU:q*(2:ℝ)^Delta.card≤1 :=
  (mul_le_mul_of_nonneg_left hpow x1).trans OG
 calc
  ∑ x:G,w x* ∏ psi∈Delta,(1+(v psi*psi x).re) ≤
    1+q*(2:ℝ)^Delta.card :=
   dQ.ob vm AK x1 hq v hv
  _≤2:=by linarith
  _≤exp 1:=Real.exp_one_gt_two.le
lemma cy.k0
  {S Delta:Finset (AddChar G ℂ)} {w:G→ℝ} {q:ℝ} {k:ℕ}
  (dQ:cy S Delta)
  (vm: ∀ x,0≤w x) (AK: ∑ x:G,w x=1)
  (x1:0≤q)
  (hq: ∀ psi,psi∉S→ ‖BekerAnalytic.cG w psi‖ ≤q)
  (ch:Delta.card≤k) (Dg:q≤(1/4:ℝ)^k) :
  eV w 1 Delta:=by
 apply dQ.t8 vm AK x1 hq ch
 calc
  q*(2:ℝ)^k≤(1/4:ℝ)^k*(2:ℝ)^k :=
   mul_le_mul_of_nonneg_right Dg (pow_nonneg (by norm_num) _)
  _=(1/2:ℝ)^k:=by rw[←mul_pow]; congr 1; norm_num
  _≤1:=pow_le_one₀ (by norm_num) (by norm_num)
lemma ng (A:Finset G) :
  (0:AddChar G ℂ)∈BekerAnalytic.c5.cj A (1/2:ℝ):=by
 rw[BekerAnalytic.c5.gm]
 simp[BekerAnalytic.c5.c6]
 have ch:(0:ℝ)≤A.card:=by exact_mod_cast Nat.zero_le A.card
 nlinarith
lemma ks {A:Finset G} {eta:ℝ}
  {psi:AddChar G ℂ}
  (cT:psi∈BekerAnalytic.c5.cj A eta) :
  -psi∈BekerAnalytic.c5.cj A eta:=by
 rw[BekerAnalytic.c5.gm] at cT ⊢
 have hsum:BekerAnalytic.c5.c6 A (-psi) =
   conj (BekerAnalytic.c5.c6 A psi):=by
  unfold BekerAnalytic.c5.c6
  rw[map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw[AddChar.neg_apply,AddChar.map_neg_eq_conj]
 rw[hsum,RCLike.norm_conj]
 exact cT
end BekerAnalytic.LocalSpectrum
end
end
section
open Finset
open scoped BigOperators
namespace BekerAnalytic.jM
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] in
lemma f2
  {B X:Finset G} (t9:X⊆B) {w:G→ℝ} {c:ℝ}
  (hw: ∀ x∈B,w x=c) :
  ∑ x:G,bs X x*w x=c*X.card:=by
 classical
 calc
  ∑ x:G,bs X x*w x= ∑ x∈X,c:=by
   rw[←Finset.sum_subset (s₁:=X) (s₂:=Finset.univ)]
   ·apply Finset.sum_congr rfl
    intro x hx
    simp[bs,hx,hw x (t9 hx)]
   ·simp
   ·intro x MC G9
    simp[bs,G9]
  _=c*X.card:=by simp[mul_comm]
lemma jg
  {B X:Finset G} (t9:X⊆B) {w:G→ℝ} {c:ℝ}
  (hw: ∀ x∈B,w x=c) (psi:AddChar G ℂ) :
  ∑ x:G,((bs X x*w x:ℝ):ℂ)*psi x =
   (c:ℂ)*c5.c6 X psi:=by
 classical
 calc
  ∑ x:G,((bs X x*w x:ℝ):ℂ)*psi x =
    ∑ x∈X,(c:ℂ)*psi x:=by
   rw[←Finset.sum_subset (s₁:=X) (s₂:=Finset.univ)]
   ·apply Finset.sum_congr rfl
    intro x hx
    simp[bs,hx,hw x (t9 hx)]
   ·simp
   ·intro x MC G9
    simp[bs,G9]
  _=(c:ℂ)*c5.c6 X psi:=by
   rw[c5.c6,Finset.mul_sum]
lemma kk
  {B X:Finset G} (t9:X⊆B) {w:G→ℝ} {c:ℝ}
  (hw: ∀ x∈B,w x=c) (hc:0<c)
  (eta:ℝ) (psi:AddChar G ℂ) :
  psi∈LocalSpectrum.fO w (bs X) eta ↔
   psi∈c5.cj X eta:=by
 classical
 rw[LocalSpectrum.lN,c5.gm]
 rw[f2 t9 hw]
 rw[jg t9 hw]
 rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
 constructor
 ·intro h
  have hh:c*(eta*(X.card:ℝ)) ≤
    c* ‖c5.c6 X psi‖ :=by
   calc
    c*(eta*(X.card:ℝ))=eta*(c*(X.card:ℝ)):=by ring
    _≤c* ‖c5.c6 X psi‖ :=h
  nlinarith
 ·intro h
  calc
   eta*(c*(X.card:ℝ))=c*(eta*(X.card:ℝ)):=by ring
   _≤c* ‖c5.c6 X psi‖ :=
    mul_le_mul_of_nonneg_left h hc.le
end BekerAnalytic.jM
end
section
noncomputable section
open Finset Function Real
open scoped BigOperators ComplexConjugate NNReal
namespace BekerAnalytic.LocalSpectrum
variable {G:Type*} [Fintype G] [AddCommGroup G]
omit [AddCommGroup G] in
lemma j4
  (w:G→ℝ) (hw: ∀ x,0≤w x) (AL: ∑ x:G,w x=1)
  (f:G→ℝ) :
  exp (∑ x:G,w x*f x)≤ ∑ x:G,w x*exp (f x):=by
 have h:=convexOn_exp.map_sum_le (t:=(Finset.univ:Finset G))
  (p:=f) (fun x _↦hw x) (by simpa using AL)
  (fun x _↦Set.mem_univ (f x))
 simpa using h
lemma sZ
  (setMass:G→ℝ) (K:ℝ) (Delta:Finset (AddChar G ℂ))
  (AM: ∀ x,0≤ setMass x)
  (dQ:eV setMass K Delta)
  (c:AddChar G ℂ→ℂ) :
  ∑ x:G,setMass x*exp ((∑ psi∈Delta,c psi*psi x).re) ≤
   exp (K+(∑ psi∈Delta,‖c psi‖ ^2)/2):=by
 have l5 (z:ℂ) :
   exp z.re≤cosh ‖z‖ +(z/ ‖z‖).re*sinh ‖z‖ :=by
  calc
   _=exp ((z/ ‖z‖).re* ‖z‖):=by
    obtain rfl | hz:=eq_or_ne z 0<;>simp[*]
   _≤_:=exp_mul_le_cosh_add_mul_sinh
    (by simpa using z.abs_re_div_norm_le_one) _
 choose u hu OH using fun psi↦Complex.exists_norm_mul_eq_self (c psi)
 have Jv (psi:AddChar G ℂ):u psi≠0:=fun h↦by
  simpa[h] using hu psi
 have gX (x:G) :
   exp ((∑ psi∈Delta,c psi*psi x).re) ≤
    ∏ psi∈Delta,
     (cosh ‖c psi‖ +(u psi*sinh ‖c psi‖ *psi x).re):=by
  calc
   exp ((∑ psi∈Delta,c psi*psi x).re) =
     ∏ psi∈Delta,exp ((c psi*psi x).re):=by
      simp_rw[←exp_sum,←Complex.re_sum]
   _≤ ∏ psi∈Delta,
     (cosh ‖c psi*psi x‖ +
      ((c psi*psi x)/ ‖c psi*psi x‖).re *
       sinh ‖c psi*psi x‖):=by
    gcongr with psi cT
    exact l5 _
   _= ∏ psi∈Delta,
     (cosh ‖c psi‖ +
      (u psi*(c psi*psi x)/(u psi* ↑‖c psi‖)).re *
       sinh ‖c psi‖):=by
    apply prod_congr rfl
    intro psi cT
    rw[norm_mul,AddChar.norm_apply,mul_one,
     mul_div_mul_left _ _ (Jv psi)]
   _= ∏ psi∈Delta,
     (cosh ‖c psi‖ +(u psi*sinh ‖c psi‖ *psi x).re):=by
    apply prod_congr rfl
    intro psi cT
    obtain hc | hc:=eq_or_ne (c psi) 0
    ·simp[hc]
    simp only[OH,mul_left_comm (u psi),mul_div_cancel_left₀ _ hc,
     ←Complex.re_mul_ofReal,mul_right_comm]
 let q:AddChar G ℂ→ℝ:=fun psi↦sinh ‖c psi‖ /cosh ‖c psi‖
 let v:AddChar G ℂ→ℂ:=fun psi↦(q psi:ℂ)*u psi
 have n6 (x:G) :
   (∏ psi∈Delta,
     (cosh ‖c psi‖ +(u psi*sinh ‖c psi‖ *psi x).re)) =
    (∏ psi∈Delta,cosh ‖c psi‖) *
     (∏ psi∈Delta,
      (1+(v psi*psi x).re)):=by
  rw[←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro psi cT
  have Px:cosh ‖c psi‖ ≠0:=ne_of_gt (cosh_pos _)
  have F8 :
    (u psi*(sinh ‖c psi‖ :ℂ)*psi x).re =
     sinh ‖c psi‖ *(u psi*psi x).re:=by
   rw[show u psi*(sinh ‖c psi‖ :ℂ)*psi x =
     (sinh ‖c psi‖ :ℂ)*(u psi*psi x) by ring]
   exact Complex.re_ofReal_mul _ _
  have Lx:(v psi*psi x).re=q psi*(u psi*psi x).re:=by
   rw[show v psi*psi x=(q psi:ℂ)*(u psi*psi x) by
    simp[v]; ring]
   exact Complex.re_ofReal_mul _ _
  rw[F8,Lx]
  dsimp[q]
  field_simp
 calc
  ∑ x:G,setMass x*exp ((∑ psi∈Delta,c psi*psi x).re) ≤
    ∑ x:G,setMass x* ∏ psi∈Delta,
     (cosh ‖c psi‖ +(u psi*sinh ‖c psi‖ *psi x).re):=by
   apply sum_le_sum
   intro x hx
   exact mul_le_mul_of_nonneg_left (gX x) (AM x)
  _=(∏ psi∈Delta,cosh ‖c psi‖) *
    (∑ x:G,setMass x *
     ∏ psi∈Delta,
      (1+(v psi*psi x).re)):=by
   rw[Finset.mul_sum]
   apply sum_congr rfl
   intro x hx
   rw[n6]
   ring
  _≤(∏ psi∈Delta,cosh ‖c psi‖)*exp K:=by
   gcongr
   apply dQ v
   intro psi cT
   have hq: |q psi| ≤1:=by
    simpa[q,Real.tanh_eq_sinh_div_cosh] using(Real.abs_tanh_lt_one ‖c psi‖).le
   simpa[v,norm_mul,hu psi,Complex.norm_real,Real.norm_eq_abs] using hq
  _≤exp ((∑ psi∈Delta,‖c psi‖ ^2)/2)*exp K:=by
   apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
   calc
    ∏ psi∈Delta,cosh ‖c psi‖ ≤
      ∏ psi∈Delta,exp (‖c psi‖ ^2/2):=by
     gcongr with psi cT
     exact cosh_le_exp_half_sq _
    _=exp ((∑ psi∈Delta,‖c psi‖ ^2)/2):=by
     simp_rw[←exp_sum,←sum_div]
  _=exp (K+(∑ psi∈Delta,‖c psi‖ ^2)/2):=by
   rw[←exp_add]
   congr 1
   ring
lemma iQ
  (setMass f:G→ℝ) (K eta:ℝ) (Delta:Finset (AddChar G ℂ))
  (AM: ∀ x,0≤ setMass x) (OI: ∀ x,0≤f x)
  (Jd: ∀ x,f x≤1)
  (fC:0<eta)
  (dQ:eV setMass K Delta)
  (l0:Delta⊆fO setMass f eta)
  (ft:0< ∑ x:G,f x*setMass x) :
  (Delta.card:ℝ) ≤
   2*(K+log ((∑ x:G,f x*setMass x)⁻¹))/eta^2:=by
 let a:ℝ:= ∑ x:G,f x*setMass x
 have ha:0<a:=by simpa[a] using ft
 let spec:AddChar G ℂ→ℂ:=fun psi ↦
  ∑ x:G,(f x*setMass x:ℝ)*psi x
 choose u hu JN using fun psi:AddChar G ℂ ↦
  Complex.exists_norm_eq_mul_self (spec psi)
 let c:AddChar G ℂ→ℂ:=fun psi↦(eta:ℂ)*u psi
 let P:G→ℝ:=fun x↦(∑ psi∈Delta,c psi*psi x).re
 have HQ (psi:AddChar G ℂ): ‖c psi‖ ^2=eta^2:=by
  simp[c,hu,abs_of_pos fC]
 have Ly: ∑ psi∈Delta,‖c psi‖ ^2=eta^2*Delta.card:=by
  simp_rw[HQ]
  simp
  ring
 have F9 :
   ∑ x:G,((f x*setMass x:ℝ):ℂ) *
     (∑ psi∈Delta,c psi*psi x) =
    (eta:ℂ)* ∑ psi∈Delta,(‖spec psi‖ :ℂ):=by
  calc
   ∑ x:G,((f x*setMass x:ℝ):ℂ) *
     (∑ psi∈Delta,c psi*psi x) =
     ∑ psi∈Delta,
      c psi* ∑ x:G,((f x*setMass x:ℝ):ℂ)*psi x:=by
    simp_rw[Finset.mul_sum]
    rw[Finset.sum_comm]
    apply sum_congr rfl
    intro psi cT
    apply sum_congr rfl
    intro x hx
    ring
   _= ∑ psi∈Delta,(eta:ℂ)*(‖spec psi‖ :ℂ):=by
    apply sum_congr rfl
    intro psi cT
    dsimp[c,spec]
    rw[mul_assoc,←JN]
   _=(eta:ℂ)* ∑ psi∈Delta,(‖spec psi‖ :ℂ):=by
    rw[Finset.mul_sum]
 have JO :
   ∑ x:G,f x*setMass x*P x =
    eta* ∑ psi∈Delta,‖spec psi‖ :=by
  have JM:=congrArg Complex.re F9
  calc
   ∑ x:G,f x*setMass x*P x =
     (∑ x:G,((f x*setMass x:ℝ):ℂ) *
      (∑ psi∈Delta,c psi*psi x)).re:=by
    simp[P,Complex.re_sum,Complex.mul_re]
   _=((eta:ℂ) *
     ∑ psi∈Delta,(‖spec psi‖ :ℂ)).re:=JM
   _=eta* ∑ psi∈Delta,‖spec psi‖ :=by simp
 have BN :
   eta^2*a*Delta.card≤ ∑ x:G,f x*setMass x*P x:=by
  rw[JO]
  calc
   eta^2*a*(Delta.card:ℝ) =
     ∑ psi∈Delta,eta*(eta*a):=by
    simp
    ring
   _≤ ∑ psi∈Delta,eta* ‖spec psi‖ :=by
    gcongr with psi cT
    have hs:=lN.mp (l0 cT)
    simpa[a,spec] using hs
   _=eta* ∑ psi∈Delta,‖spec psi‖ :=by
    rw[Finset.mul_sum]
 let w:G→ℝ:=fun x↦f x*setMass x/a
 have vm: ∀ x,0≤w x:=by
  intro x
  exact div_nonneg (mul_nonneg (OI x) (AM x)) ha.le
 have AL: ∑ x:G,w x=1:=by
  dsimp[w]
  rw[←Finset.sum_div]
  dsimp[a]
  exact div_self ha.ne'
 have HR:eta^2*Delta.card≤ ∑ x:G,w x*P x:=by
  calc
   eta^2*(Delta.card:ℝ) ≤
     (∑ x:G,f x*setMass x*P x)/a:=by
    rw[le_div_iff₀ ha]
    calc
     eta^2*(Delta.card:ℝ)*a =
       eta^2*a*(Delta.card:ℝ):=by ring
     _≤_:=BN
   _= ∑ x:G,w x*P x:=by
    dsimp[w]
    rw[Finset.sum_div]
    apply sum_congr rfl
    intro x hx
    ring
 have HS :
   exp (eta^2*Delta.card) ≤
    ∑ x:G,w x*exp (P x):=by
  calc
   exp (eta^2*Delta.card)≤exp (∑ x:G,w x*P x):=by
    exact Real.exp_le_exp.mpr HR
   _≤_:=j4 w vm AL P
 have AN :
   ∑ x:G,w x*exp (P x) ≤
    a⁻¹ * ∑ x:G,setMass x*exp (P x):=by
  dsimp[w]
  rw[Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  rw[div_eq_inv_mul]
  calc
   a⁻¹ *(f x*setMass x)*exp (P x) ≤
     a⁻¹ *(1*setMass x)*exp (P x):=by
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
    exact mul_le_mul_of_nonneg_right (Jd x) (AM x)
   _=a⁻¹ *(setMass x*exp (P x)):=by ring
 have JP :
   ∑ x:G,setMass x*exp (P x) ≤
    exp (K+eta^2*Delta.card/2):=by
  have hr:=sZ setMass K Delta AM dQ c
  simpa[P,Ly] using hr
 have ua :
   exp (eta^2*Delta.card) ≤
    a⁻¹ *exp (K+eta^2*Delta.card/2) :=
  HS.trans (AN.trans
   (mul_le_mul_of_nonneg_left JP (inv_nonneg.mpr ha.le)))
 have hmul :
   a*exp (eta^2*Delta.card) ≤
    exp (K+eta^2*Delta.card/2):=by
  calc
   a*exp (eta^2*Delta.card) ≤
     a*(a⁻¹ *exp (K+eta^2*Delta.card/2)):=by
    gcongr
   _=exp (K+eta^2*Delta.card/2):=by
    field_simp
 have Cc :
   log a+eta^2*Delta.card ≤
    K+eta^2*Delta.card/2:=by
  rw[←exp_log ha,←exp_add] at hmul
  exact Real.exp_le_exp.mp hmul
 have HT:0<eta^2:=sq_pos_of_pos fC
 rw[le_div_iff₀ HT]
 rw[log_inv]
 nlinarith
lemma jV
  (B X:Finset G) (t9:X⊆B) (hX:X.Nonempty)
  (w:G→ℝ) (c R eta:ℝ)
  (vm: ∀ x,0≤w x) (hw: ∀ x∈B,w x=c)
  (hc:0<c) (hR:(c*X.card)⁻¹ ≤R)
  (fC:0<eta) (Delta:Finset (AddChar G ℂ))
  (dQ:eV w 1 Delta)
  (l0:Delta⊆c5.cj X eta) :
  (Delta.card:ℝ)≤2*(1+log R)/eta^2:=by
 classical
 have AO :
   ∑ x:G,bs X x*w x=c*X.card :=
  jM.f2 t9 hw
 have ft:0< ∑ x:G,bs X x*w x:=by
  rw[AO]
  have Ew:(0:ℝ)<X.card:=by exact_mod_cast hX.card_pos
  positivity
 have Lz:Delta ⊆
   fO w (bs X) eta:=by
  intro psi cT
  exact(jM.kk
   t9 hw hc eta psi).2 (l0 cT)
 have oM:=iQ
  w (bs X) 1 eta Delta vm
  (by intro x; unfold bs; split<;>norm_num)
  (by intro x; unfold bs; split<;>norm_num)
  fC dQ Lz ft
 have Ga :
   ((∑ x:G,bs X x*w x)⁻¹)≤R:=by
  simpa[AO] using hR
 have eu :
   log ((∑ x:G,bs X x*w x)⁻¹)≤log R :=
  Real.log_le_log (inv_pos.mpr ft) Ga
 calc
  (Delta.card:ℝ) ≤
    2*(1+log ((∑ x:G,bs X x*w x)⁻¹)) /
     eta^2:=by simpa using oM
  _≤2*(1+log R)/eta^2:=by
   gcongr
omit [Fintype G] in
lemma oc [Finite G]
  (S T:Finset (AddChar G ℂ)) (hzero:0∈S)
  (eY: ∀ s∈S,-s∈S) (D:ℝ) (k:ℕ)
  (JQ:D<k)
  (oM: ∀ Gamma,Gamma⊆T→cy S Gamma →
   Gamma.card≤k→(Gamma.card:ℝ)≤D) :
  ∃ Delta:Finset (AddChar G ℂ),
   Delta⊆T∧(Delta.card:ℝ)≤D ∧
    ∀ psi∈T,∃ z∈Delta.addSpan,∃ s∈S,psi=z+s:=by
 let:=Fintype.ofFinite G
 classical
 obtain ⟨Delta,ub,zm,j5⟩ :=
  nO S T hzero eY
 have fH:Delta.card≤k:=by
  by_contra hnot
  have HU:k≤Delta.card:=Nat.le_of_not_ge hnot
  obtain ⟨Gamma,w5,rD⟩ :=
   Finset.exists_subset_card_eq HU
  have zn:= oM Gamma (w5.trans ub)
   (zm.mono w5) (by simp[rD])
  rw[rD] at zn
  exact(not_le_of_gt JQ) zn
 exact ⟨Delta,ub,oM Delta ub zm fH,j5⟩
def bf (B:aj G) (X:Finset G) (eta:ℝ):ℝ :=
 2*(1+log (2*(B.carrier.card:ℝ)/X.card))/eta^2
def dg (B:aj G) (X:Finset G) (eta:ℝ):ℕ :=
 ⌈bf B X eta⌉₊+1
def cJ (B:aj G) (X:Finset G)
  (eta:ℝ):NNReal :=
 (100*((max B.rank 1:ℕ):NNReal) *
  (((2*dg B X eta+1:ℕ):NNReal)))⁻¹
lemma mV
  (B:aj G) (rE:B.a1)
  (X:Finset G) (hX:X.Nonempty) (t9:X⊆B.carrier)
  (eta:ℝ) (fC:0<eta) :
  ∃ a8:NNReal,∃ C:aj G,
   ∃ Delta:Finset (AddChar G ℂ),
    1/2≤a8∧a8≤1 ∧
    C=B.ai (a8*cJ B X eta) ∧
    C.a1 ∧
    (Delta.card:ℝ)≤bf B X eta ∧
    Delta⊆c5.cj X eta ∧
    ∀ psi∈c5.cj X eta,
     ∃ z∈Delta.addSpan,
      ∃ s∈c5.cj C.carrier (1/2),psi=z+s:=by
 classical
 let D:ℝ:=bf B X eta
 let k:ℕ:=dg B X eta
 let d:ℕ:=max B.rank 1
 let a:NNReal:=cJ B X eta
 obtain ⟨a8,gI,lf,xt⟩ :=
  (B.ai a).eP
 let tau:NNReal:=a8*a
 let C:aj G:=B.ai tau
 have ta:C.a1:=by
  simpa[C,tau] using xt
 have hd:0<d:=by simp[d]
 have hk:0<k:=by simp[k,dg]
 have ha:a =
   (100*(d:NNReal)*(((2*k+1:ℕ):NNReal)))⁻¹ :=by
  simp[a,cJ,d,k]
 have dV:(((2*k:ℕ):NNReal)*tau) ≤
   1/(100*(d:NNReal)):=by
  have LA:(0:NNReal)<(((2*k+1:ℕ):NNReal)):=by positivity
  have N0:(0:NNReal)<100*(d:NNReal):=by positivity
  calc
   (((2*k:ℕ):NNReal)*tau) =
     ((2*k:ℕ):NNReal)*(a8*a):=rfl
   _≤((2*k:ℕ):NNReal)*(1*a):=by gcongr
   _=(((2*k:ℕ):NNReal) /
     (((2*k+1:ℕ):NNReal))) /
      (100*(d:NNReal)):=by rw[ha]; field_simp
   _≤1/(100*(d:NNReal)):=by
    gcongr
    exact(div_le_one LA).2 (by
     exact_mod_cast Nat.le_add_right (2*k) 1)
 let T:Finset (AddChar G ℂ):=c5.cj X eta
 let S:Finset (AddChar G ℂ) :=
  c5.cj C.carrier (1/2)
 let w:G→ℝ:=BekerAnalytic.ed B tau (2*k)
 let outer:Finset G :=
  (B.ai (1+(((2*k:ℕ):NNReal)*tau))).carrier
 let c:ℝ:=(outer.card:ℝ)⁻¹
 let R:ℝ:=2*(B.carrier.card:ℝ)/X.card
 have vm: ∀ x,0≤w x:=by
  intro x
  exact BekerAnalytic.qw B tau (2*k) x
 have AK: ∑ x:G,w x=1:=by
  exact BekerAnalytic.sm B tau (2*k)
 have HV: ∀ x∈B.carrier,w x=c:=by
  intro x hx
  simpa[w,c,outer] using
   (BekerAnalytic.nc B tau (2*k) hx)
 have Dh:outer.card≤2*B.carrier.card:=by
  simpa[outer,d] using
   (BekerAnalytic.oJ rE (2*k) dV)
 have EC:0<outer.card:=by
  exact outer.card_pos.mpr (by
   simpa[outer] using
    (B.ai (1+(((2*k:ℕ):NNReal)*tau))).aE)
 have hc:0<c:=by
  dsimp[c]
  positivity
 have hR:(c*X.card)⁻¹ ≤R:=by
  have hOr:(0:ℝ)<outer.card:=by exact_mod_cast EC
  have OJ:(0:ℝ)<X.card:=by exact_mod_cast hX.card_pos
  have Nd:(outer.card:ℝ)≤2*B.carrier.card:=by
   exact_mod_cast Dh
  calc
   (c*(X.card:ℝ))⁻¹ =(outer.card:ℝ)/X.card:=by
    dsimp[c]
    field_simp
   _≤(2*B.carrier.card:ℝ)/X.card :=
    (div_le_div_iff_of_pos_right OJ).2 Nd
   _=R:=by simp[R]
 have hzero:(0:AddChar G ℂ)∈S:=by
  exact ng C.carrier
 have eY: ∀ s∈S,-s∈S:=by
  intro s hs
  exact ks hs
 have JQ:D<(k:ℝ):=by
  calc
   D≤(⌈D⌉₊:ℝ):=Nat.le_ceil D
   _<((⌈D⌉₊+1:ℕ):ℝ):=by
    exact_mod_cast Nat.lt_succ_self ⌈D⌉₊
   _=(k:ℝ):=by simp[k,dg,D]
 have oM: ∀ Gamma,Gamma⊆T→cy S Gamma →
   Gamma.card≤k→(Gamma.card:ℝ)≤D:=by
  intro Gamma HW ED rD
  have hq: ∀ psi,psi∉S →
    ‖BekerAnalytic.cG w psi‖ ≤(1/2:ℝ)^(2*k):=by
   intro psi cT
   calc
    ‖BekerAnalytic.cG w psi‖ ≤
      ‖BekerAnalytic.cG
       (af (B.ai tau).carrier) psi‖ ^(2*k):=by
     exact BekerAnalytic.lu
      B tau (2*k) psi
    _≤(1/2:ℝ)^(2*k):=by
     gcongr
     exact(BekerAnalytic.fy
      (B.ai tau) psi (by simpa[S,C] using cT)).le
  have qv:eV w 1 Gamma:=by
   apply ED.k0
    vm AK (by positivity) hq rD
   rw[pow_mul]
   norm_num
  have ch:=jV
   B.carrier X t9 hX w c R eta vm HV hc hR fC Gamma
    qv (by simpa[T] using HW)
  simpa[D,bf,R] using ch
 obtain ⟨Delta,ub,fH,j5⟩ :=
  oc S T hzero eY D k JQ oM
 refine ⟨a8,C,Delta,gI,lf,?_,ta,?_,?_,?_⟩
 ·simp[C,tau,a]
 ·simpa[D] using fH
 ·simpa[T] using ub
 ·simpa[T,S] using j5
end BekerAnalytic.LocalSpectrum
end
end
section
open Finset Function Real
open scoped BigOperators NNReal
namespace BekerAnalytic.SpectrumBohr
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def aP (psi:AddChar G ℂ):AddCharacter G:=by
 let e:=AddCircle.homeomorphCircle (by norm_num:(1:ℝ)≠0)
 exact
   { toFun:=fun x↦e.symm ((AddChar.circleEquivComplex.symm psi) x)
     map_zero':=by
       apply e.injective
       simp[e,AddCircle.homeomorphCircle_apply]
     map_add':=by
       intro x y
       apply e.injective
       rw[e.apply_symm_apply]
       rw[show e (e.symm ((AddChar.circleEquivComplex.symm psi) x) +
             e.symm ((AddChar.circleEquivComplex.symm psi) y)) =
           AddCircle.toCircle (e.symm ((AddChar.circleEquivComplex.symm psi) x) +
             e.symm ((AddChar.circleEquivComplex.symm psi) y)) by
             exact AddCircle.homeomorphCircle_apply _ _]
       rw[AddCircle.toCircle_add]
       rw[←AddCircle.homeomorphCircle_apply (by norm_num:(1:ℝ)≠0),
         e.apply_symm_apply]
       rw[←AddCircle.homeomorphCircle_apply (by norm_num:(1:ℝ)≠0),
         e.apply_symm_apply]
       exact AddChar.map_add_eq_mul _ _ _ }
omit [DecidableEq G] in
lemma qy (psi:AddChar G ℂ) (x:G) :
  AddCircle.toCircle (aP psi x) =
   (AddChar.circleEquivComplex.symm psi) x:=by
 rw[←AddCircle.homeomorphCircle_apply (by norm_num:(1:ℝ)≠0)]
 simp[aP]
omit [DecidableEq G] in
lemma eE (psi:AddChar G ℂ) (x:G) :
  (AddCircle.toCircle (aP psi x):ℂ)=psi x:=by
 classical
 rw[qy]
 exact DFunLike.congr_fun (AddChar.circleEquivComplex.apply_symm_apply psi) x
noncomputable def ga :
  AddChar G ℂ→+ AddCharacter G where
 toFun:=aP
 map_zero':=by
  ext x
  apply AddCircle.injective_toCircle (by norm_num:(1:ℝ)≠0)
  apply Subtype.ext
  simp[eE]
 map_add' psi fJ:=by
  ext x
  apply AddCircle.injective_toCircle (by norm_num:(1:ℝ)≠0)
  apply Subtype.ext
  simp[eE,AddCircle.toCircle_add]
   
noncomputable def nG (Delta:Finset (AddChar G ℂ)) (r:ℝ≥0) :
  aj G where
 eX:=Delta.image aP
 width:=fun _↦r
omit [DecidableEq G] in
@[simp] lemma pD (Delta:Finset (AddChar G ℂ)) (r:ℝ≥0)
  (gamma:AddCharacter G) :
  (nG Delta r).width gamma=r:=rfl
omit [DecidableEq G] in
lemma iC
  {Delta:Finset (AddChar G ℂ)} {r:ℝ≥0} {psi:AddChar G ℂ} {x:G}
  (hx:x∈(nG Delta r).carrier)
  (cT:psi∈Delta.addSpan) :
  ‖aP psi x‖ ≤(Delta.card:ℝ)*(r:ℝ):=by
 classical
 rw[Finset.mem_addSpan] at cT
 obtain ⟨epsilon,eM,hsum⟩:=cT
 have HX :
   ∑ gamma∈Delta,epsilon gamma•aP gamma =
    aP psi:=by
  change ∑ gamma∈Delta,epsilon gamma•ga gamma=ga psi
  calc
   ∑ gamma∈Delta,epsilon gamma•ga gamma =
     ∑ gamma∈Delta,ga (epsilon gamma•gamma):=by
      apply sum_congr rfl
      intro gamma k1
      exact(map_zsmul ga (epsilon gamma) gamma).symm
   _=ga (∑ gamma∈Delta,epsilon gamma•gamma):=by
    exact(map_sum ga (fun gamma↦epsilon gamma•gamma) Delta).symm
   _=ga psi:=congrArg ga hsum
 have EE :
   (∑ gamma∈Delta,epsilon gamma•aP gamma) x =
    ∑ gamma∈Delta,(epsilon gamma•aP gamma) x:=by
  induction Delta using Finset.induction_on with
  | empty=>simp
  | @insert gamma Delta k1 ih=>simp[k1]
 rw[←HX,EE]
 calc
  ‖∑ gamma∈Delta,(epsilon gamma•aP gamma) x‖ ≤
    ∑ gamma∈Delta,‖(epsilon gamma•aP gamma) x‖ :=
   norm_sum_le _ _
  _≤ ∑ _gamma∈Delta,(r:ℝ):=by
   apply sum_le_sum
   intro gamma k1
   have CQ:aP gamma∈(nG Delta r).eX:=by
    exact Finset.mem_image.mpr ⟨gamma,k1,rfl⟩
   have d5:=(aj.mem_carrier _ _).mp hx
    (aP gamma) CQ
   have hw: ‖aP gamma x‖ ≤(r:ℝ):=by
    simpa only[pD] using d5
   rcases eM gamma with eY | hzero | JR
   ·simpa[eY] using hw
   ·simp[hzero]
   ·simpa[JR] using hw
  _=(Delta.card:ℝ)*(r:ℝ):=by simp
noncomputable def cD (B:aj G)
   (Delta:Finset (AddChar G ℂ)) (aF r:ℝ≥0):aj G:=by
 classical
 let Cl:=Delta.image aP
 exact
   { eX:=B.eX∪Cl
     width:=fun gamma ↦
       if gamma∈B.eX then
         if gamma∈Cl then min (aF*B.width gamma) r
         else aF*B.width gamma
       else r }
omit [DecidableEq G] in
lemma fD (B:aj G)
   (Delta:Finset (AddChar G ℂ)) (aF r:ℝ≥0) :
   (cD B Delta aF r).carrier⊆(B.ai aF).carrier:=by
 classical
 intro x hx
 rw[aj.mem_carrier] at hx ⊢
 intro gamma k1
 have y1:gamma∈B.eX:=k1
 have AQ:gamma∈B.eX∪Delta.image aP :=
   Finset.mem_union_left _ y1
 have hbound:=hx gamma (by simpa[cD] using AQ)
 by_cases AR:gamma∈Delta.image aP
 · change ‖gamma x‖ ≤
     (((if gamma∈B.eX then
         if gamma∈Delta.image aP then
           min (aF*B.width gamma) r else aF*B.width gamma
       else r):ℝ≥0):ℝ) at hbound
   rw[if_pos y1,if_pos AR] at hbound
   simpa only[aj.oC,NNReal.coe_mul] using
     hbound.trans (by exact_mod_cast(min_le_left (aF*B.width gamma) r))
 · change ‖gamma x‖ ≤
     (((if gamma∈B.eX then
         if gamma∈Delta.image aP then
           min (aF*B.width gamma) r else aF*B.width gamma
       else r):ℝ≥0):ℝ) at hbound
   rw[if_pos y1,if_neg AR] at hbound
   simpa only[aj.oC,NNReal.coe_mul] using hbound
omit [DecidableEq G] in
lemma gb (B:aj G)
  (Delta:Finset (AddChar G ℂ)) (aF r:ℝ≥0) :
  (cD B Delta aF r).carrier⊆(nG Delta r).carrier:=by
 classical
 intro x hx
 rw[aj.mem_carrier] at hx ⊢
 intro gamma k1
 rw[pD]
 obtain ⟨psi,cT,rfl⟩:=Finset.mem_image.mp k1
 have AR:aP psi∈Delta.image aP :=
  Finset.mem_image.mpr ⟨psi,cT,rfl⟩
 have AQ:aP psi∈B.eX∪Delta.image aP :=
  Finset.mem_union_right _ AR
 have hbound:=hx (aP psi) (by simpa[cD] using AQ)
 by_cases hold:aP psi∈B.eX
 ·change ‖aP psi x‖ ≤
   (((if aP psi∈B.eX then
     if aP psi∈Delta.image aP then
      min (aF*B.width (aP psi)) r
     else aF*B.width (aP psi)
    else r):ℝ≥0):ℝ) at hbound
  rw[if_pos hold,if_pos AR] at hbound
  exact hbound.trans (by
   exact_mod_cast(min_le_right (aF*B.width (aP psi)) r))
 ·change ‖aP psi x‖ ≤
   (((if aP psi∈B.eX then
     if aP psi∈Delta.image aP then
      min (aF*B.width (aP psi)) r
     else aF*B.width (aP psi)
    else r):ℝ≥0):ℝ) at hbound
  rw[if_neg hold] at hbound
  exact hbound
omit [DecidableEq G] in
lemma gZ
  (B:aj G) {Delta:Finset (AddChar G ℂ)} {aF r:ℝ≥0}
  {psi:AddChar G ℂ} {x:G}
  (hx:x∈(cD B Delta aF r).carrier)
  (cT:psi∈Delta.addSpan) :
  ‖aP psi x‖ ≤(Delta.card:ℝ)*(r:ℝ) :=
 iC
  (gb B Delta aF r hx) cT
omit [DecidableEq G] in
lemma lR
  (psi:AddChar G ℂ) (x:G)
  (JS: ‖aP psi x‖ ≤(2*Real.pi)⁻¹) :
  ‖1-psi x‖ ≤4*Real.pi* ‖aP psi x‖ :=by
 classical
 let a:ℝ:=AddCircle.equivIoc (1:ℝ) (-1/2) (aP psi x)
 have EG:a∈Set.Ioc (-1/2) (-1/2+1) :=
  (AddCircle.equivIoc (1:ℝ) (-1/2) (aP psi x)).property
 have JT: |a| ≤1/2:=by
  rw[abs_le]
  constructor<;>linarith[EG.1,EG.2]
 have ts:(a:AddCircle (1:ℝ))=aP psi x:=by
  exact AddCircle.coe_equivIoc
 have Cm: ‖aP psi x‖ = |a| :=by
  rw[←ts]
  exact(AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).2 (by simpa using JT)
 have vT: ‖(2*Real.pi*a:ℂ)‖ =2*Real.pi* |a| :=by
  simp[abs_of_nonneg Real.pi_nonneg]
 have uV: ‖(2*Real.pi*a:ℂ)*Complex.I‖ ≤1:=by
  rw[norm_mul,Complex.norm_I,mul_one,vT,←Cm]
  have Ai:0<2*Real.pi:=by positivity
  calc
   2*Real.pi* ‖aP psi x‖ ≤
     2*Real.pi*(2*Real.pi)⁻¹ :=
    mul_le_mul_of_nonneg_left JS Ai.le
   _=1:=by field_simp
 have l5:=Complex.norm_exp_sub_one_le uV
 have heval:psi x=Complex.exp ((2*Real.pi*a:ℂ)*Complex.I):=by
  rw[←eE psi x,←ts]
  simp only[AddCircle.toCircle_apply_mk,Circle.coe_exp]
  congr 1
  push_cast
  field_simp
 rw[heval,norm_sub_rev]
 calc
  ‖Complex.exp ((2*Real.pi*a:ℂ)*Complex.I)-1‖
    ≤ 2* ‖(2*Real.pi*a:ℂ)*Complex.I‖ :=l5
  _=4*Real.pi* ‖aP psi x‖ :=by
   rw[norm_mul,Complex.norm_I,mul_one,vT,Cm]
   ring
omit [DecidableEq G] in
lemma jN
  (B:aj G) {Delta:Finset (AddChar G ℂ)} {aF r:ℝ≥0}
  {psi:AddChar G ℂ} {x:G}
  (dV:(Delta.card:ℝ)*(r:ℝ)≤(2*Real.pi)⁻¹)
  (hx:x∈(cD B Delta aF r).carrier)
  (cT:psi∈Delta.addSpan) :
  ‖1-psi x‖ ≤4*Real.pi*((Delta.card:ℝ)*(r:ℝ)):=by
 classical
 have JU:=gZ
  B hx cT
 calc
  ‖1-psi x‖ ≤4*Real.pi* ‖aP psi x‖ :=
   lR psi x (JU.trans dV)
  _≤4*Real.pi*((Delta.card:ℝ)*(r:ℝ)) :=
   mul_le_mul_of_nonneg_left JU (by positivity)
omit [DecidableEq G] in
lemma jh
  (B:aj G) {Delta Q S:Finset (AddChar G ℂ)} {aF r:ℝ≥0}
  {beta:ℝ} {x:G}
  (dV:(Delta.card:ℝ)*(r:ℝ)≤(2*Real.pi)⁻¹)
  (hx:x∈(cD B Delta aF r).carrier)
  (j5: ∀ psi∈Q,∃ z∈Delta.addSpan,∃ s∈S,psi=z+s)
  (EH: ∀ s∈S,‖1-s x‖ ≤beta) :
  ∀ psi∈Q,
   ‖1-psi x‖ ≤4*Real.pi*((Delta.card:ℝ)*(r:ℝ))+beta:=by
 classical
 intro psi cT
 obtain ⟨z,hz,s,hs,rfl⟩:=j5 psi cT
 have HY :
   ‖1-z x‖ ≤4*Real.pi*((Delta.card:ℝ)*(r:ℝ)) :=
  jN B dV hx hz
 calc
  ‖1-(z+s) x‖ = ‖(1-z x)+z x*(1-s x)‖ :=by
   rw[AddChar.add_apply]
   congr 1
   ring
  _≤ ‖1-z x‖ + ‖z x*(1-s x)‖ :=norm_add_le _ _
  _= ‖1-z x‖ + ‖1-s x‖ :=by
   rw[norm_mul,AddChar.norm_apply,one_mul]
  _≤4*Real.pi*((Delta.card:ℝ)*(r:ℝ))+beta :=
   add_le_add HY (EH s hs)
omit [DecidableEq G] in
lemma iY
  (C:aj G) (dF:C.a1)
  {Delta Q:Finset (AddChar G ℂ)} {sigma r:ℝ≥0}
  (iX:sigma ≤
   1/(100*(max C.rank 1:ℕ):ℝ≥0))
  (dV:(Delta.card:ℝ)*(r:ℝ)≤(2*Real.pi)⁻¹)
  (j5: ∀ psi∈Q,∃ z∈Delta.addSpan,
   ∃ s∈c5.cj C.carrier (1/2),psi=z+s) :
  ∀ x∈(cD C Delta sigma r).carrier,∀ psi∈Q,
   ‖1-psi x‖ ≤
    4*Real.pi*((Delta.card:ℝ)*(r:ℝ)) +
     400*((max C.rank 1:ℕ):ℝ)*(sigma:ℝ):=by
 classical
 intro x hx
 apply jh
  C dV hx j5
 intro s hs
 exact BekerAnalytic.kj
  dF iX hs (fD C Delta sigma r hx)
end BekerAnalytic.SpectrumBohr
end
/- Fourier bounds with counting-measure probability normalization. -/
namespace Erdos787Beker
open Finset
theorem dft_massConv {P:ℕ} [NeZero P] (f g:ZMod P→ℝ) (k:ZMod P) :
   ZMod.dft (fun x => (massConv f g x:ℂ)) k =
     ZMod.dft (fun x => (f x:ℂ)) k*ZMod.dft (fun x => (g x:ℂ)) k:=by
 let χ:=ZMod.stdAddChar (N:=P)
 simp only [ZMod.dft_apply,massConv,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro y _
 rw [sum_mul]
 refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
 intro x
 change χ (-(x*k))*((f (x-y):ℂ)*(g y:ℂ)) =
   χ (-((x-y)*k))*(f (x-y):ℂ)*(χ (-(y*k))*(g y:ℂ))
 rw [show -(x*k) = -((x-y)*k) + -(y*k) by ring,AddChar.map_add_eq_mul]
 ring
theorem norm_dft_uniformMass_le {P:ℕ} [NeZero P] (A:Finset (ZMod P)) (k:ZMod P) :
   ‖ZMod.dft (fun x => (uniformMass A x:ℂ)) k‖ ≤ 1:=by
 by_cases h:A.Nonempty
 · rw [ZMod.dft_apply]
   calc
     _ ≤ ∑ x:ZMod P,‖ZMod.stdAddChar (-(x*k)) • (uniformMass A x:ℂ)‖:=norm_sum_le _ _
     _=1:=by
       simp only [norm_smul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs]
       have hnn (x:ZMod P):0≤uniformMass A x:=by unfold uniformMass; split_ifs <;> positivity
       simp_rw [abs_of_nonneg (hnn _)]
       simp [uniformMass,h.card_ne_zero]
 · simp [not_nonempty_iff_eq_empty.mp h,uniformMass,ZMod.dft_apply]
theorem dft_uniformMass_energy {P:ℕ} [NeZero P] (A:Finset (ZMod P)) :
   ∑ k,‖ZMod.dft (fun x => (uniformMass A x:ℂ)) k‖^2=(P:ℝ)/A.card:=by
 rw [cyclic_parseval,div_eq_mul_inv]
 congr 1
 by_cases h:A.Nonempty
 · simp [uniformMass,h.card_ne_zero,sq]
 · simp [not_nonempty_iff_eq_empty.mp h,uniformMass]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise
noncomputable def smoothMass {G:Type*} [Fintype G] [AddCommGroup G]
   (u w:G→ℝ):ℕ→G→ℝ
 | 0 => w
 | r+1 => massConv u (smoothMass u w r)
private theorem dft_smoothMass {P:ℕ} [NeZero P] (u w:ZMod P→ℝ) (r:ℕ) (k:ZMod P) :
   ZMod.dft (fun x => (smoothMass u w r x:ℂ)) k =
     ZMod.dft (fun x => (u x:ℂ)) k ^r*ZMod.dft (fun x => (w x:ℂ)) k:=by
 induction r with
 | zero => simp [smoothMass]
 | succ r ih => rw [smoothMass,dft_massConv,ih,pow_succ]; ring
private theorem pair_as_convolution {G:Type*} [Fintype G] [AddCommGroup G] (w g f:G→ℝ) :
   smoothedPairing w g f = massConv (massConv (fun x => f (-x)) g) w:=by
 funext x
 unfold smoothedPairing massConv
 apply sum_congr rfl
 intro z _
 rw [mul_comm]
 congr 1
 apply sum_congr rfl
 intro y _
 rw [mul_comm]
 congr 1
 abel_nf
private theorem dft_prob_le_one {P:ℕ} [NeZero P] (w:ZMod P→ℝ)
   (hw:∀ z,0≤w z) (hw1:∑ z,w z=1) (k:ZMod P) :
   ‖ZMod.dft (fun x => (w x:ℂ)) k‖ ≤ 1:=by
 rw [ZMod.dft_apply]
 apply (norm_sum_le _ _).trans
 simp only [norm_smul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs,
   abs_of_nonneg (hw _),hw1,le_refl]
theorem smoothed_pairing_variation {P:ℕ} [NeZero P]
   (A B X:Finset (ZMod P)) (w:ZMod P→ℝ) (hw:∀ z,0≤w z) (hw1:∑ z,w z=1)
   (r:ℕ) (t:ZMod P) {ν:ℝ} (hν:0≤ν)
   (hphase:∀ k:ZMod P,1/2 ≤ ‖ZMod.dft (fun x => (uniformMass X x:ℂ)) k‖ →
     ‖ZMod.stdAddChar (k*t) - 1‖ ≤ ν) :
   let F:=smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
   |F t - F 0| ≤ (ν+2*(1/2:ℝ)^r)/Real.sqrt ((A.card:ℝ)*B.card):=by
 classical
 dsimp only
 let U:=fun k => ZMod.dft (fun x => (uniformMass X x:ℂ)) k
 let F:=fun k => ZMod.dft (fun x => (uniformMass (-A) x:ℂ)) k *
   ZMod.dft (fun x => (uniformMass B x:ℂ)) k*ZMod.dft (fun x => (w x:ℂ)) k
 let f:=smoothedPairing (smoothMass (uniformMass X) w r) (uniformMass B) (uniformMass A)
 have hrev:(fun x => (uniformMass A (-x):ℂ))=(fun x => (uniformMass (-A) x:ℂ)):=by
   funext x
   simp [uniformMass]
 have hcoeff:ZMod.dft (fun x => (f x:ℂ))=(fun k => U k^r*F k):=by
   funext k
   dsimp only [f]
   rw [pair_as_convolution,dft_massConv,dft_massConv,hrev,dft_smoothMass]
   dsimp only [U,F]
   ring
 have hinv:=congrArg ZMod.dft.symm hcoeff
 rw [ZMod.dft.symm_apply_apply] at hinv
 have h:=cyclic_fourier_smoothing U F r hν t (norm_dft_uniformMass_le X) hphase 0
 rw [← hinv,zero_add,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
 apply h.trans
 have hmass:∑ k,‖F k‖ ≤ Real.sqrt ((P:ℝ)/A.card)*Real.sqrt ((P:ℝ)/B.card):=by
   calc
     _ ≤ ∑ k,‖ZMod.dft (fun x => (uniformMass (-A) x:ℂ)) k‖ *
         ‖ZMod.dft (fun x => (uniformMass B x:ℂ)) k‖:=by
       apply sum_le_sum
       intro k _
       simp only [F,norm_mul]
       exact mul_le_of_le_one_right (by positivity) (dft_prob_le_one w hw hw1 k)
     _≤_:=by
       simpa only [dft_uniformMass_energy,card_neg] using Real.sum_mul_le_sqrt_mul_sqrt univ
         (fun k => ‖ZMod.dft (fun x => (uniformMass (-A) x:ℂ)) k‖)
         (fun k => ‖ZMod.dft (fun x => (uniformMass B x:ℂ)) k‖)
 calc
   _≤(P:ℝ)⁻¹*((ν+2*(1/2:ℝ)^r)*(Real.sqrt ((P:ℝ)/A.card)*Real.sqrt ((P:ℝ)/B.card))):=by
     gcongr
   _=_:=by
     rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
     have hP:(P:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne P)
     have hsq:=Real.sq_sqrt (show (0:ℝ)≤P by positivity)
     simp only [div_eq_mul_inv,mul_inv_rev]
     calc
       _=((P:ℝ)⁻¹*Real.sqrt P^2)*((ν+2*(1*2⁻¹:ℝ)^r) *
           ((Real.sqrt B.card)⁻¹*(Real.sqrt A.card)⁻¹)):=by ring
       _=_:=by rw [hsq,inv_mul_cancel₀ hP,one_mul]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise
noncomputable def almostPeriodSamples {G:Type*} (B C:Finset G) (ε:ℝ) (r:ℕ):ℕ :=
 ⌈64*(⌈1+Real.log (min 1 ((C.card:ℝ)/B.card))⁻¹⌉₊:ℕ) /
   (((ε/r)/Real.exp 1)/2)^2⌉₊
theorem asymmetric_sampling {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
   (A B C S:Finset G) (hA:A.Nonempty) (hB:B.Nonempty) (hC:C.Nonempty)
   (hS:S.Nonempty) {ε K:ℝ} (hε:0<ε) (hK:0<K)
   (hsmall:((A+S).card:ℝ)≤K*A.card) {r:ℕ} (hr:r ≠ 0) :
   ∃ (T:Finset G) (z:G),T⊆S∧z∈T∧(-z +ᵥ T)⊆S-S ∧
     S.card/(2*K^(almostPeriodSamples B C ε r))≤(T.card:ℝ) ∧
     let F:G→ℂ:=countConv (countConv (setMass A) (Set.indicator B fun _ => 1)) (setMass C)
     ∀ x,‖countConv (convPow (setMass (-z +ᵥ T)) r) F x - F x‖ ≤ ε:=by
 classical
 let:MeasurableSpace G:=⊤
 let:DiscreteMeasurableSpace G:=⟨fun _ => trivial⟩
 obtain ⟨T,z,hTS,hz,_,hXS,hsize,happrox⟩ :=
   BekerAnalytic.asymmetric_almost_periods hA hS ε hε r hr B C hB hC
 let k:=almostPeriodSamples B C ε r
 have hk:k=BekerAnalytic.samplingOrder ⌈1+Real.log (min 1 ((C.card:ℝ)/B.card))⁻¹⌉₊ ((ε/r)/Real.exp 1):=rfl
 refine ⟨T,z,hTS,hz,hXS,?_,?_⟩
 · change (S.card:ℝ)/(2*K^k)≤_
   rw [← hk] at hsize
   have hpos:0<(A.card:ℝ):=Nat.cast_pos.mpr hA.card_pos
   have hAS:0<((A+S).card:ℝ):=Nat.cast_pos.mpr (hA.add hS).card_pos
   apply le_trans _ hsize
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   calc
     _≤(S.card:ℝ)*(K*A.card)^k:=by gcongr
     _=_:=by rw [mul_pow]; ring
 · dsimp only
   intro x
   exact (MeasureTheory.vu (i:=x)).trans happrox
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
variable {G:Type*} [Fintype G] [AddCommGroup G]
noncomputable def spectralDimension (B:BohrSet G) (X:Finset G):ℕ :=
 ⌈8*(1+Real.log (2*B.carrier.card/(X.card:ℝ)))⌉₊ + 1
theorem regular_spectral_refinement (B:BohrSet G) (hB:B.Regular)
   (X:Finset G) (hX:X.Nonempty) (hXB:X⊆B.carrier)
   (ρ ν:ℝ≥0) (hρ:ρ≤1) (hwidth:∀ γ∈B.frequencies,ρ≤B.width γ)
   (hν:ν≤1) :
   ∃ (D:Finset (AddCharacter G)) (R:BohrSet G) (ρ':ℝ≥0),
     D.card ≤ spectralDimension B X∧R.frequencies=B.frequencies∪D∧R.Regular ∧
     (∀ γ,R.width γ=ρ') ∧
     ρ*ν/(400000*(max B.rank 1:ℕ)^2*(2*(spectralDimension B X:ℝ≥0)+1))≤ρ' ∧
     ∀ t∈R.carrier,∀ ψ:AddChar G ℂ,
       (X.card:ℝ)/2 ≤ ‖∑ x∈X,ψ x‖ → ‖1-ψ t‖ ≤ ν:=by
 classical
 let b:BekerAnalytic.aj G:=⟨B.frequencies,B.width⟩
 have hb:b.a1:=hB
 let d:ℝ≥0:=(max B.rank 1:ℕ)
 let n:ℕ:=BekerAnalytic.LocalSpectrum.dg b X (1/2)
 have n_eq:n = spectralDimension B X:=by
   unfold n BekerAnalytic.LocalSpectrum.dg BekerAnalytic.LocalSpectrum.bf spectralDimension
   congr 2
   change 2*(1+Real.log (2*B.carrier.card/(X.card:ℝ)))/(1/2:ℝ)^2=_
   ring
 have hn:1≤n:=Nat.le_add_left 1 _
 have hd:1≤d:=by dsimp [d]; exact_mod_cast le_max_right B.rank 1
 have hd₀:0<d:=zero_lt_one.trans_le hd
 have hn₀:(0:ℝ≥0)<n:=by exact_mod_cast (show 0<n by omega)
 let a:=BekerAnalytic.LocalSpectrum.cJ b X (1/2)
 have ha:a=(100*d*(2*(n:ℝ≥0)+1))⁻¹:=by
   simp [a,BekerAnalytic.LocalSpectrum.cJ,d,b,n,BekerAnalytic.aj.rank,BohrSet.rank]
 let σ:=ν/(1000*d)
 let w:=ρ*a*σ/2
 have hσ:σ≤1/(100*d):=by
   dsimp [σ]
   apply (div_le_div_iff₀ (by positivity) (by positivity)).2
   calc
     _≤1*(100*d):=by gcongr
     _≤_:=by linarith
 obtain ⟨u,c,Δ,hu,_,hcu,hreg,hsize,_,hcover⟩ :=
   BekerAnalytic.LocalSpectrum.mV b hb X hX hXB (1/2) (by norm_num)
 have hdim:(Δ.card:ℝ)≤n:=by
   apply hsize.trans
   exact (Nat.le_ceil _).trans (by dsimp [n,BekerAnalytic.LocalSpectrum.dg]; push_cast; linarith)
 have hdimN:Δ.card≤n:=by exact_mod_cast hdim
 let D:=Δ.image BekerAnalytic.SpectrumBohr.aP
 let base:BohrSet G:=⟨B.frequencies∪D,fun _ => w⟩
 obtain ⟨scale,hscaleMin,hscaleMin₁,hR⟩:=base.exists_regular_dilate
 refine ⟨D,base.dilate scale,scale*w,(show D.card≤Δ.card from card_image_le).trans (hdimN.trans_eq n_eq),rfl,hR,
   fun _ => rfl,?_,?_⟩
 · rw [← n_eq]
   change ρ*ν/(400000*d^2*(2*(n:ℝ≥0)+1)) ≤ scale*w
   calc
     _=(1/2:ℝ≥0)*w:=by
       rw [show w=ρ*a*(ν/(1000*d))/2 from rfl,ha]
       field_simp
       ring
     _≤_:=by gcongr
 have scaledWidth:scale*w≤w:=mul_le_of_le_one_left zero_le hscaleMin₁
 have haux:(n:ℝ≥0)*w≤ν/100:=by
   have hσ':σ≤ν:=div_le_self zero_le (by nlinarith:1≤1000*d)
   have ha':a*(100*(n:ℝ≥0))≤1:=by
     rw [ha,inv_mul_le_iff₀ (by positivity)]
     nlinarith [mul_le_mul_of_nonneg_right hd (show 0≤2*(n:ℝ≥0)+1 from zero_le)]
   change (n:ℝ≥0)*(ρ*a*σ/2)≤ν/100
   calc
     _≤(n:ℝ≥0)*(1*a*ν/2):=by gcongr
     _≤_:=by nlinarith [mul_le_mul_of_nonneg_right ha' (show 0≤ν from zero_le)]
 have hphase:(Δ.card:ℝ)*(w:ℝ)≤(ν:ℝ)/100:=by
   exact_mod_cast (show (Δ.card:ℝ≥0)*w≤ν/100 from
     (mul_le_mul_of_nonneg_right (by exact_mod_cast hdimN) (show 0≤w from zero_le)).trans haux)
 have hsmall:(Δ.card:ℝ)*(w:ℝ)≤(2*Real.pi)⁻¹:=by
   apply hphase.trans
   have hνR:(ν:ℝ)≤1:=by exact_mod_cast hν
   rw [← one_div,le_div_iff₀ (by positivity)]
   nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0≤(ν:ℝ) by positivity)]
 have hcr:c.rank=B.rank:=by rw [hcu]; rfl
 have hs':σ≤1/(100*(max c.rank 1:ℕ):ℝ≥0):=by rw [hcr]; exact hσ
 intro t ht ψ hψ
 have ht':t∈(BekerAnalytic.SpectrumBohr.cD c Δ σ w).carrier:=by
   rw [BekerAnalytic.aj.mem_carrier]
   intro γ hγ
   have hcF:c.eX=B.frequencies:=by rw [hcu]; rfl
   have hγ':γ∈B.frequencies∪D:=by simpa [BekerAnalytic.SpectrumBohr.cD,hcF,D] using hγ
   have htγ:=((base.dilate scale).mem_carrier t).mp ht γ hγ'
   change ‖γ t‖ ≤ (↑(scale*w):ℝ) at htγ
   apply htγ.trans
   exact_mod_cast (show scale*w≤(BekerAnalytic.SpectrumBohr.cD c Δ σ w).width γ from by
     apply scaledWidth.trans
     by_cases hcγ:γ∈c.eX
     · have hold:w≤σ*c.width γ:=by
         have hρ':=hwidth γ (hcF ▸ hcγ)
         rw [hcu]
         change ρ*a*σ/2≤σ*((u*a)*B.width γ)
         calc
           _=σ*((1/2*a)*ρ):=by ring
           _≤_:=by gcongr
       simpa [BekerAnalytic.SpectrumBohr.cD,hcγ,D] using
         (show w≤(if γ∈D then min (σ*c.width γ) w else σ*c.width γ) by
           split <;> simp [hold])
     · simp [BekerAnalytic.SpectrumBohr.cD,hcγ])
 have hspec:ψ∈BekerAnalytic.c5.cj X (1/2):=by
   rw [BekerAnalytic.c5.gm]; simpa [BekerAnalytic.c5.c6,div_eq_inv_mul] using hψ
 have H:=BekerAnalytic.SpectrumBohr.iY c hreg hs' hsmall hcover t ht' ψ hspec
 apply H.trans
 rw [hcr]
 have hdR:0<(d:ℝ):=by exact_mod_cast hd₀
 change 4*Real.pi*(Δ.card*w:ℝ)+400*(d:ℝ)*(ν/(1000*d):ℝ≥0)≤ν
 push_cast
 have he:400*(d:ℝ)*((ν:ℝ)/(1000*d))=2*(ν:ℝ)/5:=by field_simp; ring
 rw [he]
 nlinarith [mul_le_mul_of_nonneg_left hphase (by positivity:0≤4*Real.pi),
   mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0≤(ν:ℝ)/100 by positivity)]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise ComplexConjugate
theorem dft_translated_weight {P:ℕ} [NeZero P] (S:Finset (ZMod P))
   (z k:ZMod P) :
   ‖ZMod.dft (fun x => (uniformMass (z +ᵥ S) x:ℂ)) k‖ =
     ‖∑ x∈S,ZMod.stdAddChar (k*x)‖ / S.card:=by
 let χ:=ZMod.stdAddChar (N:=P)
 let T:=z +ᵥ S
 have heq:ZMod.dft (fun x => (uniformMass T x:ℂ)) k =
     ((T.card:ℂ))⁻¹ * ∑ x∈T,χ (-(x*k)):=by
   simp only [ZMod.dft_apply,smul_eq_mul,mul_sum,uniformMass]
   apply sum_congr_of_eq_on_inter
   · intro x _ hn; simp [hn]
   · intro x _ hn; exact (hn (mem_univ x)).elim
   · intro x _ hx; simp [hx,χ,mul_comm]
 have hsum:∑ x∈T,χ (-(x*k))=χ (-(z*k))*conj (∑ x∈S,χ (k*x)):=by
   unfold T
   simp only [vadd_finset_def,vadd_eq_add]
   rw [sum_image (fun x _ y _ => add_left_cancel (a:=z))]
   simp only [add_mul,neg_add,AddChar.map_add_eq_mul,map_sum,mul_sum]
   apply sum_congr rfl
   intro x _
   simp only [mul_comm k x,AddChar.map_neg_eq_conj]
 rw [heq,hsum]
 rw [norm_mul,norm_mul,Complex.norm_conj,AddChar.norm_apply,one_mul]
 simp [T,χ,div_eq_mul_inv,mul_comm]
noncomputable def sampleDimensionBound {G:Type*} (B C:Finset G) (ε K:ℝ) (r:ℕ):ℕ :=
 ⌈8*(1+Real.log 4+almostPeriodSamples B C ε r*Real.log K)⌉₊ + 1
theorem asymmetric_structured_sampling {P:ℕ} [NeZero P] (B₀:BohrSet (ZMod P)) (hB₀:B₀.Regular)
   (A B C:Finset (ZMod P)) (hA:A.Nonempty) (hB:B.Nonempty) (hC:C.Nonempty)
   {ε K:ℝ} (hε:0<ε) (hK:0<K) (hsmall:((A+B₀.carrier).card:ℝ)≤K*A.card)
   (r:ℕ) (hr:r ≠ 0) (ρ ν:ℝ≥0) (hρ:ρ≤1) (hν:ν≤1)
   (hwidth:∀ γ∈B₀.frequencies,ρ≤B₀.width γ) :
   ∃ (X:Finset (ZMod P)) (D:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P))
     (ρ':ℝ≥0),X.Nonempty∧R.Regular∧R.frequencies=B₀.frequencies∪D ∧
     D.card ≤ sampleDimensionBound B C ε K r∧(∀ γ,R.width γ=ρ') ∧
     ρ*ν/(400000*(max B₀.rank 1:ℕ)^2*(2*(sampleDimensionBound B C ε K r:ℝ≥0)+1))≤ρ' ∧
     (∀ t∈R.carrier,∀ k:ZMod P,1/2 ≤ ‖ZMod.dft (fun x => (uniformMass X x:ℂ)) k‖ →
       ‖ZMod.stdAddChar (k*t) - 1‖ ≤ ν) ∧
     let F:ZMod P→ℂ:=countConv (countConv (setMass A)
       (Set.indicator B fun _ => 1)) (setMass C)
     ∀ x,‖countConv (convPow (setMass X) r) F x - F x‖ ≤ ε:=by
 classical
 obtain ⟨T,z,hT,hz,_,hsize,hper⟩:=asymmetric_sampling A B C B₀.carrier hA hB hC
   B₀.carrier_nonempty hε hK hsmall hr
 have hT₀:T.Nonempty:=⟨z,hz⟩
 obtain ⟨D,R,ρ',hD,hF,hR,hw,hρ',hphase⟩:=regular_spectral_refinement B₀ hB₀ T hT₀ hT ρ ν hρ hwidth hν
 let n:=almostPeriodSamples B C ε r
 have hbd:spectralDimension B₀ T ≤ sampleDimensionBound B C ε K r:=by
   unfold spectralDimension sampleDimensionBound
   apply Nat.add_le_add_right
   apply Nat.ceil_mono
   have ht:(0:ℝ)<T.card:=Nat.cast_pos.mpr hT₀.card_pos
   have hb:(0:ℝ)<B₀.carrier.card:=Nat.cast_pos.mpr B₀.carrier_nonempty.card_pos
   have hraw:=(div_le_iff₀ (by positivity:(0:ℝ)<2*K^n)).mp hsize
   have hlog:=Real.log_le_log (by positivity:0<2*(B₀.carrier.card:ℝ)/T.card)
     (show 2*(B₀.carrier.card:ℝ)/T.card≤4*K^n from (div_le_iff₀ ht).mpr (by linarith))
   rw [Real.log_mul (by norm_num) (pow_pos hK _).ne',Real.log_pow] at hlog
   dsimp only [n] at hlog
   linarith
 refine ⟨-z +ᵥ T,D,R,ρ',⟨0,by apply mem_vadd_finset.mpr; exact ⟨z,hz,by simp⟩⟩,hR,hF,
   hD.trans hbd,hw,le_trans ?_ hρ',?_,hper⟩
 · gcongr
 · intro t ht k hk
   have hTk:=hk
   rw [dft_translated_weight T] at hTk
   have HH:=hphase t ht (ZMod.stdAddChar.mulShift k) (by
     simp only [AddChar.mulShift_apply]
     linarith [(le_div_iff₀ (Nat.cast_pos.mpr hT₀.card_pos:(0:ℝ)<T.card)).mp hTk])
   simpa only [AddChar.mulShift_apply,norm_sub_rev] using HH
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
private theorem count_conv_assoc (f g h:G→ℂ) :
   countConv (countConv f g) h=countConv f (countConv g h):=by
 funext x
 simp only [cR,sum_mul,mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro a _
 apply Fintype.sum_equiv (Equiv.subRight a)
 intro t
 change f a*g (t-a)*h (x-t)=f a*(g (t-a)*h (x-a-(t-a)))
 rw [show x-a-(t-a)=x-t by abel,mul_assoc]
omit [Fintype G] [AddCommGroup G] in
private theorem complex_set_mass (S:Finset G) :
   (setMass S:G→ℂ)=(fun x => (uniformMass S x:ℂ)):=by
 funext x
 by_cases h:x∈S <;> simp [mu_apply,uniformMass,h]
private theorem complex_count_conv (f g:G→ℝ) :
   countConv (fun x => (f x:ℂ)) (fun x => (g x:ℂ))=fun x => (massConv f g x:ℂ):=by
 funext x
 simp only [rg,massConv,Complex.ofReal_sum,Complex.ofReal_mul]
private theorem complex_smooth (X:Finset G) (w:G→ℝ) (r:ℕ) :
   countConv (convPow (setMass X) r) (fun z => (w z:ℂ)) =
   fun z => (smoothMass (uniformMass X) w r z:ℂ):=by
 induction r with
 | zero =>
   funext z
   rw [IV,cR]
   simp [uK,smoothMass,ite_mul]
 | succ r ih =>
   rw [yI,count_conv_assoc,ih,complex_set_mass,complex_count_conv]
   rfl
private theorem reflected_test (S:Finset G) (w:G→ℝ) :
   countConv (fun z => (w z:ℂ)) (Set.indicator (↑(-S):Set G) (fun _ => (1:ℂ))) 0
     = ((∑ z∈S,w z:ℝ):ℂ):=by
 rw [cR,Complex.ofReal_sum]
 simp [Set.indicator_apply,mul_ite]
theorem sample_mass_transfer (U V S X:Finset G) (r:ℕ) {ε:ℝ}
   (h : let F:G→ℂ:=countConv (countConv (setMass U)
         (Set.indicator (↑(-S):Set G) fun _ => 1)) (setMass V)
       ‖countConv (convPow (setMass X) r) F 0 - F 0‖ ≤ ε) :
   let w:=massConv (uniformMass U) (uniformMass V)
   (∑ z∈S,w z) - ε ≤ ∑ z∈S,smoothMass (uniformMass X) w r z:=by
 let w:=massConv (uniformMass U) (uniformMass V)
 let test:G→ℂ:=Set.indicator (↑(-S):Set G) (fun _ => 1)
 have heq:countConv (countConv (setMass U) test) (setMass V) =
     countConv (fun z => (w z:ℂ)) test:=by
   rw [count_conv_assoc,fA test,← count_conv_assoc,complex_set_mass U,complex_set_mass V,
     complex_count_conv]
 dsimp only at h ⊢
 change ‖countConv (convPow (setMass X) r)
   (countConv (countConv (setMass U) test) (setMass V)) 0 -
   countConv (countConv (setMass U) test) (setMass V) 0‖ ≤ ε at h
 rw [heq,← count_conv_assoc,complex_smooth] at h
 dsimp only [test] at h
 rw [reflected_test,reflected_test,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
 linarith [(abs_le.mp h).1]
omit [DecidableEq G] in
theorem massConv_probability (f g:G→ℝ) (hf:∀ x,0≤f x) (hg:∀ x,0≤g x)
   (hf₁:∑ x,f x=1) (hg₁:∑ x,g x=1) :
   (∀ z,0 ≤ massConv f g z) ∧ ∑ z,massConv f g z=1:=by
 constructor
 · exact fun z => sum_nonneg fun y _ => mul_nonneg (hf _) (hg y)
 · simp only [massConv]
   rw [sum_comm]
   simp_rw [← sum_mul]
   have shift (y:G):∑ z,f (z-y) = ∑ z,f z:=by
     exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
   simp [shift,hf₁,hg₁]
omit [AddCommGroup G] in
theorem probability_set_mass (A:Finset G) (hA:A.Nonempty) :
   (∀ z,0≤uniformMass A z) ∧ ∑ z,uniformMass A z=1:=by
 constructor
 · intro z
   unfold uniformMass
   split_ifs <;> positivity
 · simp [uniformMass,hA.card_ne_zero]
theorem smooth_probability (X:Finset G) (hX:X.Nonempty) (w:G→ℝ)
   (hw:∀ z,0≤w z) (hm:∑ z,w z=1) (r:ℕ) :
   (∀ z,0 ≤ smoothMass (uniformMass X) w r z) ∧ ∑ z,smoothMass (uniformMass X) w r z=1:=by
 induction r with
 | zero => exact ⟨hw,hm⟩
 | succ r ih =>
   have h:=probability_set_mass X hX
   exact massConv_probability _ _ h.1 ih.1 h.2 ih.2
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
noncomputable def smoothingLength (ν:ℝ):ℕ :=
 ⌈Real.log (2/ν)/Real.log 2⌉₊
theorem smoothingLength_spec {ν:ℝ} (hν:0<ν) (hν₁:ν≤1) :
   smoothingLength ν ≠ 0∧2*(1/2:ℝ)^(smoothingLength ν)≤ν:=by
 have hl:0<Real.log 2:=Real.log_pos (by norm_num)
 have htwo:1<2/ν:=(lt_div_iff₀ hν).mpr (by linarith)
 have hn:0 < smoothingLength ν:=Nat.ceil_pos.mpr (div_pos (Real.log_pos htwo) hl)
 refine ⟨hn.ne',?_⟩
 have H:=(div_le_iff₀ hl).mp (Nat.le_ceil (Real.log (2/ν)/Real.log 2))
 change Real.log (2/ν)≤(smoothingLength ν:ℝ)*Real.log 2 at H
 have hpow:=Real.exp_le_exp.mpr H
 rw [Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by norm_num)] at hpow
 rw [div_pow,one_pow,← div_eq_mul_one_div]
 apply (div_le_iff₀ (by positivity)).mpr
 linarith [(div_le_iff₀ hν).mp hpow]
theorem asymmetric_almost_periodicity {P:ℕ} [NeZero P] (B₀:BohrSet (ZMod P))
   (hB₀:B₀.Regular) (A₁ A₂ U V S:Finset (ZMod P)) (hA₁:A₁.Nonempty)
   (hA₂:A₂.Nonempty) (hU:U.Nonempty) (hV:V.Nonempty) {m ε K:ℝ}
   (hm:0 < m) (hε:0<ε) (hε₁:ε≤1) (hK:0<K)
   (hambient:m*Real.sqrt ((A₁.card:ℝ)*A₂.card)≤1)
   (hsmall:((U+B₀.carrier).card:ℝ)≤K*U.card)
   (hS:1-ε/16 ≤ ∑ z∈S,massConv (uniformMass U) (uniformMass V) z)
   (hspike:∀ z∈S,(1+3*ε/4)*m ≤ ∑ y,uniformMass A₂ y*uniformMass A₁ (y+z))
   (ρ:ℝ≥0) (hρ:ρ≤1) (hwidth:∀ γ∈B₀.frequencies,ρ≤B₀.width γ) :
   let ν:=(ε*m*Real.sqrt ((A₁.card:ℝ)*A₂.card)/64).toNNReal
   let r:=smoothingLength ν
   let d':=sampleDimensionBound (-S) V (ε/16) K r
   ∃ (D:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P)) (ρ':ℝ≥0),
     D.card≤d' ∧ R.Regular∧R.frequencies=B₀.frequencies∪D ∧
     (∀ γ,R.width γ=ρ') ∧
     ρ*ν/(400000*(max B₀.rank 1:ℕ)^2*(2*(d':ℝ≥0)+1))≤ρ' ∧
     ∃ x,(1+ε/2)*m ≤ massConv (uniformMass A₁) (uniformMass R.carrier) x:=by
 classical
 intro ν r d'
 let v:=Real.sqrt ((A₁.card:ℝ)*A₂.card)
 have hv:0<v:=Real.sqrt_pos_of_pos (mul_pos (Nat.cast_pos.mpr hA₁.card_pos) (Nat.cast_pos.mpr hA₂.card_pos))
 have hν:(ν:ℝ)=ε*m*v/64:=Real.coe_toNNReal _ (by positivity)
 have hn₀:0<(ν:ℝ):=by rw [hν]; positivity
 have hn₁:(ν:ℝ)≤1:=by
   rw [hν]
   have he:=mul_le_mul_of_nonneg_left hambient hε.le
   dsimp only [v]
   linarith
 have hr:=smoothingLength_spec hn₀ hn₁
 have hS₀:S.Nonempty:=by
   by_contra! he
   simp [he] at hS
   linarith
 obtain ⟨X,D,R,ρ',hX,hR,hF,hD,hflat,hwidth',hphase,happrox⟩ :=
   asymmetric_structured_sampling B₀ hB₀ U (-S) V hU (by simpa using hS₀) hV
     (by positivity:0<ε/16) hK hsmall r hr.1 ρ ν hρ (by exact_mod_cast hn₁) hwidth
 refine ⟨D,R,ρ',hD,hR,hF,hflat,hwidth',?_⟩
 let w:=massConv (uniformMass U) (uniformMass V)
 have pu:=probability_set_mass U hU
 have pv:=probability_set_mass V hV
 have pw:=massConv_probability _ _ pu.1 pv.1 pu.2 pv.2
 have ps:=smooth_probability X hX w pw.1 pw.2 r
 have ht:=sample_mass_transfer U V S X r (happrox 0)
 have hs:1-ε/8 ≤ ∑ z∈S,smoothMass (uniformMass X) w r z:=by
   dsimp only at ht
   dsimp [w]
   linarith
 apply density_gain_of_smoothed_pairing (smoothMass (uniformMass X) w r)
   (uniformMass A₂) (uniformMass A₁) R.carrier S R.carrier_nonempty ps.1
   (probability_set_mass A₂ hA₂).1 (probability_set_mass A₁ hA₁).1 ps.2
   (probability_set_mass A₂ hA₂).2 hε hε₁ hm.le hs hspike
 intro t htr
 apply (smoothed_pairing_variation A₁ A₂ X w pw.1 pw.2 r t hn₀.le (hphase t htr)).trans
 apply (div_le_iff₀ hv).mpr
 have hb:2*(1/2:ℝ)^r≤ν:=hr.2
 linarith
end Erdos787Beker
namespace Erdos787Beker.BohrSet
open Finset
open scoped NNReal Pointwise
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem regular_sampling_scale (B:BohrSet G) (hB:B.Regular) (U:Finset G)
   (hU:U⊆B.carrier) (ρ:ℝ≥0) (hρ:∀ γ∈B.frequencies,ρ≤B.width γ) :
   let d:=(max B.rank 1:ℕ)
   ∃ C:BohrSet G,C.Regular∧C.frequencies=B.frequencies ∧
     (∀ γ∈C.frequencies,ρ/(200*d)≤C.width γ) ∧
     ((U+C.carrier).card:ℝ)≤2*B.carrier.card:=by
 classical
 intro d
 let σ:ℝ≥0:=1/(100*d)
 obtain ⟨u,hu,hu₁,hreg⟩:=(B.dilate σ).exists_regular_dilate
 let C:=(B.dilate σ).dilate u
 refine ⟨C,hreg,rfl,?_,?_⟩
 · intro γ hγ
   change ρ/(200*(d:ℝ≥0))≤u*(σ*B.width γ)
   have hd:0<(d:ℝ≥0):=Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
   calc
     _=1/2*(σ*ρ):=by dsimp [σ]; field_simp; ring
     _≤_:=by gcongr; exact hρ γ hγ
 · have hsub:U+C.carrier⊆(B.dilate (1+σ)).carrier:=by
     intro x hx
     obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
     have ha':a∈(B.dilate 1).carrier:=by simpa using hU ha
     have hb':b∈(B.dilate σ).carrier:=by
       apply B.carrier_mono (show u*σ≤σ by exact mul_le_of_le_one_left zero_le hu₁)
       simpa [C] using hb
     exact add_mem_dilate ha' hb'
   apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
   exact B.card_widen_le_two hB le_rfl
end Erdos787Beker.BohrSet
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
theorem asymmetric_bohr_increment {P:ℕ} [NeZero P] (B:BohrSet (ZMod P)) (hB:B.Regular)
   (A₁ A₂ U V S:Finset (ZMod P)) (hA₁:A₁.Nonempty) (hA₂:A₂.Nonempty)
   (hU:U.Nonempty) (hUB:U⊆B.carrier) (hV:V.Nonempty) {m ε:ℝ}
   (hm:0 < m) (hε:0<ε) (hε₁:ε≤1)
   (hambient:m*Real.sqrt ((A₁.card:ℝ)*A₂.card)≤1)
   (hS:1-ε/16 ≤ ∑ z∈S,massConv (uniformMass U) (uniformMass V) z)
   (hspike:∀ z∈S,(1+3*ε/4)*m ≤ ∑ y,uniformMass A₂ y*uniformMass A₁ (y+z))
   (ρ:ℝ≥0) (hρ:ρ≤1) (hwidth:∀ γ∈B.frequencies,ρ≤B.width γ) :
   let ν:=(ε*m*Real.sqrt ((A₁.card:ℝ)*A₂.card)/64).toNNReal
   let d':=sampleDimensionBound (-S) V (ε/16) (2*B.carrier.card/U.card) (smoothingLength ν)
   ∃ (D:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P)) (ρ':ℝ≥0),
     D.card≤d' ∧ R.Regular∧R.frequencies=B.frequencies∪D ∧
     (∀ γ,R.width γ=ρ') ∧
     ρ*ν/(80000000*(max B.rank 1:ℕ)^3*(2*(d':ℝ≥0)+1))≤ρ' ∧
     ∃ x,(1+ε/2)*m ≤ massConv (uniformMass A₁) (uniformMass R.carrier) x:=by
 classical
 intro ν d'
 let d:ℝ≥0:=(max B.rank 1:ℕ)
 have hd:1≤d:=by dsimp [d]; exact_mod_cast le_max_right B.rank 1
 have hd₀:0<d:=zero_lt_one.trans_le hd
 have huc:0<(U.card:ℝ):=Nat.cast_pos.mpr hU.card_pos
 have hbc:0<(B.carrier.card:ℝ):=Nat.cast_pos.mpr B.carrier_nonempty.card_pos
 obtain ⟨C,hC,hF,hflat,hsmall⟩:=B.regular_sampling_scale hB U hUB ρ hwidth
 have hK:0<2*B.carrier.card/(U.card:ℝ):=by positivity
 have hc:((U+C.carrier).card:ℝ)≤(2*B.carrier.card/(U.card:ℝ))*U.card:=by
   rwa [div_mul_cancel₀ _ huc.ne']
 have hρ':ρ/(200*d)≤1:=by
   apply (div_le_iff₀ (by positivity)).mpr
   linarith
 obtain ⟨D,R,w,hD,hreg,hRF,hw,hl,hgain⟩ :=
   asymmetric_almost_periodicity C hC A₁ A₂ U V S hA₁ hA₂ hU hV hm hε hε₁ hK hambient
     hc hS hspike _ hρ' hflat
 refine ⟨D,R,w,hD,hreg,hRF.trans (congrArg (· ∪ D) hF),hw,le_trans ?_ hl,hgain⟩
 have hcr:C.rank=B.rank:=congrArg Finset.card hF
 rw [hcr]
 change ρ*ν/(80000000*d^3*(2*(d':ℝ≥0)+1)) ≤
   ρ/(200*d)*ν/(400000*d^2*(2*(d':ℝ≥0)+1))
 apply le_of_eq
 field_simp
 ring
end Erdos787Beker
namespace Erdos787Beker.BohrSet
open Finset
open scoped NNReal Pointwise
theorem difference_size_le_two {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
   (B:BohrSet G) (hB:B.Regular) (T S:Finset G) {τ:ℝ≥0}
   (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) (hT:T⊆(B.dilate τ).carrier)
   (hS:S⊆B.carrier-T):(S.card:ℝ)≤2*B.carrier.card:=by
 have hsub:B.carrier-T⊆(B.dilate (1+τ)).carrier:=by
   intro z hz
   obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_sub.mp hz
   exact sub_mem_dilate (show x∈(B.dilate 1).carrier by simpa using hx) (hT hy)
 exact (Nat.cast_le.mpr (card_le_card (hS.trans hsub))).trans (B.card_widen_le_two hB hτ)
end Erdos787Beker.BohrSet
namespace Erdos787Beker
open Finset
open scoped Pointwise
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def differenceMass (A B:Finset G) (z:G):ℝ :=
 ∑ t,uniformMass B t*uniformMass A (t+z)
private theorem shifted_codegree (A B:Finset G) (x y:G) :
   differenceMass A B (x-y) =
     (((-x +ᵥ A)∩(-y +ᵥ B)).card:ℝ)/(A.card*B.card):=by
 have h:differenceMass A B (x-y) = ∑ z,uniformMass B (y+z)*uniformMass A (x+z):=by
   unfold differenceMass
   symm
   apply Fintype.sum_equiv (Equiv.addLeft y)
   intro z
   change _=uniformMass B (y+z)*uniformMass A (y+z+(x-y))
   rw [show y+z+(x-y)=x+z by abel]
 rw [h]
 let C:=(-x +ᵥ A)∩(-y +ᵥ B)
 have hmem (t:G):t∈C↔x+t∈A∧y+t∈B:=by
   have eqv (a:G) (S:Finset G):t ∈ -a +ᵥ S↔a+t∈S:=by
     rw [mem_vadd_finset]
     constructor
     · rintro ⟨b,hb,rfl⟩
       simpa [vadd_eq_add] using hb
     · intro hh
       exact ⟨a+t,hh,by simp [vadd_eq_add]⟩
   exact mem_inter.trans (and_congr (eqv _ _) (eqv _ _))
 calc
   _ = ∑ z,if z∈C then ((A.card:ℝ)*B.card)⁻¹ else 0:=by
     apply sum_congr rfl
     intro z _
     by_cases hA:x+z∈A <;> by_cases hB:y+z∈B <;> simp [hmem,uniformMass,hA,hB]
   _=_:=by rw [← sum_filter]; simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv]; rfl
private theorem difference_distribution (U V:Finset G) (f:G→ℝ) :
   (∑ z,f z * massConv (uniformMass (-V)) (uniformMass U) z) =
     (∑ e∈U ×ˢ V,f (e.1-e.2))/(U.card*V.card):=by
 simp only [massConv,mul_sum]
 rw [sum_comm,sum_product]
 have inner (x:G):(∑ z,f z*(uniformMass (-V) (z-x)*uniformMass U x)) =
     ∑ y,f (x-y)*(uniformMass V y*uniformMass U x):=by
   apply Fintype.sum_equiv (Equiv.subLeft x)
   intro z
   change _=f (x-(x-z))*(uniformMass V (x-z)*uniformMass U x)
   simp [uniformMass,neg_sub]
 simp_rw [inner]
 have pt (x y:G):f (x-y)*(uniformMass V y*uniformMass U x) =
     if x∈U then (if y∈V then f (x-y)/(U.card*V.card) else 0) else 0:=by
   by_cases hx:x∈U <;> by_cases hy:y∈V <;> simp [uniformMass,hx,hy,div_eq_mul_inv,mul_comm]
 simp_rw [pt]
 simp only [sum_ite_irrel,sum_const_zero,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
theorem sift_difference_moment (A B U V:Finset G) (hA:A.Nonempty) (hB:B.Nonempty)
   (hU:U.Nonempty) (hV:V.Nonempty) {m ε:ℝ} (hm:0 < m) (hε:0<ε) (hε₁:ε≤1)
   (p:ℕ) (hp:(1-ε/8)^p≤ε/32)
   (hmom:U.card*(V.card:ℝ)*((1+ε)*m)^p ≤
     ∑ e∈U ×ˢ V,differenceMass A B (e.1-e.2)^p) :
   ∃ U' ⊆ U,∃ V' ⊆ V,∃ S⊆U-V,
     U.card*((A.card:ℝ)*m)^p/4<U'.card∧V.card*((B.card:ℝ)*m)^p/4<V'.card ∧
     1-ε/16 ≤ ∑ z∈S,massConv (uniformMass (-V')) (uniformMass U') z ∧
     ∀ z∈S,(1+3*ε/4)*m≤differenceMass A B z:=by
 classical
 let l:=(A.card:ℝ)
 let r:=(B.card:ℝ)
 have hl:0<l:=Nat.cast_pos.mpr hA.card_pos
 have hr:0<r:=Nat.cast_pos.mpr hB.card_pos
 let W (e:G × G):=(((-e.1 +ᵥ A)∩(-e.2 +ᵥ B)).card:ℝ)
 let M:=((1+ε)*m*(l*r))^p
 have hid (e:G × G):differenceMass A B (e.1-e.2)*(l*r)=W e:=by
   rw [shifted_codegree]
   exact div_mul_cancel₀ _ (mul_pos hl hr).ne'
 have hmoment:U.card*(V.card:ℝ)*M ≤ ∑ e∈U ×ˢ V,W e ^p:=by
   calc
     _=(U.card*(V.card:ℝ)*((1+ε)*m)^p)*(l*r)^p:=by dsimp [M]; rw [mul_pow]; ring
     _≤(∑ e∈U ×ˢ V,differenceMass A B (e.1-e.2)^p)*(l*r)^p :=
       mul_le_mul_of_nonneg_right hmom (by positivity)
     _=_:=by
       rw [sum_mul]
       apply sum_congr rfl
       intro e _
       rw [← mul_pow,hid]
 obtain ⟨U',hU',V',hV',hs₁,hs₂,hbad⟩:=asymmetric_sifting U V hU hV
   (fun x => -x +ᵥ A) (fun x => -x +ᵥ B) p hl hr (by positivity:0<M)
   (by positivity:0<ε/16) (by simp [l]) (by simp [r]) hmoment
 let S:=(U-V).filter fun z => (1+3*ε/4)*m≤differenceMass A B z
 have lb (a b:ℝ) (ha:0<a) (hb:0<b) (n:ℕ) :
     n*(a*m)^p/4≤n*((1+ε)*m*(a*b))^p/(4*b^p):=by
   apply (le_div_iff₀ (by positivity)).mpr
   calc
     _=n*((m*(a*b))^p):=by rw [mul_pow,mul_pow,mul_pow]; ring
     _≤_:=by gcongr; nlinarith
 have s₁:=(lb l r hl hr U.card).trans_lt hs₁
 have s₂:=(lb r l hr hl V.card).trans_lt (by simpa only [M,mul_comm r l] using hs₂)
 refine ⟨U',hU',V',hV',S,filter_subset _ _,s₁,s₂,?_,fun z hz => (mem_filter.mp hz).2⟩
 let P:=U' ×ˢ V'
 let good:=P.filter fun e => e.1-e.2∈S
 let bad:=P.filter fun e => e.1-e.2 ∉ S
 have hsub:bad⊆P.filter fun e => W e^p<ε/16*M/2:=by
   intro e he
   obtain ⟨hep,heS⟩:=mem_filter.mp he
   obtain ⟨hx,hy⟩:=mem_product.mp hep
   have hn:differenceMass A B (e.1-e.2)<(1+3*ε/4)*m:=lt_of_not_ge
     (fun hh => heS (mem_filter.mpr ⟨Finset.sub_mem_sub (hU' hx) (hV' hy),hh⟩))
   have hh:W e<(1-ε/8)*((1+ε)*m*(l*r)):=by
     rw [← hid]
     apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hn (mul_pos hl hr))
     have hrat:1+3*ε/4≤(1-ε/8)*(1+ε):=by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
     nlinarith only [mul_le_mul_of_nonneg_right hrat (mul_nonneg hm.le (mul_pos hl hr).le)]
   have hp':p ≠ 0:=by intro h; subst p; simp at hp; linarith
   have hpow:=pow_lt_pow_left₀ hh (show 0≤W e by dsimp [W]; positivity) hp'
   rw [mul_pow] at hpow
   refine mem_filter.mpr ⟨hep,hpow.trans_le ?_⟩
   calc _≤(ε/32)*M:=mul_le_mul_of_nonneg_right hp (by dsimp [M]; positivity)
        _=_:=by ring
 have hbnd:=(Nat.cast_le.mpr (card_le_card hsub):(bad.card:ℝ)≤_).trans_lt hbad
 have hpart:good.card+bad.card=U'.card*V'.card:=by
   simpa only [good,bad,P,card_product] using card_filter_add_card_filter_not
     (s:=P) (p:=fun e => e.1-e.2∈S)
 have hpart':(good.card:ℝ)+bad.card=U'.card*V'.card:=by exact_mod_cast hpart
 have hsc:0<(U'.card:ℝ):=lt_of_le_of_lt (by positivity) s₁
 have htc:0<(V'.card:ℝ):=lt_of_le_of_lt (by positivity) s₂
 have H:=difference_distribution U' V' (fun z => if z∈S then (1:ℝ) else 0)
 simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
   nsmul_eq_mul,mul_one] at H
 rw [H]
 apply (le_div_iff₀ (mul_pos hsc htc)).mpr
 change _≤(good.card:ℝ)
 linarith
end Erdos787Beker
namespace Erdos787Beker
open Finset
variable {G:Type*} [AddCommGroup G] [Fintype G]
private theorem difference_pairing (w h:G→ℝ) :
   ∑ x,selfCorrelation w x*h x = ∑ a,∑ b,w a*w b*h (a-b):=by
 simp only [selfCorrelation,sum_mul]
 rw [sum_comm]
 conv_rhs => rw [sum_comm]
 apply sum_congr rfl
 intro b _
 apply Fintype.sum_equiv (Equiv.addLeft b)
 intro x
 change w (b+x)*w b*h x=w (b+x)*w b*h (b+x-b)
 simp
theorem translated_convolution_decoupling (w f g:G→ℝ) (t:G) (p:ℕ) :
   ∑ x,selfCorrelation w x * massConv f g (t+x)^p ≤
     max (∑ x,selfCorrelation w x * selfCorrelation f x^p)
         (∑ x,selfCorrelation w x * selfCorrelation g x^p):=by
 let F (a z:G):=f (t+a+z)
 let H (b z:G):=g (-(b+z))
 have mix (a b:G):(∑ z,F a z*H b z) = massConv f g (t+(a-b)):=by
   unfold massConv
   apply Fintype.sum_equiv ((Equiv.addLeft b).trans (Equiv.neg G))
   intro z
   change f (t+a+z)*g (-(b+z))=f (t+(a-b)-(-(b+z)))*g (-(b+z))
   rw [show t+(a-b)-(-(b+z))=t+a+z by abel]
 have lf (a b:G):(∑ z,F a z*F b z) = selfCorrelation f (a-b):=by
   unfold selfCorrelation
   apply Fintype.sum_equiv (Equiv.addLeft (t+b))
   intro z
   change f (t+a+z)*f (t+b+z)=f (t+b+z+(a-b))*f (t+b+z)
   rw [show t+b+z+(a-b)=t+a+z by abel]
 have rg' (a b:G):(∑ z,H a z*H b z) = selfCorrelation g (a-b):=by
   unfold selfCorrelation
   apply Fintype.sum_equiv ((Equiv.addLeft a).trans (Equiv.neg G))
   intro z
   change g (-(a+z))*g (-(b+z))=g (-(a+z)+(a-b))*g (-(a+z))
   rw [show -(a+z)+(a-b) = -(b+z) by abel,mul_comm]
 have h:=decouple_moments w w F H p
 simp_rw [mix,lf,rg'] at h
 simpa only [difference_pairing w (fun x => massConv f g (t+x)^p),
   difference_pairing w (fun x => selfCorrelation f x^p),
   difference_pairing w (fun x => selfCorrelation g x^p)] using h
theorem local_mixed_to_unbalanced (w f g:G→ℝ) (t:G) {p:ℕ} (hp:0<p)
   (hev:Even p) {ε:ℝ} (hε:0<ε) (hε₁:ε≤1)
   (hlarge:ε^p ≤ ∑ x,selfCorrelation w x * |massConv f g (t+x)|^p) :
   ∃ J:G→ℝ,(J=f∨J=g) ∧ ∃ q:ℕ,0<q∧Even q∧(q:ℝ)≤3*p/ε ∧
     (1+ε/8)^q ≤ ∑ x,selfCorrelation w x*(selfCorrelation J x+1)^q:=by
 simp_rw [hev.pow_abs] at hlarge
 have h:=hlarge.trans (translated_convolution_decoupling w f g t p)
 have pick (J:G→ℝ) (hj:J=f∨J=g)
     (hmom:ε^p ≤ ∑ x,selfCorrelation w x * selfCorrelation J x^p) :
     ∃ J:G→ℝ,(J=f∨J=g) ∧ ∃ q:ℕ,0<q∧Even q∧(q:ℝ)≤3*p/ε ∧
       (1+ε/8)^q ≤ ∑ x,selfCorrelation w x*(selfCorrelation J x+1)^q:=by
   refine ⟨J,hj,unbalance_even_moment (selfCorrelation w) (selfCorrelation J) hε hε₁ hp hev
     (fun j => ?_) (by simpa only [hev.pow_abs] using hmom)⟩
   exact correlation_moment_nonneg J w j
 obtain hf | hg:=le_max_iff.mp h
 · exact pick f (Or.inl rfl) hf
 · exact pick g (Or.inr rfl) hg
end Erdos787Beker
namespace Erdos787Beker
open Finset
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise NNReal
noncomputable def momentRankBudget (a b ε:ℝ) (p r:ℕ):ℕ :=
 let q:=⌈1+Real.log (8/a^p)⌉₊
 let k:=⌈64*(q:ℝ)/((((ε/16)/r)/Real.exp 1)/2)^2⌉₊
 ⌈8*(1+Real.log 4+k*Real.log (8/b^p))⌉₊+1
private theorem sampleDimension_le_moment {G:Type*} (S V:Finset G) (hS:S.Nonempty)
   (hV:V.Nonempty) {ε K a b:ℝ} (ha:0<a) (ha₁:a≤1) (hb:0<b)
   (hK:1≤K) (p r:ℕ) (hsize:(S.card:ℝ)/V.card≤8/a^p) (hK':K≤8/b^p)
   (hb₁:b≤1):sampleDimensionBound S V (ε/16) K r ≤ momentRankBudget a b ε p r:=by
 have hv:0<(V.card:ℝ):=Nat.cast_pos.mpr hV.card_pos
 have hs:0<(S.card:ℝ):=Nat.cast_pos.mpr hS.card_pos
 have hr:(min 1 ((V.card:ℝ)/S.card))⁻¹≤8/a^p:=by
   by_cases hh:1≤(V.card:ℝ)/S.card
   · rw [min_eq_left hh,inv_one,le_div_iff₀ (pow_pos ha _)]
     linarith [pow_le_one₀ ha.le ha₁ (n:=p)]
   · simpa [min_eq_right (le_of_not_ge hh),inv_div] using hsize
 have hp₁:1≤8/b^p:=(le_div_iff₀ (pow_pos hb _)).mpr (by linarith [pow_le_one₀ hb.le hb₁ (n:=p)])
 have hklog:=Real.log_le_log (zero_lt_one.trans_le hK) hK'
 have hq:=Real.log_le_log (inv_pos.mpr (lt_min zero_lt_one (div_pos hv hs))) hr
 unfold sampleDimensionBound momentRankBudget almostPeriodSamples
 dsimp only
 apply Nat.add_le_add_right
 apply Nat.ceil_mono
 have hlogK:=Real.log_nonneg hK
 gcongr
theorem density_increment_of_difference_moment {P:ℕ} [NeZero P]
   (B₁ B₂:BohrSet (ZMod P)) (hreg₁:B₁.Regular) (hreg₂:B₂.Regular)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B₁.rank 1:ℕ):ℝ≥0))
   (hnarrow:B₂.carrier⊆(B₁.dilate τ).carrier)
   (A B:Finset (ZMod P)) (hA:A.Nonempty) (hB:B.Nonempty)
   {ε m:ℝ} (hε:0<ε) (hε₁:ε≤1) (hm:0 < m)
   (ha₁:(A.card:ℝ)*m≤1) (hb₁:(B.card:ℝ)*m≤1)
   (p:ℕ) (hp:(1-ε/8)^p≤ε/32)
   (hmom:B₁.carrier.card*(B₂.carrier.card:ℝ)*((1+ε)*m)^p ≤
     ∑ e∈B₁.carrier ×ˢ B₂.carrier,differenceMass A B (e.1-e.2)^p)
   (ρ:ℝ≥0) (hρ:ρ≤1) (hwidth:∀ γ∈B₂.frequencies,ρ≤B₂.width γ) :
   let ν:=(ε*m*Real.sqrt ((A.card:ℝ)*B.card)/64).toNNReal
   let d':=momentRankBudget (A.card*m) (B.card*m) ε p (smoothingLength ν)
   ∃ (D:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P)) (ρ':ℝ≥0),
     D.card≤d' ∧ R.Regular∧R.frequencies=B₂.frequencies∪D ∧
     (∀ γ,R.width γ=ρ') ∧
     ρ*ν/(80000000*(max B₂.rank 1:ℕ)^3*(2*(d':ℝ≥0)+1))≤ρ' ∧
     ∃ x,(1+ε/2)*m ≤ massConv (uniformMass A) (uniformMass R.carrier) x:=by
 classical
 intro ν d'
 have ha:0<(A.card:ℝ):=Nat.cast_pos.mpr hA.card_pos
 have hb:0<(B.card:ℝ):=Nat.cast_pos.mpr hB.card_pos
 have hb₁':0<(B₁.carrier.card:ℝ):=Nat.cast_pos.mpr B₁.carrier_nonempty.card_pos
 have hb₂':0<(B₂.carrier.card:ℝ):=Nat.cast_pos.mpr B₂.carrier_nonempty.card_pos
 obtain ⟨U,hU,V,hV,S,hS,hl,hr,hconc,hsp⟩:=sift_difference_moment A B B₁.carrier B₂.carrier
   hA hB B₁.carrier_nonempty B₂.carrier_nonempty hm hε hε₁ p hp hmom
 have hu:0<(U.card:ℝ):=lt_trans (by positivity) hl
 have hv:0<(V.card:ℝ):=lt_trans (by positivity) hr
 have hsf:S.Nonempty:=by
   by_contra! H
   simp [H] at hconc
   linarith
 have hsum:=B₁.difference_size_le_two hreg₁ B₂.carrier S hτ hnarrow hS
 have hamb:m*Real.sqrt ((A.card:ℝ)*B.card)≤1:=by
   rw [← Real.sqrt_sq hm.le,← Real.sqrt_mul (sq_nonneg _)]
   apply Real.sqrt_le_one.mpr
   nlinarith only [mul_le_one₀ ha₁ (mul_pos hb hm).le hb₁]
 have hsub:-V⊆B₂.carrier:=by
   intro x hx
   obtain ⟨y,hy,rfl⟩:=Finset.mem_neg.mp hx
   exact BohrSet.neg_mem_iff.mpr (hV hy)
 obtain ⟨D,R,w,hD,hreg,hF,hw,hwidth',hgain⟩:=asymmetric_bohr_increment B₂ hreg₂ A B
   (-V) U S hA hB (by simpa using card_pos.mp (Nat.cast_pos.mp hv)) hsub
   (card_pos.mp (Nat.cast_pos.mp hu)) hm hε hε₁ hamb hconc hsp ρ hρ hwidth
 have hK:1≤2*B₂.carrier.card/((-V).card:ℝ):=by
   rw [card_neg,le_div_iff₀ hv]
   linarith [show (V.card:ℝ)≤B₂.carrier.card from Nat.cast_le.mpr (card_le_card hV)]
 have hM:=sampleDimension_le_moment (ε:=ε) (-S) U (by simpa using hsf) (card_pos.mp (Nat.cast_pos.mp hu))
   (mul_pos ha hm) ha₁ (mul_pos hb hm) hK p (smoothingLength ν) (by
     rw [card_neg,div_le_div_iff₀ hu (pow_pos (mul_pos ha hm) _)]
     linarith [mul_le_mul_of_nonneg_right hsum (pow_pos (mul_pos ha hm) p).le])
   (by rw [card_neg,div_le_div_iff₀ hv (pow_pos (mul_pos hb hm) _)]; linarith) hb₁
 refine ⟨D,R,w,hD.trans hM,hreg,hF,hw,le_trans ?_ hwidth',hgain⟩
 dsimp only [d']
 gcongr
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise NNReal
theorem differenceMass_shift {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
   (A B:Finset G) (s z:G):differenceMass A (s +ᵥ B) z=differenceMass A B (z+s):=by
 classical
 unfold differenceMass
 symm
 apply Fintype.sum_equiv (Equiv.addLeft s)
 intro x
 change uniformMass B x*uniformMass A (x+(z+s)) =
   uniformMass (s +ᵥ B) (s+x)*uniformMass A (s+x+z)
 have hmem:s+x ∈ s +ᵥ B↔x∈B:=by
   rw [mem_vadd_finset]
   constructor
   · rintro ⟨y,hy,h⟩; exact add_left_cancel h ▸ hy
   · intro h; exact ⟨x,h,rfl⟩
 rw [show x+(z+s)=s+x+z by abel]
 simp [uniformMass,hmem]
theorem sifting_power_threshold {ε:ℝ} (hε:0<ε) (hε₁:ε≤1) (p:ℕ)
   (hp:8*Real.log (32/ε)≤p*ε):(1-ε/8)^p≤ε/32:=by
 calc
   _≤(Real.exp (-ε/8))^p:=by
     apply pow_le_pow_left₀ (by linarith)
     linarith [Real.add_one_le_exp (-ε/8)]
   _=Real.exp ((p:ℝ)*(-ε/8)):=(Real.exp_nat_mul _ _).symm
   _≤Real.exp (-Real.log (32/ε)):=Real.exp_le_exp.mpr (by linarith)
   _=_:=by rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
theorem density_increment_of_shifted_difference_moment {P:ℕ} [NeZero P]
   (B₁ B₂:BohrSet (ZMod P)) (hreg₁:B₁.Regular) (hreg₂:B₂.Regular)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B₁.rank 1:ℕ):ℝ≥0))
   (hnarrow:B₂.carrier⊆(B₁.dilate τ).carrier)
   (A B:Finset (ZMod P)) (hA:A.Nonempty) (hB:B.Nonempty)
   {ε m:ℝ} (hε:0<ε) (hε₁:ε≤1) (hm:0 < m)
   (ha₁:(A.card:ℝ)*m≤1) (hb₁:(B.card:ℝ)*m≤1)
   (t:ZMod P) (p:ℕ) (hp:8*Real.log (32/ε)≤p*ε)
   (hmom:B₁.carrier.card*(B₂.carrier.card:ℝ)*((1+ε)*m)^p ≤
     ∑ e∈B₁.carrier ×ˢ B₂.carrier,differenceMass A B (e.1-e.2+t)^p)
   (ρ:ℝ≥0) (hρ:ρ≤1) (hwidth:∀ γ∈B₂.frequencies,ρ≤B₂.width γ) :
   let ν:=(ε*m*Real.sqrt ((A.card:ℝ)*B.card)/64).toNNReal
   let d':=momentRankBudget (A.card*m) (B.card*m) ε p (smoothingLength ν)
   ∃ (D:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P)) (ρ':ℝ≥0),
     D.card≤d' ∧ R.Regular∧R.frequencies=B₂.frequencies∪D ∧
     (∀ γ,R.width γ=ρ') ∧
     ρ*ν/(80000000*(max B₂.rank 1:ℕ)^3*(2*(d':ℝ≥0)+1))≤ρ' ∧
     ∃ x,(1+ε/2)*m ≤ massConv (uniformMass A) (uniformMass R.carrier) x:=by
 classical
 have hBt:(t +ᵥ B).Nonempty:=by simpa using hB
 have hb₁':(((t +ᵥ B).card:ℝ)*m)≤1:=by simpa using hb₁
 have H:=density_increment_of_difference_moment B₁ B₂ hreg₁ hreg₂ hτ hnarrow A (t +ᵥ B)
   hA hBt hε hε₁ hm ha₁ hb₁' p (sifting_power_threshold hε hε₁ p hp)
   (by simpa only [differenceMass_shift] using hmom) ρ hρ hwidth
 simpa only [card_vadd_finset] using H
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise NNReal
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem local_window_translate (B:BohrSet G) (hB:B.Regular)
   (δ:ℝ≥0) (k:ℕ) (hk:(k:ℝ≥0)*δ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (ν h:G→ℝ) (hν:∀ x,0≤ν x) (hν₁:∑ x,ν x=1)
   (hsupp:∀ x,ν x ≠ 0→x∈k • (B.dilate δ).carrier) (hh:∀ x,0≤h x) :
   ∃ t,∑ x∈B.carrier,h x≤2*(B.carrier.card:ℝ)*∑ x,ν x*h (t+x):=by
 let W:=(B.dilate (1+k*δ)).carrier
 have hdom (x:G):uniformMass B.carrier x≤2 * massConv ν (uniformMass W) x:=by
   rw [massConv_comm]
   exact B.uniformMass_le_two_conv hB δ k hk ν hν hν₁ hsupp x
 obtain ⟨t,ht⟩:=exists_translate_of_mass_le_conv _ _ _ h hh (uniformMass_nonneg W)
   (sum_uniformMass (B.dilate _).carrier_nonempty) hdom
 have hs:(∑ x,h x*uniformMass B.carrier x) =
     (∑ x∈B.carrier,h x)/(B.carrier.card:ℝ):=by
   simp only [uniformMass,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,div_eq_mul_inv,sum_mul]
 have he:(∑ x,h x*ν (x-t)) = ∑ x,ν x*h (t+x):=by
   symm
   apply Fintype.sum_equiv (Equiv.addLeft t)
   intro x
   simp [mul_comm]
 rw [hs,he] at ht
 refine ⟨t,?_⟩
 linarith [(div_le_iff₀ (Nat.cast_pos.mpr B.carrier_nonempty.card_pos:0<(B.carrier.card:ℝ))).mp ht]
omit [DecidableEq G] in
private theorem correlation_probability (w:G→ℝ) (hw:∀ x,0≤w x) (h₁:∑ x,w x=1) :
   (∀ x,0 ≤ selfCorrelation w x) ∧ ∑ x,selfCorrelation w x=1:=by
 refine ⟨fun x => sum_nonneg fun t _ => mul_nonneg (hw _) (hw _),?_⟩
 simpa [← sum_mul,← mul_sum,h₁] using difference_pairing w (fun _ => 1)
theorem BohrSet.unbalanced_of_local_moment (B:BohrSet G) (hB:B.Regular)
   (δ:ℝ≥0) (k:ℕ) (hk:(k:ℝ≥0)*δ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (w f g:G→ℝ) (hw:∀ x,0≤w x) (hw₁:∑ x,w x=1)
   (hsupp:∀ x,selfCorrelation w x ≠ 0→x∈k • (B.dilate δ).carrier)
   {ε:ℝ} (hε:0<ε) (hε₁:ε≤1) {p:ℕ} (hp:0<p) (hev:Even p)
   (hlarge:2*B.carrier.card*ε^p ≤ ∑ x∈B.carrier,|massConv f g x|^p) :
   ∃ J:G→ℝ,(J=f∨J=g) ∧ ∃ q:ℕ,0<q∧Even q∧(q:ℝ)≤3*p/ε ∧
     (1+ε/8)^q ≤ ∑ x,selfCorrelation w x*(selfCorrelation J x+1)^q:=by
 obtain ⟨hν,hν₁⟩:=correlation_probability w hw hw₁
 obtain ⟨t,ht⟩:=local_window_translate B hB δ k hk _ _ hν hν₁ hsupp
   (fun x => pow_nonneg (abs_nonneg (massConv f g x)) p)
 exact local_mixed_to_unbalanced w f g t hp hev hε hε₁
   (le_of_mul_le_mul_left (hlarge.trans ht)
     (mul_pos (by norm_num) (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)))
private theorem remove_moment_error {X:Type*} [Fintype X] (w f g:X→ℝ)
   (hw:∀ x,0≤w x) (h₁:∑ x,w x=1) 
   {a e:ℝ} (ha:0<a) (he:0≤e) {q:ℕ} (hq:Even q)
   (hd:∀ x,w x ≠ 0 → |f x| ≤ g x+e)
   (hm:(a+e)^q ≤ ∑ x,w x*f x^q):a^q ≤ ∑ x,w x*g x^q:=by
 let u:=a/(a+e)
 let v:=e/(a+e)
 have hp:0<a+e:=by positivity
 have hu:0<u:=div_pos ha hp
 have hv:0≤v:=div_nonneg he hp.le
 have huv:u+v=1:=by dsimp [u,v]; field_simp
 have hpt (x:X):w x*(f x/(a+e))^q≤w x*(u*(g x/a)^q+v):=by
   by_cases hx:w x=0
   · simp [hx]
   apply mul_le_mul_of_nonneg_left _ (hw x)
   have H:=(hq.convexOn_pow (𝕜:=ℝ)).2 (Set.mem_univ (g x/a)) (Set.mem_univ 1) hu.le hv huv
   simp only [smul_eq_mul,one_pow,mul_one] at H
   have heq:u*(g x/a)+v=(g x+e)/(a+e):=by dsimp [u,v]; field_simp
   rw [heq] at H
   apply le_trans _ H
   rw [← hq.pow_abs (f x/(a+e)),abs_div,abs_of_pos hp]
   exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hd x hx) hp.le) _
 have hs:=sum_le_sum (s:=(univ:Finset X)) (fun x _ => hpt x)
 have hx (x:X):w x*(u*(g x/a)^q+v)=u*((w x*g x^q)/a^q)+w x*v:=by rw [div_pow]; ring
 simp_rw [hx,div_pow,← mul_div_assoc] at hs
 rw [← sum_div,sum_add_distrib,← sum_div,← mul_sum,← sum_mul,h₁,one_mul,mul_div_assoc] at hs
 have hlow:1≤(∑ x,w x*f x^q)/(a+e)^q:=(one_le_div (pow_pos hp _)).mpr hm
 have hh:1≤(∑ x,w x*g x^q)/a^q:=by
   by_contra! h
   linarith [mul_lt_mul_of_pos_left h hu]
 exact (one_le_div (pow_pos ha _)).mp hh
private noncomputable def localCentered (B:BohrSet G) (A:Finset G) (x:G):ℝ :=
 Real.sqrt B.carrier.card*(uniformMass A x - uniformMass B.carrier x)
private theorem localCentered_conv (B:BohrSet G) (A D:Finset G) (x:G) :
   massConv (localCentered B A) (localCentered B D) x =
     B.carrier.card * massConv (uniformMass A-uniformMass B.carrier)
       (uniformMass D-uniformMass B.carrier) x:=by
 simp only [massConv,localCentered,Pi.sub_apply,mul_sum]
 apply sum_congr rfl
 intro t _
 rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
private theorem localCentered_reflect (B:BohrSet G) (A:Finset G) (t:G) :
   localCentered B (-A) (-t)=localCentered B A t:=by
 simp [localCentered,uniformMass]
private theorem localCentered_corr (B:BohrSet G) (A:Finset G) (x:G) :
   selfCorrelation (localCentered B A) x = massConv (localCentered B A) (localCentered B (-A)) x:=by
 unfold selfCorrelation massConv
 apply Fintype.sum_equiv (Equiv.neg G)
 intro t
 simp [localCentered_reflect,add_comm]
private theorem difference_eq_reflected_conv (A D:Finset G) (x:G) :
   differenceMass A D x = massConv (uniformMass A) (uniformMass (-D)) x:=by
 unfold differenceMass massConv
 apply Fintype.sum_equiv (Equiv.neg G)
 intro t
 simp [uniformMass,add_comm,mul_comm]
theorem BohrSet.uncenter_diagonal_moment (B:BohrSet G) (hB:B.Regular)
   (A:Finset G) (ha:A.Nonempty) (hA:A⊆B.carrier)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (w:G→ℝ) (hw:∀ x,0≤w x) (h₁:∑ x,w x=1)
   (hs:∀ x,w x ≠ 0→x∈(B.dilate τ).carrier)
   {a e:ℝ} (ha₀:0<a) (he:0≤e)
   (hb:B.carrier.card*(200*((max B.rank 1:ℕ):ℝ)*τ)*
     ((A.card:ℝ)⁻¹+(A.card:ℝ)⁻¹+(B.carrier.card:ℝ)⁻¹)≤e)
   {q:ℕ} (hq:Even q)
   (hm:(a+e)^q ≤ ∑ x,w x*(selfCorrelation (localCentered B A) x+1)^q) :
   a^q ≤ ∑ x,w x*(B.carrier.card*differenceMass A A x)^q:=by
 have hc:0<(B.carrier.card:ℝ):=Nat.cast_pos.mpr B.carrier_nonempty.card_pos
 have hnn (x:G):0≤B.carrier.card*differenceMass A A x :=
   mul_nonneg hc.le (sum_nonneg fun _ _ => mul_nonneg (uniformMass_nonneg _ _) (uniformMass_nonneg _ _))
 apply remove_moment_error w _ _ hw h₁ ha₀ he hq _ hm
 intro x hx
 have hn:-A⊆B.carrier:=fun y hy => BohrSet.neg_mem_iff.mp (hA (by simpa using hy:-y∈A))
 have h:=B.centering_error hB ha (by simpa using ha:(-A).Nonempty) hA hn hτ (hs x hx)
 rw [card_neg] at h
 have H:=mul_le_mul_of_nonneg_left h hc.le
 have habs (z:ℝ):B.carrier.card * |z| = |B.carrier.card*z|:=by rw [abs_mul,abs_of_pos hc]
 rw [habs] at H
 have hdiff:|B.carrier.card*differenceMass A A x - (selfCorrelation (localCentered B A) x+1)| ≤ e:=by
   rw [difference_eq_reflected_conv,localCentered_corr,localCentered_conv]
   calc _=_:=congrArg abs (by rw [mul_sub,mul_sub,mul_inv_cancel₀ hc.ne']; ring :
       _=B.carrier.card*(_ - (B.carrier.card:ℝ)⁻¹ - _))
        _≤_:=H
        _≤_:=by linarith only [hb]
 calc _ = |B.carrier.card*differenceMass A A x -
             (B.carrier.card*differenceMass A A x-(selfCorrelation (localCentered B A) x+1))|:=by ring_nf
      _≤_:=(abs_sub _ _).trans (by rw [abs_of_nonneg (hnn x)]; linarith only [hdiff])
private theorem difference_window_support (D:BohrSet G) (U V:Finset G) (δ:ℝ≥0)
   (hU:U⊆(D.dilate δ).carrier) (hV:V⊆(D.dilate δ).carrier) :
   let w:=massConv (uniformMass (-V)) (uniformMass U)
   ∀ x,selfCorrelation w x ≠ 0→x∈(D.dilate (4*δ)).carrier:=by
 intro w
 have supp (z:G) (hz:w z ≠ 0):z∈(D.dilate (δ+δ)).carrier:=by
   obtain ⟨t,_,ht⟩:=exists_ne_zero_of_sum_ne_zero (s:=univ)
     (f:=fun t => uniformMass (-V) (z-t)*uniformMass U t) hz
   have hu:t∈U:=by by_contra h; simp [uniformMass,h] at ht
   have hv:z-t ∈ -V:=by by_contra h; simp [uniformMass,h] at ht
   have hm:-(z-t)∈V:=by simpa using hv
   have hz':z-t∈(D.dilate δ).carrier:=BohrSet.neg_mem_iff.mp (hV hm)
   simpa only [sub_add_cancel] using BohrSet.add_mem_dilate hz' (hU hu)
 intro x hx
 obtain ⟨t,_,ht⟩:=exists_ne_zero_of_sum_ne_zero (s:=univ) (f:=fun t => w (t+x)*w t) hx
 have hh:=BohrSet.sub_mem_dilate (supp _ (left_ne_zero_of_mul ht)) (supp _ (right_ne_zero_of_mul ht))
 simpa only [add_sub_cancel_left,show δ+δ+(δ+δ)=4*δ by ring] using hh
omit [DecidableEq G] in
private theorem translate_from_correlation (w f:G→ℝ) (hw:∀ x,0≤w x) (h₁:∑ x,w x=1) :
   ∃ t,∑ x,selfCorrelation w x*f x ≤ ∑ x,w x*f (x+t):=by
 classical
 let F (b:G):=∑ a,w a*f (a-b)
 obtain ⟨b,_,hb⟩:=exists_max_image univ F univ_nonempty
 refine ⟨-b,?_⟩
 rw [difference_pairing,sum_comm]
 calc _ = ∑ y,w y*F y:=by
        simp only [F,mul_sum]; apply sum_congr rfl; intro y _
        apply sum_congr rfl; intro a _; ring
      _ ≤ ∑ y,w y*F b:=sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hb y hy) (hw y)
      _=_:=by rw [← sum_mul,h₁,one_mul]; simp only [F,sub_eq_add_neg]
private theorem two_moment_lifting {X:Type*} (C D:Finset X) (hc:C.Nonempty)
   (hCD:C⊆D) (f:X→ℝ) {p:ℕ} (he:Even p) {a:ℝ} (ha:0≤a)
   (hsize:2*(D.card:ℝ)≤(5/4:ℝ)^p*C.card)
   (hmean:C.card*((5/4)*a) ≤ |∑ x∈C,f x|) :
   2*D.card*a^p ≤ ∑ x∈D,|f x|^p:=by
 have hcp:0<(C.card:ℝ):=Nat.cast_pos.mpr hc.card_pos
 have hw:∑ _x∈C,(C.card:ℝ)⁻¹=1:=by simp [hcp.ne']
 have H:=Real.pow_arith_mean_le_arith_mean_pow_of_even C (fun _ => (C.card:ℝ)⁻¹) f
   (fun _ _ => by positivity) hw he
 simp only [← div_eq_inv_mul,← sum_div] at H
 have hl:(5/4)*a ≤ |(∑ x∈C,f x)/C.card|:=by
   rw [abs_div,abs_of_pos hcp,le_div_iff₀ hcp]; linarith only [hmean]
 have hh:=(pow_le_pow_left₀ (by positivity) hl p).trans (by simpa only [he.pow_abs] using H)
 rw [mul_pow,le_div_iff₀ hcp] at hh
 calc _≤((5/4:ℝ)^p*C.card)*a^p:=mul_le_mul_of_nonneg_right hsize (pow_nonneg ha _)
      _=_:=mul_right_comm _ _ _
      _≤_:=hh
      _≤_:=by simp_rw [he.pow_abs]; exact sum_le_sum_of_subset_of_nonneg hCD (fun x _ _ => he.pow_nonneg _)
theorem BohrSet.shifted_moment_of_local_discrepancy (B D:BohrSet G)
   (hB:B.Regular) (hD:D.Regular) (A₁ A₂ C U V:Finset G)
   (ha₁:A₁.Nonempty) (ha₂:A₂.Nonempty) (hc:C.Nonempty)
   (hu:U.Nonempty) (hv:V.Nonempty) (hA₁:A₁⊆B.carrier) (hA₂:A₂⊆B.carrier)
   (hC:C⊆D.carrier) (τ δ:ℝ≥0)
   (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) (hDB:D.carrier⊆(B.dilate τ).carrier)
   (hδ:4*δ≤1/(100*(max D.rank 1:ℕ):ℝ≥0))
   (hU:U⊆(D.dilate δ).carrier) (hV:V⊆(D.dilate δ).carrier)
   {ε:ℝ} (hε:0<ε) (hε₁:ε≤1) {p:ℕ} (hp:0<p) (hev:Even p)
   (hsize:2*(D.carrier.card:ℝ)≤(5/4:ℝ)^p*C.card)
   (hsmall:∀ A ∈ [A₁,A₂],B.carrier.card*(200*((max B.rank 1:ℕ):ℝ)*τ)*
     ((A.card:ℝ)⁻¹+(A.card:ℝ)⁻¹+(B.carrier.card:ℝ)⁻¹)≤ε/32)
   (hgap:C.card*(ε/(B.carrier.card:ℝ)) ≤ |∑ x∈C,(massConv (uniformMass A₁)
     (uniformMass A₂) x - (B.carrier.card:ℝ)⁻¹)|) :
   ∃ A ∈ [A₁,A₂],∃ q:ℕ,0<q∧Even q∧(q:ℝ)≤4*p/ε ∧ ∃ t:G,
     U.card*(V.card:ℝ)*((1+ε/16)/B.carrier.card)^q ≤
       ∑ e∈U ×ˢ V,differenceMass A A (e.1-e.2+t)^q:=by
 let n:ℝ:=B.carrier.card
 have hn:0<n:=Nat.cast_pos.mpr B.carrier_nonempty.card_pos
 let g (x:G):=n*(massConv (uniformMass A₁) (uniformMass A₂) x - n⁻¹)
 let f:=massConv (localCentered B A₁) (localCentered B A₂)
 have hdist (x:G) (hx:x∈C):|g x-f x| ≤ ε/32:=by
   dsimp only [g,f]
   rw [localCentered_conv,← mul_sub,abs_mul,abs_of_pos hn]
   have H:=mul_le_mul_of_nonneg_left (B.centering_error hB ha₁ ha₂ hA₁ hA₂ hτ (hDB (hC hx))) hn.le
   dsimp only [n] at *
   linarith only [H,hsmall A₁ (by simp),hsmall A₂ (by simp)]
 have hmean:C.card*ε ≤ |∑ x∈C,g x|:=by
   simp only [g,← mul_sum,abs_mul,abs_of_pos hn]
   have H:=mul_le_mul_of_nonneg_left hgap hn.le
   calc _=n*(C.card*(ε/n)):=by field_simp
        _≤_:=H
 have he:|∑ x∈C,g x - ∑ x∈C,f x| ≤ C.card*(ε/32):=by
   rw [← sum_sub_distrib]
   exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hdist).trans_eq (by simp))
 have hl:=two_moment_lifting C D.carrier hc hC f hev (by positivity:0≤3*ε/4)
   hsize (by
     have htri:=abs_add_le ((∑ x∈C,g x) - ∑ x∈C,f x) (∑ x∈C,f x)
     rw [sub_add_cancel] at htri
     linarith only [htri,he,hmean,mul_nonneg (Nat.cast_nonneg C.card (α:=ℝ)) hε.le])
 let w:=massConv (uniformMass (-V)) (uniformMass U)
 have pw:=massConv_probability _ _ (uniformMass_nonneg (-V)) (uniformMass_nonneg U)
   (sum_uniformMass (by simpa using hv:(-V).Nonempty)) (sum_uniformMass hu)
 have supp:=difference_window_support D U V δ hU hV
 obtain ⟨J,hJ,q,hq,he,hbq,hdiag⟩:=D.unbalanced_of_local_moment hD (4*δ) 1
   (by simpa using hδ) w _ _ pw.1 pw.2 (by simpa using supp)
   (by positivity:0<3*ε/4) (by linarith) hp hev hl
 have hex:∃ A ∈ [A₁,A₂],A.Nonempty∧A⊆B.carrier∧J=localCentered B A:=by
   rcases hJ with h|h
   · exact ⟨A₁,by simp,ha₁,hA₁,h⟩
   · exact ⟨A₂,by simp,ha₂,hA₂,h⟩
 obtain ⟨A,hA,ha,hAB,rfl⟩:=hex
 have hδ₁:4*δ≤1:=hδ.trans (by
   apply div_le_self (by norm_num)
   have:(1:ℝ≥0)≤((max D.rank 1:ℕ):ℝ≥0):=by exact_mod_cast le_max_right D.rank 1
   linarith)
 have hs (x:G) (hx:selfCorrelation w x ≠ 0):x∈(B.dilate τ).carrier:=by
   apply hDB
   simpa using BohrSet.carrier_mono hδ₁ (supp x hx)
 obtain ⟨hnn,hmass⟩:=correlation_probability w pw.1 pw.2
 have H:=B.uncenter_diagonal_moment hB A ha hAB hτ _ hnn hmass hs
   (by positivity:0<1+ε/16) (by positivity:0≤ε/32) (hsmall A hA) he (by convert hdiag using 1; ring)
 obtain ⟨t,ht⟩:=translate_from_correlation w (fun x => (n*differenceMass A A x)^q) pw.1 pw.2
 refine ⟨A,hA,q,hq,he,by convert hbq using 1; ring,t,?_⟩
 have H':=H.trans ht
 have E:=difference_distribution U V (fun z => (n*differenceMass A A (z+t))^q)
 simp only [mul_pow] at E
 rw [show (∑ x,w x*(n*differenceMass A A (x+t))^q) =
   ∑ x,(n*differenceMass A A (x+t))^q*w x by apply sum_congr rfl; intro; intros; ring] at H'
 simp only [mul_pow] at H'
 rw [E,← mul_sum,le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hu.card_pos) (Nat.cast_pos.mpr hv.card_pos))] at H'
 rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hn _)]
 simpa only [mul_comm] using H'
end Erdos787Beker
namespace Erdos787Beker.BohrSet
open scoped NNReal
theorem regular_scale_sequence {G:Type*} [Fintype G] [AddCommGroup G]
   (B:BohrSet G) (lam:ℝ≥0) :
   ∃ r:ℕ→ℝ≥0,r 0=1∧(∀ i,(B.dilate (r (i+1))).Regular) ∧
     ∀ i j:ℕ,(lam/2)^j*r i≤r (i+j)∧r (i+j)≤lam^j*r i:=by
 have step (s:ℝ≥0):∃ u,(lam/2)*s≤u∧u≤lam*s∧(B.dilate u).Regular:=by
   obtain ⟨a,ha,ha₁,h⟩:=(B.dilate (lam*s)).exists_regular_dilate
   refine ⟨a*(lam*s),?_,mul_le_of_le_one_left zero_le ha₁,by simpa using h⟩
   calc (lam/2)*s=(1/2)*(lam*s):=by ring
        _≤_:=by gcongr
 choose f hlo hhi hreg using step
 let r (i:ℕ):ℝ≥0:=f^[i] 1
 have next (i:ℕ):r (i+1)=f (r i):=Function.iterate_succ_apply' f i 1
 refine ⟨r,rfl,fun i => next i ▸ hreg _,?_⟩
 intro i j
 induction j with
 | zero => simp
 | succ j ih =>
   simp only [Nat.add_succ i j,show r (i+j).succ=f (r (i+j)) from next _,pow_succ]
   constructor
   · calc _=(lam/2)*((lam/2)^j*r i):=by ring
          _≤(lam/2)*r (i+j):=by gcongr; exact ih.1
          _≤_:=hlo _
   · calc _≤lam*r (i+j):=hhi _
          _≤lam*(lam^j*r i):=by gcongr; exact ih.2
          _=_:=by ring
end Erdos787Beker.BohrSet
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def translatedDensity (A T:Finset G) (x:G):ℝ :=
 ∑ y,uniformMass T y*(if x+y∈A then 1 else 0)
theorem translatedDensity_eq_card (A T:Finset G) (x:G) :
   translatedDensity A T x=((T.filter (fun y => x+y∈A)).card:ℝ)/T.card:=by
 unfold translatedDensity
 simp only [uniformMass,mul_ite,mul_one,mul_zero,← sum_filter]
 rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
 congr 3
 ext y
 simp [and_comm]
private theorem mean_translatedDensity (B:BohrSet G) (hB:B.Regular)
   (A T:Finset G) (ha:A.Nonempty) (ht:T.Nonempty) (hA:A⊆B.carrier)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) (hT:T⊆(B.dilate τ).carrier) :
   (A.card:ℝ)/B.carrier.card - 200*((max B.rank 1:ℕ):ℝ)*τ ≤
     ∑ x,uniformMass B.carrier x*translatedDensity A T x:=by
 let f (y:G):=∑ x,uniformMass B.carrier x*(if x+y∈A then (1:ℝ) else 0)
 have hp:0<(A.card:ℝ):=Nat.cast_pos.mpr ha.card_pos
 have hpoint (y:G) (hy:y∈T) :
     (A.card:ℝ)/B.carrier.card-200*((max B.rank 1:ℕ):ℝ)*τ≤f y:=by
   have hid:f y=A.card*massConv (uniformMass B.carrier) (uniformMass A) y:=by
     simp only [f,massConv,mul_sum]
     apply Fintype.sum_equiv (Equiv.addRight y)
     intro x
     change _=A.card*(uniformMass B.carrier (y-(x+y))*uniformMass A (x+y))
     rw [show y-(x+y) = -x by abel]
     have hneg:uniformMass B.carrier (-x)=uniformMass B.carrier x:=by
       simp only [uniformMass,BohrSet.neg_mem_iff]
     rw [hneg]
     by_cases h:x+y∈A
     · simp only [if_pos h,uniformMass,mul_one]; field_simp
     · simp [uniformMass,h]
   have H:=(abs_le.mp (B.uniformMass_conv_error hB A ha hA hτ (hT hy))).1
   rw [hid,div_eq_mul_inv]
   have hh:=mul_le_mul_of_nonneg_left H hp.le
   field_simp at hh
   simp only [one_div] at hh
   linarith
 have hsum:=sum_le_sum (s:=univ) (fun y _ =>
   show uniformMass T y*((A.card:ℝ)/B.carrier.card-200*((max B.rank 1:ℕ):ℝ)*τ) ≤
     uniformMass T y*f y from by
       by_cases hy:y∈T
       · exact mul_le_mul_of_nonneg_left (hpoint y hy) (uniformMass_nonneg _ _)
       · simp [uniformMass,hy])
 rw [← sum_mul,sum_uniformMass ht,one_mul] at hsum
 apply hsum.trans_eq
 simp only [translatedDensity,f,mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro x _
 apply sum_congr rfl
 intro y _
 ring
theorem BohrSet.simultaneous_translate {I:Type*} [Fintype I] [Nonempty I]
   (B:BohrSet G) (hB:B.Regular) (A:Finset G) (ha:A.Nonempty) (hA:A⊆B.carrier)
   (T:I→Finset G) (ht:∀ i,(T i).Nonempty)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (hT:∀ i,T i⊆(B.dilate τ).carrier) {η:ℝ}
   (hη:200*((max B.rank 1:ℕ):ℝ)*τ≤η) :
   let α:=(A.card:ℝ)/B.carrier.card
   (∃ x,∀ i,|translatedDensity A (T i) x-α| ≤ 2*Fintype.card I*η) ∨
     ∃ x i,α+η≤translatedDensity A (T i) x:=by
 classical
 intro α
 by_cases h:∃ x i,α+η≤translatedDensity A (T i) x
 · exact Or.inr h
 push Not at h
 let d (x:G) (i:I):=α+η-translatedDensity A (T i) x
 have hd (x i):0≤d x i:=sub_nonneg.mpr (h x i).le
 obtain ⟨x,_,hx⟩:=exists_min_image univ (fun x => ∑ i,d x i) univ_nonempty
 have htot:∑ i,d x i≤2*Fintype.card I*η:=by
   calc _ = ∑ y,uniformMass B.carrier y*(∑ i,d x i):=by
              rw [← sum_mul,sum_uniformMass B.carrier_nonempty,one_mul]
        _ ≤ ∑ y,uniformMass B.carrier y*(∑ i,d y i) :=
              sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hx y hy) (uniformMass_nonneg _ _)
        _ = ∑ i,(α+η- ∑ y,uniformMass B.carrier y*translatedDensity A (T i) y):=by
              simp only [mul_sum]
              rw [sum_comm]
              apply sum_congr rfl
              intro i _
              simp only [d,mul_sub,sum_sub_distrib,← sum_mul,sum_uniformMass B.carrier_nonempty,one_mul]
        _ ≤ ∑ _i:I,2*η:=sum_le_sum fun i _ => by
              have hh:=mean_translatedDensity B hB A (T i) ha (ht i) hA hτ (hT i)
              dsimp only [α]
              linarith
        _=_:=by simp; ring
 refine Or.inl ⟨x,fun i => abs_le.mpr ⟨?_,?_⟩⟩
 · have hl:=(single_le_sum (f:=d x) (fun j _ => hd x j) (mem_univ i)).trans htot
   have hn:0≤η:=(by positivity:0≤200*((max B.rank 1:ℕ):ℝ)*(τ:ℝ)).trans hη
   dsimp only [d] at hl
   linarith
 · have hi:(1:ℝ)≤Fintype.card I:=by exact_mod_cast Fintype.card_pos (α:=I)
   have hn:0≤η:=(by positivity:0≤200*((max B.rank 1:ℕ):ℝ)*(τ:ℝ)).trans hη
   nlinarith [mul_le_mul_of_nonneg_right hi hn,h x i]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped BigOperators
theorem moment_of_weighted_graph_gap {X:Type*} [Fintype X] (W J:X→ℝ)
   (p:ℕ) (hp:0<p) (hw:∀ x,0≤W x) (hwmean:(𝔼 x,W x)≤2)
   (hwmax:∀ x,W x≤2^p) {η:ℝ} (hη:0<η)
   (hgap:η ≤ |𝔼 x,W x*J x|) :
   (η/8)^p≤𝔼 x,|J x|^p:=by
 let c:=η/4
 have hc:0<c:=by dsimp [c]; positivity
 let g (x:X):=|J x|/c
 have hg (x):0≤g x:=div_nonneg (abs_nonneg _) hc.le
 have H (x):W x*g x≤W x+2^p*g x^p:=by
   rcases le_total (g x) 1 with h|h
   · exact (mul_le_of_le_one_right (hw x) h).trans
       (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg (hg x) _)))
   · have hh:g x≤g x^p:=by simpa using pow_le_pow_right₀ h hp
     exact (mul_le_mul (hwmax x) hh (hg _) (by positivity)).trans (le_add_of_nonneg_left (hw _))
 have hmean:=expect_le_expect (s:=univ) (fun x _ => H x)
 rw [expect_add_distrib,← mul_expect] at hmean
 have hlow:η≤c*(𝔼 x,W x*g x):=by
   apply hgap.trans
   apply (abs_expect_le univ _).trans_eq
   rw [mul_expect]
   apply expect_congr rfl
   intro x _
   rw [abs_mul,abs_of_nonneg (hw x)]
   dsimp [g]; field_simp
 have hscaled:4≤𝔼 x,W x*g x:=by
   apply le_of_mul_le_mul_left _ hc
   calc c*4=η:=by dsimp [c]; ring
        _≤_:=hlow
 have hl:1≤(2:ℝ)^p*(𝔼 x,g x^p):=by linarith
 have heq:(𝔼 x,g x^p)=(𝔼 x,|J x|^p)/c^p:=by
   simp only [g,div_eq_mul_inv,mul_pow,inv_pow,← expect_mul]
 rw [heq,← mul_div_assoc,le_div_iff₀ (pow_pos hc _),one_mul] at hl
 rw [show η/8=c/2 by dsimp [c]; ring,div_pow,div_le_iff₀ (by positivity)]
 linarith only [hl]
end Erdos787Beker
namespace Erdos787Beker
open Finset
theorem discrepancy_order {b c:ℕ} (hc:0<c) (hcb:c≤b) :
   ∃ p:ℕ,0<p∧Even p∧(p:ℝ)≤2+Real.log (2*b/(c:ℝ))/Real.log (5/4) ∧
     2*(b:ℝ)≤(5/4:ℝ)^p*c:=by
 have hc':0<(c:ℝ):=Nat.cast_pos.mpr hc
 have hr:1<2*b/(c:ℝ):=(lt_div_iff₀ hc').mpr (by linarith [Nat.cast_le (α:=ℝ).mpr hcb])
 let L:=Real.log (2*b/(c:ℝ))
 have hL:0<L:=Real.log_pos hr
 let d:=Real.log (5/4)
 have hd:0<d:=Real.log_pos (by norm_num)
 let q:ℕ:=⌈L/(2*d)⌉₊
 have hq:0<q:=Nat.ceil_pos.mpr (by positivity)
 have hlow:=(div_le_iff₀ (by positivity:0<2*d)).mp (Nat.le_ceil (L/(2*d)))
 have hhi:=Nat.ceil_lt_add_one (by positivity:0≤L/(2*d))
 refine ⟨2*q,by omega,even_two_mul _,?_,?_⟩
 · change ((2*q:ℕ):ℝ)≤2+L/d
   push_cast
   have h:=(lt_div_iff₀ (by positivity:0<2*d)).mp (show (q:ℝ)-1<L/(2*d) by linarith)
   have hh:2*(q:ℝ)-2≤L/d:=(le_div_iff₀ hd).mpr (by linarith only [h])
   linarith only [hh]
 · have H:=Real.exp_le_exp.mpr (show L≤((2*q:ℕ):ℝ)*d by push_cast; linarith only [hlow])
   dsimp only [L,d] at H
   rw [Real.exp_log (by linarith),Real.exp_nat_mul,Real.exp_log (by norm_num)] at H
   exact (div_le_iff₀ hc').mp H
theorem raise_window_moment {X:Type*} (S:Finset X) (hs:S.Nonempty)
   (f:X→ℝ) {a:ℝ} (ha:0≤a) {p:ℕ} (hp:0<p)
   (h:S.card*a^p ≤ ∑ x∈S,f x^p) (L:ℝ) (hL:0<L) :
   ∃ q:ℕ,L≤(q:ℝ)∧(q:ℝ)≤L+2*p∧S.card*a^q ≤ ∑ x∈S,f x^q:=by
 let r:ℕ:=⌈L/(2*p)⌉₊
 have hp':0<(p:ℝ):=Nat.cast_pos.mpr hp
 have h₁:=(div_le_iff₀ (by positivity:0<2*(p:ℝ))).mp (Nat.le_ceil (L/(2*p)))
 have h₂:=Nat.ceil_lt_add_one (by positivity:0≤L/(2*p))
 have h₃:=(lt_div_iff₀ (by positivity:0<2*(p:ℝ))).mp (show (r:ℝ)-1<L/(2*p) by linarith)
 refine ⟨p*(2*r),by push_cast; linarith only [h₁],by push_cast; linarith only [h₃],?_⟩
 have hs':0<(S.card:ℝ):=Nat.cast_pos.mpr hs.card_pos
 have hw:∑ _x∈S,(S.card:ℝ)⁻¹=1:=by simp [hs'.ne']
 have H:=Real.pow_arith_mean_le_arith_mean_pow_of_even S (fun _ => (S.card:ℝ)⁻¹)
   (fun x => f x^p) (fun _ _ => by positivity) hw (even_two_mul r)
 simp only [← div_eq_inv_mul,← sum_div] at H
 have hmean:a^p≤(∑ x∈S,f x^p)/(S.card:ℝ):=(le_div_iff₀ hs').mpr (by linarith only [h])
 have hh:=(le_div_iff₀ hs').mp ((pow_le_pow_left₀ (pow_nonneg ha _) hmean _).trans H)
 simpa only [pow_mul,mul_comm (S.card:ℝ)] using hh
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
private theorem reflected_diagonal (A:Finset G) (x:G) :
   differenceMass (-A) (-A) x=differenceMass A A x:=by
 unfold differenceMass
 apply Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.subRight x))
 intro t
 change _=uniformMass A (-t-x)*uniformMass A (-t-x+x)
 rw [sub_add_cancel,show -t-x = -(t+x) by abel]
 simp [uniformMass,mul_comm]
theorem BohrSet.local_discrepancy_to_difference (B D:BohrSet G)
   (hB:B.Regular) (hD:D.Regular) (A₁ A₂ C U V:Finset G)
   (ha₁:A₁.Nonempty) (ha₂:A₂.Nonempty) (hc:C.Nonempty)
   (hu:U.Nonempty) (hv:V.Nonempty) (hA₁:A₁⊆B.carrier) (hA₂:A₂⊆B.carrier)
   (hC:C⊆D.carrier) (τ δ:ℝ≥0)
   (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0)) (hDB:D.carrier⊆(B.dilate τ).carrier)
   (hδ:4*δ≤1/(100*(max D.rank 1:ℕ):ℝ≥0))
   (hU:U⊆(D.dilate δ).carrier) (hV:V⊆(D.dilate δ).carrier)
   {ε α:ℝ} (hε:0<ε) (hε₁:ε≤1) (hα:0<α) (hα₁:α≤1)
   (hdens:∀ A ∈ [A₁,A₂],α*B.carrier.card≤A.card)
   (hsmall:200*((max B.rank 1:ℕ):ℝ)*τ≤ε*α/100)
   (hgap:C.card*(ε/(B.carrier.card:ℝ)) ≤ |∑ x∈C,
     (differenceMass A₁ A₂ x - (B.carrier.card:ℝ)⁻¹)|) :
   ∃ A ∈ [A₁,A₂],∃ q:ℕ,0<q∧Even q ∧
     (q:ℝ)≤4*(2+Real.log (2*D.carrier.card/(C.card:ℝ))/Real.log (5/4))/ε ∧ ∃ t:G,
     U.card*(V.card:ℝ)*((1+ε/16)/B.carrier.card)^q ≤
       ∑ e∈U ×ˢ V,differenceMass A A (e.1-e.2+t)^q:=by
 obtain ⟨p,hp,he,hbound,hsize⟩:=discrepancy_order hc.card_pos (card_le_card hC)
 have hn:0<(B.carrier.card:ℝ):=Nat.cast_pos.mpr B.carrier_nonempty.card_pos
 have hneg:-A₂⊆B.carrier:=fun y hy => BohrSet.neg_mem_iff.mp (hA₂ (by simpa using hy:-y∈A₂))
 have hbd (A:Finset G) (ha:α*B.carrier.card≤A.card) :
     B.carrier.card*(200*((max B.rank 1:ℕ):ℝ)*τ)*
     ((A.card:ℝ)⁻¹+(A.card:ℝ)⁻¹+(B.carrier.card:ℝ)⁻¹)≤ε/32:=by
   have ha':=lt_of_lt_of_le (mul_pos hα hn) ha
   let u:ℝ:=200*((max B.rank 1:ℕ):ℝ)*τ
   have hpoint:(B.carrier.card:ℝ)*u*(A.card:ℝ)⁻¹≤ε/100:=by
     rw [← div_eq_mul_inv,div_le_iff₀ ha']
     calc _≤B.carrier.card*(ε*α/100):=mul_le_mul_of_nonneg_left hsmall hn.le
          _=ε/100*(α*B.carrier.card):=by ring
          _≤_:=mul_le_mul_of_nonneg_left ha (by positivity)
   have hu':u≤ε/100:=hsmall.trans (by nlinarith [mul_le_mul_of_nonneg_left hα₁ hε.le])
   change B.carrier.card*u*_≤_
   have hid:B.carrier.card*u*(B.carrier.card:ℝ)⁻¹=u:=by field_simp
   linarith only [hid,hpoint,hu',hε]
 have hs (A:Finset G) (ha:A ∈ [A₁,-A₂]):α*B.carrier.card≤A.card:=by
   rcases List.mem_cons.mp ha with rfl|hh
   · exact hdens _ (by simp)
   · have:=List.mem_singleton.mp hh
     simpa [this] using hdens A₂ (by simp)
 obtain ⟨A,hA,q,hq,hev,hM,t,H⟩:=B.shifted_moment_of_local_discrepancy D hB hD A₁ (-A₂) C U V
   ha₁ (by simpa using ha₂) hc hu hv hA₁ hneg hC τ δ hτ hDB hδ hU hV hε hε₁ hp he hsize (fun A h => hbd A (hs A h))
   (by simpa only [difference_eq_reflected_conv] using hgap)
 have hq':=hM.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num)) hε.le)
 rcases List.mem_cons.mp hA with rfl|hh
 · exact ⟨A,by simp,q,hq,hev,hq',t,H⟩
 · obtain rfl:=List.mem_singleton.mp hh
   exact ⟨A₂,by simp,q,hq,hev,hq',t,by simpa only [reflected_diagonal] using H⟩
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped BigOperators
private theorem add_moment_bounds {X:Type*} [Fintype X] (f g:X→ℝ)
   {q:ℕ} (hq:Even q) {a b:ℝ} (ha:0<a) (hb:0<b)
   (hf:(𝔼 x,f x^q)≤a^q) (hg:(𝔼 x,g x^q)≤b^q) :
   (𝔼 x,(f x+g x)^q)≤(a+b)^q:=by
 let u:=a/(a+b)
 let v:=b/(a+b)
 have hp:0<a+b:=by positivity
 have hu:0≤u:=div_nonneg ha.le hp.le
 have hv:0≤v:=div_nonneg hb.le hp.le
 have huv:u+v=1:=by dsimp [u,v]; field_simp
 have hpt (x:X):(f x+g x)^q/(a+b)^q≤(u/a^q)*f x^q+(v/b^q)*g x^q:=by
   have H:=(hq.convexOn_pow (𝕜:=ℝ)).2 (Set.mem_univ (f x/a)) (Set.mem_univ (g x/b)) hu hv huv
   simp only [smul_eq_mul] at H
   rw [show u*(f x/a)+v*(g x/b)=(f x+g x)/(a+b) by dsimp [u,v]; field_simp,div_pow] at H
   apply H.trans_eq
   rw [div_pow,div_pow]; ring
 have H:=expect_le_expect (s:=univ) (fun x _ => hpt x)
 simp only [div_eq_mul_inv,← expect_mul,expect_add_distrib,← mul_expect] at H
 have hh:=add_le_add (mul_le_mul_of_nonneg_left hf (div_nonneg hu (pow_pos ha q).le))
   (mul_le_mul_of_nonneg_left hg (div_nonneg hv (pow_pos hb q).le))
 simp only [div_mul_cancel₀ _ (pow_pos ha q).ne',div_mul_cancel₀ _ (pow_pos hb q).ne',huv] at hh
 apply (div_le_one (pow_pos hp q)).mp
 simpa only [div_eq_mul_inv] using H.trans (by simpa only [div_eq_mul_inv] using hh)
private theorem twoRow_as_row_expect {X Y:Type*} [Fintype X] [Fintype Y] (J:X→Y→ℝ) (q:ℕ) :
   twoRowGridMoment J q=𝔼 z:X × X,(rowGram J z.1 z.2)^q:=by
 simp [twoRowGridMoment,expect,Algebra.smul_def,← mul_sum,sq]
theorem centered_grid_upper {X Y:Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
   (F:X→Y→ℝ) (D:X→ℝ) (hD:∀ x,D x=𝔼 y,F x y)
   {q:ℕ} (hq:Even q) {δ:ℝ} (hδ:0<δ)
   (hgrid:twoRowGridMoment F q≤(1+δ)^(2*q))
   (hdeg:(𝔼 x,(D x-1)^q)≤δ^q) :
   twoRowGridMoment (fun x y => F x y-D x+1) q≤(1+2*δ)^(2*q):=by
 let E (x:X):=1-D x
 have hE:(𝔼 x,E x^q)≤δ^q:=by
   simpa only [E,show ∀ x,1-D x = -(D x-1) from fun _ => by ring,hq.neg_pow] using hdeg
 have hrow:(𝔼 x,D x^q)≤(1+δ)^q:=by
   simpa using add_moment_bounds (fun _:X => (1:ℝ)) (fun x => D x-1) hq
     (by norm_num:(0:ℝ)<1) hδ (by simp) hdeg
 have H₁:(𝔼 z:X × X,E z.1^q)≤δ^q:=by
   rw [show (𝔼 z:X × X,E z.1^q)=𝔼 x:X,𝔼 _y:X,E x^q from
     by simpa using expect_product (univ:Finset X) (univ:Finset X) (fun z => E z.1^q)]
   simpa only [Fintype.expect_const] using hE
 have H₂:(𝔼 z:X × X,(D z.1*E z.2)^q)≤((1+δ)*δ)^q:=by
   rw [show (𝔼 z:X × X,(D z.1*E z.2)^q)=𝔼 x:X,𝔼 y:X,(D x*E y)^q from
     by simpa using expect_product (univ:Finset X) (univ:Finset X) (fun z => (D z.1*E z.2)^q)]
   simp only [mul_pow,← mul_expect,← expect_mul]
   exact mul_le_mul hrow hE (expect_nonneg fun x _ => hq.pow_nonneg _) (by positivity)
 have Hadd:=add_moment_bounds _ _ hq hδ (mul_pos (by positivity:0<1+δ) hδ) H₁ H₂
 rw [twoRow_as_row_expect,pow_mul] at hgrid
 have H:=add_moment_bounds _ _ hq (by positivity:0<(1+δ)^2) (by positivity) hgrid Hadd
 have hgram (x z:X) :
     rowGram (fun x y => F x y-D x+1) x z=rowGram F x z+(E x+D x*E z):=by
   have mean (h:Y→ℝ):(∑ y,h y)/(Fintype.card Y:ℝ)=𝔼 y,h y:=by
     simp [expect,Algebra.smul_def,div_eq_mul_inv,mul_comm]
   simp only [rowGram,mean]
   have ident (y:Y):(F x y-D x+1)*(F z y-D z+1) =
     F x y*F z y+E x*F z y+E z*F x y+E x*E z:=by dsimp [E]; ring
   simp only [ident,expect_add_distrib,← mul_expect,Fintype.expect_const,← hD]
   dsimp [E]; ring
 rw [twoRow_as_row_expect,pow_mul]
 simp_rw [hgram]
 exact H.trans (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg δ]) _)
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
theorem local_increment_of_discrepancy {P:ℕ} [NeZero P]
   (B D U V:BohrSet (ZMod P)) (hB:B.Regular) (hD:D.Regular)
   (hu:U.Regular) (hv:V.Regular) (A₁ A₂ C:Finset (ZMod P))
   (ha₁:A₁.Nonempty) (ha₂:A₂.Nonempty) (hc:C.Nonempty)
   (hA₁:A₁⊆B.carrier) (hA₂:A₂⊆B.carrier) (hC:C⊆D.carrier)
   (τ δ σ:ℝ≥0) (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (hDB:D.carrier⊆(B.dilate τ).carrier) (hδ:4*δ≤1/(100*(max D.rank 1:ℕ):ℝ≥0))
   (hU:U.carrier⊆(D.dilate δ).carrier) (hV:V.carrier⊆(D.dilate δ).carrier)
   (hσ:σ≤1/(100*(max U.rank 1:ℕ):ℝ≥0)) (hVU:V.carrier⊆(U.dilate σ).carrier)
   {ε α:ℝ} (hε:0<ε) (hε₁:ε≤1) (hα:0<α) (hα₁:α≤1)
   (hdens:∀ A ∈ [A₁,A₂],α*B.carrier.card≤A.card)
   (hsmall:200*((max B.rank 1:ℕ):ℝ)*τ≤ε*α/100)
   (ρ:ℝ≥0) (hρ:ρ≤1) (hwidth:∀ γ∈V.frequencies,ρ≤V.width γ)
   (hgap:C.card*(ε/(B.carrier.card:ℝ)) ≤ |∑ x∈C,
     (differenceMass A₁ A₂ x - (B.carrier.card:ℝ)⁻¹)|) :
   let m:=(B.carrier.card:ℝ)⁻¹
   let e:=ε/16
   ∃ A ∈ [A₁,A₂],∃ p:ℕ,
     (p:ℝ)≤8*Real.log (32/e)/e+8*(2+Real.log (2*D.carrier.card/(C.card:ℝ))/Real.log (5/4))/ε ∧
     let ν:=(e*m*Real.sqrt ((A.card:ℝ)*A.card)/64).toNNReal
     let d':=momentRankBudget (A.card*m) (A.card*m) e p (smoothingLength ν)
     ∃ (Δ:Finset (AddCharacter (ZMod P))) (R:BohrSet (ZMod P)) (ρ':ℝ≥0),
       Δ.card≤d' ∧ R.Regular∧R.frequencies=V.frequencies∪Δ∧(∀ γ,R.width γ=ρ') ∧
       ρ*ν/(80000000*(max V.rank 1:ℕ)^3*(2*(d':ℝ≥0)+1))≤ρ' ∧
       ∃ x,(1+ε/32)*m ≤ massConv (uniformMass A) (uniformMass R.carrier) x:=by
 intro m e
 have he:0<e:=div_pos hε (by norm_num)
 have he₁:e≤1:=by dsimp [e]; linarith
 have hm:0 < m:=inv_pos.mpr (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)
 obtain ⟨A,hA,q,hq,_,hbound,t,H⟩:=B.local_discrepancy_to_difference D hB hD A₁ A₂ C
   U.carrier V.carrier ha₁ ha₂ hc U.carrier_nonempty V.carrier_nonempty hA₁ hA₂ hC
   τ δ hτ hDB hδ hU hV hε hε₁ hα hα₁ hdens hsmall hgap
 have hAB:A.Nonempty∧A⊆B.carrier:=by
   rcases List.mem_cons.mp hA with heq|hh
   · rw [heq]; exact ⟨ha₁,hA₁⟩
   · rw [List.mem_singleton.mp hh]; exact ⟨ha₂,hA₂⟩
 have hsize:A.card*m≤1:=by
   rw [show (A.card:ℝ)*m=A.card/(B.carrier.card:ℝ) by rfl]
   exact (div_le_one (Nat.cast_pos.mpr B.carrier_nonempty.card_pos)).mpr (Nat.cast_le.mpr (card_le_card hAB.2))
 let L:=8*Real.log (32/e)/e
 have hL:0<L:=div_pos (mul_pos (by norm_num) (Real.log_pos ((lt_div_iff₀ he).mpr (by linarith)))) he
 obtain ⟨p,hp,hp',hW⟩:=raise_window_moment (U.carrier ×ˢ V.carrier)
   (U.carrier_nonempty.product V.carrier_nonempty) (fun z => differenceMass A A (z.1-z.2+t))
   (a:=(1+e)*m) (by positivity) hq (by simpa only [e,m,card_product,Nat.cast_mul,div_eq_mul_inv] using H) L hL
 refine ⟨A,hA,p,?_,?_⟩
 · apply hp'.trans
   dsimp only [L]
   apply add_le_add_right
   rw [le_div_iff₀ hε]
   linarith only [(le_div_iff₀ hε).mp hbound]
 · have hh:=density_increment_of_shifted_difference_moment U V hu hv hσ hVU A A hAB.1 hAB.1
     he he₁ hm hsize hsize t p ((div_le_iff₀ he).mp hp)
     (by simpa only [card_product,Nat.cast_mul] using hW) ρ hρ hwidth
   simpa only [show e/2=ε/32 by dsimp [e]; ring] using hh
end Erdos787Beker
#print axioms Erdos787Beker.local_increment_of_discrepancy
#print axioms Erdos787Beker.density_increment_of_shifted_difference_moment
