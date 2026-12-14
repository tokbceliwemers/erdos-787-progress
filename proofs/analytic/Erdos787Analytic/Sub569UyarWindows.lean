import Erdos787Analytic.Sub569UyarLocal
-- Apache-2.0, Ali Uyar, Open Math Agents PR 67851. Mathlib 4.36 extraction for #787; context, visibility and options adjusted.
-- https://raw.githubusercontent.com/lefttosolve2/open-math-agents/20ddfb0969ef8c26d90a3da129e9896a628ed338/proofs/Erdos787.erdos_787.variants.beker.lean
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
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
open scoped Pointwise
theorem difference_distribution (U V:Finset G) (f:G→ℝ) :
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
theorem mean_translatedDensity (B:BohrSet G) (hB:B.Regular)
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
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
private theorem convolution_eq_translatedDensity (R:BohrSet G) (A:Finset G) (ha:A.Nonempty)
   (x:G):A.card*massConv (uniformMass A) (uniformMass R.carrier) x =
     translatedDensity A R.carrier x:=by
 simp only [massConv,translatedDensity,mul_sum]
 apply Fintype.sum_equiv (Equiv.neg G)
 intro y
 change A.card*(uniformMass A (x-y)*uniformMass R.carrier y) =
   uniformMass R.carrier (-y)*(if x+ -y∈A then 1 else 0)
 have hn:uniformMass R.carrier (-y)=uniformMass R.carrier y:=by
   simp only [uniformMass,BohrSet.neg_mem_iff]
 rw [hn,← sub_eq_add_neg]
 by_cases h:x-y∈A
 · simp only [uniformMass,if_pos h,mul_one]
   field_simp [Nat.cast_ne_zero.mpr ha.card_ne_zero]
 · simp [uniformMass,h]
theorem local_state_of_convolution_gain (R:BohrSet G) (hR:R.Regular)
   (hf:R.frequencies.Nonempty) (ρ:ℝ≥0) (hρ:0<ρ) (hflat:∀ χ∈R.frequencies,R.width χ=ρ)
   (A:Finset G) (ha:A.Nonempty) (x:G) {v:ℝ} (hv:(Fintype.card G:ℝ)⁻¹<v)
   (h:v ≤ massConv (uniformMass A) (uniformMass R.carrier) x) :
   ∃ s:LocalConfigurationSet G,s.ambient=R ∧ s.radius=ρ∧A.card*v ≤ s.density ∧
     ∀ z ∈ s.points,z+x∈A:=by
 classical
 have hw:ρ≤1:=by
   by_contra! hh
   have hu:R.carrier=univ:=by
     apply eq_univ_of_forall
     intro z; rw [BohrSet.mem_carrier]
     intro χ hχ
     rw [hflat χ hχ,BohrSet.norm_eq_abs_phase]
     have hr:(1:ℝ)<ρ:=by exact_mod_cast hh
     linarith [BohrSet.abs_phase_le_half (χ z)]
   have hm:=massConv_comm (uniformMass A) (uniformMass R.carrier) x
   simp only [hu,massConv,uniformMass,mem_univ,if_true,card_univ,← mul_sum] at hm
   have hs:=sum_uniformMass ha
   simp only [uniformMass] at hs
   rw [hs,mul_one] at hm
   exact (not_lt_of_ge (h.trans_eq (by simpa only [hu,massConv,uniformMass,mem_univ,if_true,card_univ] using hm))) hv
 let S:=R.carrier.filter (fun z => x+z∈A)
 have hg:A.card*v≤(S.card:ℝ)/R.carrier.card :=
   (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq
     ((convolution_eq_translatedDensity R A ha x).trans (translatedDensity_eq_card _ _ _))
 have hv':0<v:=(inv_nonneg.mpr (Nat.cast_nonneg _)).trans_lt hv
 have hp:=lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr ha.card_pos) hv') hg
 have hS:S.Nonempty:=by
   by_contra! hh
   simp [hh] at hp
 let s:LocalConfigurationSet G:=⟨R,ρ,hρ,hw,hflat,hR,hf,S,filter_subset _ _,hS⟩
 refine ⟨s,rfl,rfl,hg,fun z hz => ?_⟩
 change z∈S at hz
 have hzx:x+z∈A:=(mem_filter.mp hz).2
 simpa only [add_comm z x] using hzx
end Erdos787Beker
namespace Erdos787Beker
theorem momentRankBudget_le {a b ε L₁ L₂:ℝ} (ha:0<a) (ha₁:a≤1)
   (hb:0<b) (hb₁:b≤1) (hε:0<ε) (hε₁:ε≤1)
   (hL₁:1≤L₁) (hL₂:1≤L₂)
   (hlog₁:Real.log a⁻¹≤L₁) (hlog₂:Real.log b⁻¹≤L₂)
   {p r:ℕ} (hp:0<p) (hr:0<r) :
   (momentRankBudget a b ε p r:ℝ)≤10^9*((r:ℝ)/ε)^2*p^2*L₁*L₂:=by
 let u:=(r:ℝ)/ε
 have hp₁:1≤(p:ℝ):=by exact_mod_cast hp
 have hr₁:1≤(r:ℝ):=by exact_mod_cast hr
 have hu:1≤u:=(one_le_div hε).mpr (hε₁.trans hr₁)
 have hu₂:1≤u^2:=one_le_pow₀ hu
 have bound (x L:ℝ) (hx:0<x) (hx₁:x≤1) (hL:1≤L) (hl:Real.log x⁻¹≤L) :
     0≤Real.log (8/x^p)∧Real.log (8/x^p)≤4*((p:ℝ)*L):=by
   have h:=pow_le_one₀ hx.le hx₁ (n:=p)
   constructor
   · apply Real.log_nonneg; rw [le_div_iff₀ (pow_pos hx _)]; linarith
   · rw [Real.log_div (by norm_num) (pow_pos hx _).ne',Real.log_pow]
     have h₈:Real.log 8<3:=by
       rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
       change (3:ℝ)*Real.log 2<3
       linarith [Real.log_two_lt_d9]
     have hlog:=mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p (α:=ℝ))
     rw [Real.log_inv] at hlog
     nlinarith [one_le_mul_of_one_le_of_one_le hp₁ hL]
 obtain ⟨hal,hau⟩:=bound a L₁ ha ha₁ hL₁ hlog₁
 obtain ⟨hbl,hbu⟩:=bound b L₂ hb hb₁ hL₂ hlog₂
 let q:ℕ:=⌈1+Real.log (8/a^p)⌉₊
 let k:ℕ:=⌈64*(q:ℝ)/((((ε/16)/r)/Real.exp 1)/2)^2⌉₊
 have hq:(q:ℝ)≤6*((p:ℝ)*L₁):=by
   have h:=Nat.ceil_lt_add_one (by linarith:0≤1+Real.log (8/a^p))
   nlinarith [one_le_mul_of_one_le_of_one_le hp₁ hL₁]
 have hc:64*(q:ℝ)/((((ε/16)/r)/Real.exp 1)/2)^2 =
     65536*(Real.exp 1)^2*q*u^2:=by dsimp [u]; field_simp; ring
 have hbase:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp₁ hL₁) hu₂
 have hk:(k:ℝ)≤4000000*((p:ℝ)*L₁)*u^2:=by
   have h:=Nat.ceil_lt_add_one (by positivity:0≤64*(q:ℝ)/((((ε/16)/r)/Real.exp 1)/2)^2)
   change (k:ℝ)<_ at h
   rw [hc] at h
   have hE:(Real.exp 1)^2≤3^2:=pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
   calc _≤65536*(3:ℝ)^2*(6*((p:ℝ)*L₁))*u^2+1:=h.le.trans (by gcongr)
        _≤_:=by linarith only [hbase]
 have hk':=mul_le_mul hk hbu hbl (by positivity)
 have h₄:=Real.log_le_sub_one_of_pos (by norm_num:0<(4:ℝ))
 have hrank:=Nat.ceil_lt_add_one (by positivity:0≤8*(1+Real.log 4+(k:ℝ)*Real.log (8/b^p)))
 change ((⌈8*(1+Real.log 4+(k:ℝ)*Real.log (8/b^p))⌉₊+1:ℕ):ℝ)≤_
 push_cast
 change _≤10^9*u^2*(p:ℝ)^2*L₁*L₂
 have huall:=one_le_mul_of_one_le_of_one_le hbase (one_le_mul_of_one_le_of_one_le hp₁ hL₂)
 nlinarith only [hrank,hk',h₄,huall]
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped Pointwise NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G]
/-- Transport a density-increment state through an additive change of variables. -/
noncomputable def LocalConfigurationSet.map (s:LocalConfigurationSet G) (e:G ≃+ G) :
   LocalConfigurationSet G where
 ambient:=s.ambient.map e
 radius:=s.radius
 radius_pos:=s.radius_pos
 radius_le_one:=s.radius_le_one
 flat:=by
   intro γ hγ
   obtain ⟨χ,hχ,rfl⟩:=(BohrSet.mem_map_frequencies _ _ _).mp hγ
   rw [BohrSet.map_width]
   convert s.flat χ hχ using 2
   ext x
   simp
 regular:=s.ambient.regular_map e s.regular
 frequency_nonempty:=by
   obtain ⟨χ,hχ⟩:=s.frequency_nonempty
   exact ⟨_,(BohrSet.mem_map_frequencies _ _ _).mpr ⟨χ,hχ,rfl⟩⟩
 points:=s.points.map e.toEquiv.toEmbedding
 inside:=by
   intro x hx
   obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
   exact (BohrSet.map_mem_carrier _ _ _).mpr (s.inside hy)
 nonempty:=s.nonempty.map
@[simp] theorem LocalConfigurationSet.density_map (s:LocalConfigurationSet G) (e:G ≃+ G) :
    (s.map e).density=s.density:=by simp [LocalConfigurationSet.density,LocalConfigurationSet.map]
noncomputable def frequencyPerm (e:G ≃+ G):Equiv.Perm (AddCharacter G) where
  toFun χ:=χ.comp e.symm.toAddMonoidHom
  invFun χ:=χ.comp e.toAddMonoidHom
  left_inv χ:=by ext x; simp
  right_inv χ:=by ext x; simp
noncomputable def pairedBohr (s:LocalConfigurationSet G) (e:G ≃+ G):BohrSet G:=by
 classical
 exact ⟨s.ambient.frequencies ∪ s.ambient.frequencies.image (frequencyPerm e),fun _ => s.radius⟩
theorem pairedBohr_rank (s:LocalConfigurationSet G) (e:G ≃+ G) :
   (pairedBohr s e).rank≤2*s.ambient.rank:=by
 classical
 unfold pairedBohr BohrSet.rank
 exact (card_union_le _ _).trans (by rw [card_image_of_injective _ (frequencyPerm e).injective,two_mul])
theorem pairedBohr_windows (s:LocalConfigurationSet G) (e:G ≃+ G) (r:ℝ≥0) :
   let D:=(pairedBohr s e).dilate r
   D.carrier⊆(s.ambient.dilate r).carrier∧(D.map e.symm).carrier⊆(s.ambient.dilate r).carrier:=by
 classical
 intro D
 have mem (x:G) (hx:x∈D.carrier) (χ:AddCharacter G) (hc:χ∈(pairedBohr s e).frequencies) :
     ‖χ x‖ ≤ (r*s.radius:ℝ≥0):=(BohrSet.mem_carrier _ _).mp hx χ hc
 constructor
 · intro x hx
   apply (BohrSet.mem_carrier _ _).mpr
   intro χ hχ
   rw [BohrSet.dilate_width,s.flat χ hχ]
   exact mem x hx χ (mem_union_left _ hχ)
 · intro x hx
   have hh:e x∈D.carrier:=(D.map_mem_carrier e.symm (e x)).mp (by simpa using hx)
   apply (BohrSet.mem_carrier _ _).mpr
   intro χ hχ
   rw [BohrSet.dilate_width,s.flat χ hχ]
   have h:=mem _ hh ((frequencyPerm e) χ) (mem_union_right _ (mem_image_of_mem _ hχ))
   simpa [frequencyPerm] using h
theorem pairedBohr_orbit (s:LocalConfigurationSet G) (e:G ≃+ G)
   (R:BohrSet G) (Δ:Finset (AddCharacter G))
   (hR:R.frequencies=(pairedBohr s e).frequencies∪Δ) :
   let p:=frequencyPerm e
   let covered:=fun (D:Finset (AddCharacter G)) (f:AddCharacter G) =>
     f∈D ∨ ∃ z ∈ s.ambient.frequencies,∃ j:ℤ,-1≤j∧j≤1∧f=(p^j) z
   (∀ f∈R.frequencies,covered Δ f) ∧
   ∃ D:Finset (AddCharacter G),D.card=Δ.card ∧ ∀ f∈(R.map e.symm).frequencies,covered D f:=by
 classical
 intro p covered
 have unpack {f} (h:f∈R.frequencies) :
     f∈Δ∨f ∈ s.ambient.frequencies ∨ ∃ z ∈ s.ambient.frequencies,p z=f:=by
   rw [hR] at h
   rcases mem_union.mp h with h|h
   · rcases mem_union.mp h with h|h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (mem_image.mp h))
   · exact Or.inl h
 constructor
 · intro f hf
   rcases unpack hf with hd|hz|⟨z,hz,rfl⟩
   · exact Or.inl hd
   · exact Or.inr ⟨f,hz,0,by decide,by decide,by simp⟩
   · exact Or.inr ⟨z,hz,1,by decide,by decide,by simp⟩
 · refine ⟨Δ.image p.symm,card_image_of_injective _ p.symm.injective,?_⟩
   intro f hf
   obtain ⟨χ,hχ,rfl⟩:=(BohrSet.mem_map_frequencies _ _ _).mp hf
   change covered _ (p.symm χ)
   rcases unpack hχ with hd|hz|⟨z,hz,rfl⟩
   · exact Or.inl (mem_image_of_mem _ hd)
   · exact Or.inr ⟨χ,hz,-1,by decide,by decide,by simp⟩
   · exact Or.inr ⟨z,hz,0,by decide,by decide,by simp⟩
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G]
theorem graph_scale_family (B:BohrSet G) (k:ℕ) {lam:ℝ≥0} (hlam:lam≤1) :
   ∃ r:Fin k→ℝ≥0,(∀ i,(lam/2)^k≤r i∧r i≤lam∧(B.dilate (r i)).Regular) ∧
     ∀ i j,i<j → r i≤lam*r j:=by
 obtain ⟨u,h₀,hreg,h⟩:=B.regular_scale_sequence lam
 refine ⟨fun i => u (k-i.val),?_,?_⟩
 · intro i
   have hi:0<k-i.val:=Nat.sub_pos_of_lt i.isLt
   obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hi.ne'
   have hs:=h 0 (k-i.val)
   simp only [h₀,Nat.zero_add,mul_one] at hs
   have hhalf:lam/2≤1:=by rw [div_le_iff₀ (by norm_num)]; simpa using hlam.trans (by norm_num:(1:ℝ≥0)≤2)
   exact ⟨(pow_le_pow_of_le_one zero_le hhalf (Nat.sub_le _ _)).trans hs.1,
     hs.2.trans (by rw [hn,pow_succ]; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hlam)),
     by change (B.dilate (u (k-i.val))).Regular; rw [hn]; exact hreg n⟩
 · intro i j hij
   have hij':i.val<j.val:=hij
   have hj:=j.isLt
   have eqn:k-i.val=(k-j.val)+(j.val-i.val):=by omega
   obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hij').ne'
   change u (k-i.val)≤lam*u (k-j.val)
   rw [eqn]
   exact (h _ _).2.trans (mul_le_mul_of_nonneg_right (by
     rw [hn,pow_succ]; exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hlam)) zero_le)
theorem local_graph_count_bound {k:ℕ} (T:Finset G) (V:Fin k→Finset G)
   (E:Finset (Fin k × Fin k)) (a:Fin k × Fin k→ℝ)
   {α v:ℝ} (hα:0≤α) (hv:0≤v) (hV:∀ i,v*Fintype.card G≤(V i).card)
   (ha:∀ e∈E,α≤a e)
   (hc:(∏ i,((V i).card:ℝ))*(1/2*∏ e∈E,a e)≤(configurationTuples k T).card) :
   v^k*(1/2*α^E.card)≤(configurationTuples k T).card/(Fintype.card G:ℝ)^k:=by
 classical
 have hg:0<(Fintype.card G:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 rw [le_div_iff₀ (pow_pos hg _)]
 have hleft:(v*(Fintype.card G:ℝ))^k ≤ ∏ i,((V i).card:ℝ):=by
   simpa using (prod_le_prod₀ (s:=univ) (fun (_:Fin k) _ => mul_nonneg hv hg.le) (fun i _ => hV i))
 have hright:α^E.card ≤ ∏ e∈E,a e:=by
   simpa using (prod_le_prod₀ (s:=E) (fun _ _ => hα) ha)
 calc _=(v*(Fintype.card G:ℝ))^k*(1/2*α^E.card):=by rw [mul_pow]; ring
      _≤_:=(mul_le_mul hleft (mul_le_mul_of_nonneg_left hright (by norm_num))
                 (by positivity) (by positivity)).trans hc
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
/-- The ordinary vertex sets and doubled midpoint sets come from the same translate. -/
theorem local_graph_windows {k:ℕ} (hk:0<k) (s:LocalConfigurationSet G)
   (e:G ≃+ G) (he:∀ y,e y=y+y) (r:Fin k→ℝ≥0) {τ:ℝ≥0}
   (hr:∀ i,r i≤τ) (hτ:τ≤1/(100*(max s.ambient.rank 1:ℕ):ℝ≥0))
   {η:ℝ} (hη:200*((max s.ambient.rank 1:ℕ):ℝ)*τ≤η) :
   let D:=fun i => (pairedBohr s e).dilate (r i)
   (∃ (x:G) (V Q:Fin k→Finset G),∀ i,
     V i⊆(D i).carrier∧Q i⊆(D i).carrier ∧
     (∀ y∈V i,x+y ∈ s.points) ∧
     (∀ z∈Q i,∃ y,x+y ∈ s.points∧z=y+y) ∧
     |((V i).card:ℝ)/(D i).carrier.card-s.density| ≤ 4*k*η ∧
     |((Q i).card:ℝ)/(D i).carrier.card-s.density| ≤ 4*k*η) ∨
   ∃ x i,s.density+η≤translatedDensity s.points (D i).carrier x ∨
     s.density+η≤translatedDensity s.points ((D i).map e.symm).carrier x:=by
 classical
 intro D
 let _:Nonempty (Fin k):=⟨⟨0,hk⟩⟩
 let W (u:Fin k × Bool):=if u.2 then ((D u.1).map e.symm).carrier else (D u.1).carrier
 have hw (u):(W u).Nonempty:=by
   dsimp [W]; split <;> exact BohrSet.carrier_nonempty _
 have sub (u):W u⊆(s.ambient.dilate τ).carrier:=by
   have h:=pairedBohr_windows s e (r u.1)
   dsimp [W]; split
   · exact h.2.trans (BohrSet.carrier_mono (hr _))
   · exact h.1.trans (BohrSet.carrier_mono (hr _))
 obtain H|⟨x,⟨i,b⟩,h⟩:=s.ambient.simultaneous_translate s.regular s.points s.nonempty s.inside W hw hτ sub hη
 · obtain ⟨x,hx⟩:=H
   let cut (S:Finset G):=S.filter fun y => x+y ∈ s.points
   refine Or.inl ⟨x,fun i => cut (D i).carrier,
     fun i => (cut ((D i).map e.symm).carrier).map e.toEquiv.toEmbedding,?_⟩
   intro i
   refine ⟨filter_subset _ _,?_,fun y hy => (mem_filter.mp hy).2,?_,?_,?_⟩
   · intro y hy
     obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
     have hz':=(mem_filter.mp hz).1
     exact ((D i).map_mem_carrier e.symm (e z)).mp (by simpa using hz')
   · intro y hy
     obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
     exact ⟨z,(mem_filter.mp hz).2,he z⟩
   · have hh:=hx (i,false)
     rw [translatedDensity_eq_card] at hh
     simpa [W,cut,Fintype.card_prod,LocalConfigurationSet.density,mul_assoc,mul_left_comm,mul_comm,show (2:ℝ)*2=4 by norm_num] using hh
   · have hh:=hx (i,true)
     rw [translatedDensity_eq_card] at hh
     simpa [W,cut,Fintype.card_prod,LocalConfigurationSet.density,mul_assoc,mul_left_comm,mul_comm,show (2:ℝ)*2=4 by norm_num] using hh
 · refine Or.inr ⟨x,i,?_⟩
   cases b
   · exact Or.inl h
   · exact Or.inr h
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal Pointwise
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem state_of_translate (R:BohrSet G) (hR:R.Regular) (hf:R.frequencies.Nonempty)
   (ρ:ℝ≥0) (hρ:0<ρ) (hρ₁:ρ≤1) (hw:∀ γ∈R.frequencies,R.width γ=ρ)
   (A:Finset G) (x:G) (hp:0<translatedDensity A R.carrier x) :
   ∃ t:LocalConfigurationSet G,t.ambient=R∧t.radius=ρ∧t.density=translatedDensity A R.carrier x ∧
     ∀ z∈t.points,z+x∈A:=by
 classical
 rw [translatedDensity_eq_card] at hp ⊢
 let S:=R.carrier.filter (fun y => x+y∈A)
 have hn:S.Nonempty:=by
   apply card_pos.mp
   have h:=(div_pos_iff_of_pos_right (Nat.cast_pos.mpr R.carrier_nonempty.card_pos)).mp hp
   exact Nat.cast_pos.mp h
 let t:LocalConfigurationSet G:=⟨R,ρ,hρ,hρ₁,hw,hR,hf,S,filter_subset _ _,hn⟩
 exact ⟨t,rfl,rfl,rfl,fun z hz => by simpa only [add_comm z x] using (mem_filter.mp hz).2⟩
/-- The set gaining density can consist of vertices or doubled midpoints.
Pulling the second possibility back by e preserves its density and radius. -/
theorem lift_graph_gain (s:LocalConfigurationSet G) (e:G ≃+ G) (R:BohrSet G) (hR:R.Regular)
   (ρ:ℝ≥0) (hρ:0<ρ) (hw:∀ γ∈R.frequencies,R.width γ=ρ)
   (Δ:Finset (AddCharacter G)) (hF:R.frequencies=(pairedBohr s e).frequencies∪Δ)
   (A:Finset G) (ha:A.Nonempty) (x b:G) {v:ℝ} (hv:(Fintype.card G:ℝ)⁻¹<v)
   (h:v ≤ massConv (uniformMass A) (uniformMass R.carrier) x)
   (hA:(∀ y∈A,y+b ∈ s.points)∨(∀ y∈A,e.symm y+b ∈ s.points)) :
   ∃ t:LocalConfigurationSet G,(∃ a,∀ z∈t.points,z+a ∈ s.points) ∧
     A.card*v≤t.density∧t.radius=ρ ∧
     ∃ D:Finset (AddCharacter G),D.card=Δ.card ∧
       ∀ f∈t.ambient.frequencies,f∈D ∨ ∃ z ∈ s.ambient.frequencies,
         ∃ j:ℤ,-1≤j∧j≤1∧f=((frequencyPerm e)^j) z:=by
 classical
 have fne:R.frequencies.Nonempty:=by
   obtain ⟨χ,hχ⟩:=s.frequency_nonempty
   rw [hF]
   exact ⟨χ,mem_union_left _ (mem_union_left _ hχ)⟩
 obtain ⟨t,ht,htρ,hd,hz⟩:=local_state_of_convolution_gain R hR fne ρ hρ hw A ha x hv h
 have horbit:=pairedBohr_orbit s e R Δ hF
 rcases hA with hl|hr
 · refine ⟨t,⟨x+b,fun z h => ?_⟩,hd,htρ,Δ,rfl,?_⟩
   · simpa only [add_assoc] using hl _ (hz z h)
   · rw [ht]; exact horbit.1
 · obtain ⟨D,hD,hd'⟩:=horbit.2
   refine ⟨t.map e.symm,⟨e.symm x+b,?_⟩,by simpa using hd,htρ,D,hD,?_⟩
   · intro z h
     obtain ⟨y,hy,rfl⟩:=mem_map.mp h
     simpa only [Equiv.toEmbedding_apply,AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,
       map_add,add_assoc] using hr _ (hz y hy)
   · change ∀ f∈(t.ambient.map e.symm).frequencies,_
     rw [ht]; exact hd'
end Erdos787Beker
namespace Erdos787Beker
theorem graph_smoothing_cost {a b ε:ℝ} (ha:0<a) (ha₁:a≤1)
   (hb:0<b) (hb₁:b≤1) (hε:0<ε) (hε₁:ε≤1) :
   let ν:=ε*Real.sqrt (a*b)/64
   0<ν∧ν≤1 ∧
   -Real.log ν≤6+Real.log ε⁻¹+Real.log a⁻¹+Real.log b⁻¹ ∧
   0 < smoothingLength ν ∧
   (smoothingLength ν:ℝ)≤16+2*(Real.log ε⁻¹+Real.log a⁻¹+Real.log b⁻¹):=by
 intro ν
 have hr:0<Real.sqrt (a*b):=Real.sqrt_pos.2 (mul_pos ha hb)
 have hr₁:Real.sqrt (a*b)≤1:=by
   rw [Real.sqrt_le_one]; exact mul_le_one₀ ha₁ hb.le hb₁
 have hv:0<ν:=by dsimp [ν]; positivity
 have hv₁:ν≤1:=by
   dsimp [ν]; linarith [mul_le_one₀ hε₁ hr.le hr₁]
 have hl:-Real.log ν≤6+Real.log ε⁻¹+Real.log a⁻¹+Real.log b⁻¹:=by
   dsimp [ν]
   rw [Real.log_div (mul_pos hε hr).ne' (by norm_num),Real.log_mul hε.ne' hr.ne',
     Real.log_sqrt (mul_nonneg ha.le hb.le),Real.log_mul ha.ne' hb.ne',
     show (64:ℝ)=2^6 by norm_num,Real.log_pow]
   simp only [Real.log_inv]
   nlinarith only [Real.log_two_lt_d9,Real.log_nonpos ha.le ha₁,Real.log_nonpos hb.le hb₁]
 refine ⟨hv,hv₁,hl,Nat.ceil_pos.mpr (div_pos (Real.log_pos ((lt_div_iff₀ hv).mpr (by linarith))) (Real.log_pos (by norm_num))),?_⟩
 have h₂:=Real.log_two_gt_d9
 have h₁:=Real.log_two_lt_d9
 have hp:0≤Real.log (2/ν)/Real.log 2:=by
   apply div_nonneg (Real.log_nonneg ((one_le_div hv).mpr (by linarith))) (by linarith)
 have hceil:=Nat.ceil_lt_add_one hp
 have hlog:=Real.log_nonpos hv.le hv₁
 have hz:Real.log (2/ν)/Real.log 2≤2*(1-Real.log ν):=by
   rw [div_le_iff₀ (by linarith:0<Real.log 2),Real.log_div (by norm_num) hv.ne']
   nlinarith [mul_nonneg (show 0≤2*Real.log 2-1 by linarith) (neg_nonneg.mpr hlog)]
 unfold smoothingLength
 linarith
end Erdos787Beker
namespace Erdos787Beker
open Finset
open scoped NNReal
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem immediate_window_gain (s:LocalConfigurationSet G) (e:G ≃+ G) (r:ℝ≥0)
   (hr:0<r) (hr₁:r≤1) {η:ℝ} (hη:0≤η) (x:G)
   (hreg:((pairedBohr s e).dilate r).Regular)
   (h : let R:=(pairedBohr s e).dilate r
        s.density+η≤translatedDensity s.points R.carrier x ∨
        s.density+η≤translatedDensity s.points (R.map e.symm).carrier x) :
   ∃ t:LocalConfigurationSet G,(∀ z∈t.points,z+x ∈ s.points) ∧
     s.density+η≤t.density∧t.radius=r*s.radius ∧
     ∀ f∈t.ambient.frequencies,∃ z ∈ s.ambient.frequencies,
       ∃ j:ℤ,-1≤j∧j≤1∧f=((frequencyPerm e)^j) z:=by
 classical
 let R:=(pairedBohr s e).dilate r
 have hF:R.frequencies=(pairedBohr s e).frequencies ∪ ∅:=by simp [R]
 have hf:R.frequencies.Nonempty:=by
   obtain ⟨z,hz⟩:=s.frequency_nonempty
   exact ⟨z,mem_union_left _ hz⟩
 have hp:=mul_pos hr s.radius_pos
 have hu:=mul_le_one₀ hr₁ (zero_le:0 ≤ s.radius) s.radius_le_one
 have hd:=add_pos_of_pos_of_nonneg s.density_pos hη
 have H:=pairedBohr_orbit s e R ∅ hF
 rcases h with hl|hl
 · obtain ⟨t,ht,hw,hd',hz⟩:=state_of_translate R hreg hf _ hp hu (fun _ _ => rfl) s.points x (hd.trans_le hl)
   refine ⟨t,hz,hl.trans_eq hd'.symm,hw,?_⟩
   simpa [ht] using H.1
 · have hfm:(R.map e.symm).frequencies.Nonempty:=by
     obtain ⟨z,hz⟩:=hf
     exact ⟨_,(BohrSet.mem_map_frequencies _ _ _).mpr ⟨z,hz,rfl⟩⟩
   have flat (γ) (_:γ∈(R.map e.symm).frequencies):(R.map e.symm).width γ=r*s.radius:=rfl
   obtain ⟨t,ht,hw,hd',hz⟩:=state_of_translate (R.map e.symm) (R.regular_map _ hreg) hfm _ hp hu flat s.points x (hd.trans_le hl)
   obtain ⟨D,hD,hD'⟩:=H.2
   have hem:D=∅:=card_eq_zero.mp hD
   refine ⟨t,hz,hl.trans_eq hd'.symm,hw,?_⟩
   simpa [ht,hem] using hD'
end Erdos787Beker
namespace Erdos787Beker.BohrSet
open scoped NNReal
variable {G:Type*} [Fintype G] [AddCommGroup G]
/-- Two auxiliary regular windows for either local mixing estimate. -/
theorem mixing_windows (D:BohrSet G) :
   let d:ℝ≥0:=(max D.rank 1:ℕ)
   let δ:=1/(400*d)
   ∃ (U V:BohrSet G),U.Regular∧V.Regular ∧
     U.frequencies=D.frequencies∧V.frequencies=D.frequencies ∧
     4*δ≤1/(100*d)∧U.carrier⊆(D.dilate δ).carrier∧V.carrier⊆(D.dilate δ).carrier ∧
     δ≤1/(100*(max U.rank 1:ℕ):ℝ≥0)∧V.carrier⊆(U.dilate δ).carrier ∧
     ∀ f,(δ/2)^2*D.width f≤V.width f:=by
 intro d δ
 have hd:1≤d:=by dsimp [d]; exact_mod_cast le_max_right D.rank 1
 have hd₀:0<d:=zero_lt_one.trans_le hd
 have hδ:δ≤1:=(div_le_one (by positivity)).mpr (by linarith)
 obtain ⟨a,ha,ha₁,hu⟩:=(D.dilate δ).exists_regular_dilate
 let U:=(D.dilate δ).dilate a
 obtain ⟨b,hb,hb₁,hv⟩:=(U.dilate δ).exists_regular_dilate
 let V:=(U.dilate δ).dilate b
 have huD:U.carrier⊆(D.dilate δ).carrier:=by
   change ((D.dilate δ).dilate a).carrier⊆_
   simpa only [dilate_one] using (carrier_mono (B:=D.dilate δ) ha₁)
 have hvU:V.carrier⊆(U.dilate δ).carrier:=by
   simpa only [V,dilate_one] using (carrier_mono (B:=U.dilate δ) hb₁)
 have hvD:=hvU.trans ((show (U.dilate δ).carrier⊆U.carrier by
   simpa only [dilate_one] using (carrier_mono (B:=U) hδ)).trans huD)
 have heq:4*δ=1/(100*d):=by dsimp [δ]; field_simp; ring
 refine ⟨U,V,hu,hv,rfl,rfl,heq.le,huD,hvD,?_,hvU,?_⟩
 · change δ≤1/(100*d)
   rw [← heq]; exact le_mul_of_one_le_left zero_le (by norm_num)
 · intro f
   change (δ/2)^2*D.width f≤b*(δ*(a*(δ*D.width f)))
   calc _=(1/2)*(δ*((1/2)*(δ*D.width f))):=by ring
        _≤_:=by gcongr
end Erdos787Beker.BohrSet
#print axioms Erdos787Beker.lift_graph_gain
#print axioms Erdos787Beker.BohrSet.mixing_windows
