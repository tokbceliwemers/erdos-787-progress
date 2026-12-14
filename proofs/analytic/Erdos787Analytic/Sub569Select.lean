import Erdos787Analytic.Sub569UyarWindows

/- A scale selection strengthening of Ali Uyar's simultaneous_translate and
   local_graph_windows; averaging and pullback adapted from Open Math Agents
   PR 67851, Apache-2.0 (source and modifications: HANDOFF.md).
   Choose k ordered pairs out of 2k. Density slack is O(η), not O(kη). -/
namespace RootSelect569
open Erdos787Beker Finset
open scoped NNReal Pointwise
set_option maxHeartbeats 1000000
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
omit [AddCommGroup G] [Fintype G] in
private lemma uniformMass_nonneg (A:Finset G) (y:G):0≤uniformMass A y:=by
 unfold uniformMass
 split_ifs <;> positivity
omit [AddCommGroup G] in
private lemma sum_uniformMass {A:Finset G} (hA:A.Nonempty):∑ y,uniformMass A y=1:=by
 simp [uniformMass,hA.card_ne_zero]

theorem half_pairs {k : ℕ} (d : Fin (2*k) × Bool → ℝ)
    (hd : ∀ i, 0 ≤ d i) {η : ℝ} (hp : 0 < η)
    (ht : ∑ i, d i ≤ 8 * k * η) :
    ∃ a : Fin k ↪o Fin (2*k), ∀ i b, d (a i,b) ≤ 8*η := by
  classical
  let e (i : Fin (2*k)) := d (i,false) + d (i,true)
  let bad := univ.filter (fun i => 8*η < e i)
  have tot : ∑ i, e i ≤ 8*k*η := by
    rw [Fintype.sum_prod_type] at ht
    simpa [e, Fintype.sum_bool,add_comm] using ht
  have hbad : bad.card ≤ k := by
    have h1 : ∑ _i ∈ bad, 8*η ≤ ∑ i, e i := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=e) (subset_univ bad) (fun i _ _ => add_nonneg (hd _) (hd _)))
      exact sum_le_sum fun i h => (mem_filter.mp h).2.le
    simp only [sum_const,nsmul_eq_mul] at h1
    have h2 : (bad.card:ℝ) ≤ k := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*η)
      linarith
    exact_mod_cast h2
  have hc : k ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨s,hsub,hc⟩ := exists_subset_card_eq hc
  refine ⟨s.orderEmbOfFin hc, ?_⟩
  intro i b
  let j := s.orderEmbOfFin hc i
  have hn : j ∉ bad := (mem_sdiff.mp (hsub (s.orderEmbOfFin_mem hc i))).2
  have he : e j ≤ 8*η := le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold e at he
  change d (j,b) ≤ _
  cases b <;> linarith [hd (j,true),hd (j,false)]

theorem select_translate {k:ℕ}
   (B:BohrSet G) (hB:B.Regular) (A:Finset G) (ha:A.Nonempty) (hA:A⊆B.carrier)
   (T:Fin (2*k) × Bool → Finset G) (ht:∀ i,(T i).Nonempty)
   {τ:ℝ≥0} (hτ:τ≤1/(100*(max B.rank 1:ℕ):ℝ≥0))
   (hT:∀ i,T i⊆(B.dilate τ).carrier) {η:ℝ} (hp:0<η)
   (hη:200*((max B.rank 1:ℕ):ℝ)*τ≤η) :
   let α:=(A.card:ℝ)/B.carrier.card
   (∃ (x:G) (a:Fin k ↪o Fin (2*k)),∀ i b,|translatedDensity A (T (a i,b)) x-α| ≤ 8*η) ∨
     ∃ x i,α+η≤translatedDensity A (T i) x:=by
 classical
 intro α
 by_cases h:∃ x i,α+η≤translatedDensity A (T i) x
 · exact Or.inr h
 push Not at h
 let d (x:G) (i:Fin (2*k) × Bool):=α+η-translatedDensity A (T i) x
 have hd (x i):0≤d x i:=sub_nonneg.mpr (h x i).le
 obtain ⟨x,_,hx⟩:=exists_min_image univ (fun x => ∑ i,d x i) univ_nonempty
 have htot:∑ i,d x i≤8*k*η:=by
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
        _ ≤ ∑ _i:Fin (2*k) × Bool,2*η:=sum_le_sum fun i _ => by
              have hh:=mean_translatedDensity B hB A (T i) ha (ht i) hA hτ (hT i)
              dsimp only [α]
              linarith
        _=_:=by simp; ring
 obtain ⟨a,hh⟩ := half_pairs (d x) (hd x) hp htot
 refine Or.inl ⟨x,a,?_⟩
 intro i b
 have hi := hh i b
 dsimp [d] at hi
 exact abs_le.mpr ⟨by linarith, by linarith [h x (a i,b)]⟩

theorem select_windows {k:ℕ} (s:LocalConfigurationSet G)
   (e:G ≃+ G) (he:∀ y,e y=y+y) (r:Fin (2*k)→ℝ≥0) {τ:ℝ≥0}
   (hr:∀ i,r i≤τ) (hτ:τ≤1/(100*(max s.ambient.rank 1:ℕ):ℝ≥0))
   {η:ℝ} (hp:0<η) (hη:200*((max s.ambient.rank 1:ℕ):ℝ)*τ≤η) :
   let D:=fun i => (pairedBohr s e).dilate (r i)
   (∃ (x:G) (a:Fin k ↪o Fin (2*k)) (V Q:Fin k→Finset G),∀ i,
     V i⊆(D (a i)).carrier∧Q i⊆(D (a i)).carrier ∧
     (∀ y∈V i,x+y ∈ s.points) ∧
     (∀ z∈Q i,∃ y,x+y ∈ s.points∧z=y+y) ∧
     |((V i).card:ℝ)/(D (a i)).carrier.card-s.density| ≤ 8*η ∧
     |((Q i).card:ℝ)/(D (a i)).carrier.card-s.density| ≤ 8*η) ∨
   ∃ x i,s.density+η≤translatedDensity s.points (D i).carrier x ∨
     s.density+η≤translatedDensity s.points ((D i).map e.symm).carrier x:=by
 classical
 intro D
 let W (u:Fin (2*k) × Bool):=if u.2 then ((D u.1).map e.symm).carrier else (D u.1).carrier
 have hw (u):(W u).Nonempty:=by
   dsimp [W]; split <;> exact BohrSet.carrier_nonempty _
 have sub (u):W u⊆(s.ambient.dilate τ).carrier:=by
   have h:=pairedBohr_windows s e (r u.1)
   dsimp [W]; split
   · exact h.2.trans (BohrSet.carrier_mono (hr _))
   · exact h.1.trans (BohrSet.carrier_mono (hr _))
 obtain H|⟨x,⟨i,b⟩,h⟩:=select_translate s.ambient s.regular s.points s.nonempty s.inside W hw hτ sub hp hη
 · obtain ⟨x,a,hx⟩:=H
   let cut (S:Finset G):=S.filter fun y => x+y ∈ s.points
   refine Or.inl ⟨x,a,fun i => cut (D (a i)).carrier,
     fun i => (cut ((D (a i)).map e.symm).carrier).map e.toEquiv.toEmbedding,?_⟩
   intro i
   refine ⟨filter_subset _ _,?_,fun y hy => (mem_filter.mp hy).2,?_,?_,?_⟩
   · intro y hy
     obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
     have hz':=(mem_filter.mp hz).1
     exact ((D (a i)).map_mem_carrier e.symm (e z)).mp (by simpa using hz')
   · intro y hy
     obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
     exact ⟨z,(mem_filter.mp hz).2,he z⟩
   · have hh:=hx i false
     rw [translatedDensity_eq_card] at hh
     simpa [W,cut,Fintype.card_prod,LocalConfigurationSet.density,mul_assoc,mul_left_comm,mul_comm,mul_one] using hh
   · have hh:=hx i true
     rw [translatedDensity_eq_card] at hh
     simpa [W,cut,Fintype.card_prod,LocalConfigurationSet.density,mul_assoc,mul_left_comm,mul_comm,mul_one] using hh
 · refine Or.inr ⟨x,i,?_⟩
   cases b
   · exact Or.inl h
   · exact Or.inr h

#print axioms half_pairs
#print axioms select_windows
end RootSelect569