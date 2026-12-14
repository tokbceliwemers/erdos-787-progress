import Erdos787Analytic.Sub399Capstone13
import Erdos787Analytic.Sub400Hfit283Full
import Erdos787Analytic.Sub367Eta

/-! Padded local sublevel. The threshold set is unchanged on every needed translate. -/
open Erdos787Analytic
open Erdos787Analytic.Sub270Km44 Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub282Km58 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub292Km85Dyadic Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub320M1a Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub317Sampling Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub330M1aResid Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub321M45 Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub291Km89Stage

open Erdos787Analytic.Sub350DblEta Erdos787Analytic.Sub367Eta
open Erdos787Analytic.Sub371Stage2Preserved Erdos787Analytic.Sub372RankCap
open Erdos787Analytic.Sub400Hfit283Full Erdos787Analytic.Sub301Ex73
namespace Erdos787Analytic.Sub405Local403.Padding

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [Fintype G] in
theorem pad {F W : Finset G} {n : ℕ} (hn : n ≤ F.card) :
    ∃ V : Finset G, W ⊆ V ∧ (F ∩ V).card = max (F ∩ W).card n := by
  have hsub : F ∩ W ⊆ F := Finset.inter_subset_left
  obtain ⟨Q, hQ, hF, hcard⟩ := Finset.exists_subsuperset_card_eq hsub
    (le_max_left (F ∩ W).card n) (max_le (Finset.card_le_card hsub) hn)
  have he : F ∩ (W ∪ Q) = Q := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, ho⟩ => ho.elim (fun hw => hQ (Finset.mem_inter.mpr ⟨hx, hw⟩)) id,
      fun h => ⟨hF h, Or.inr h⟩⟩
  exact ⟨W ∪ Q, Finset.subset_union_left, by rw [he, hcard]⟩

/-- Produced-cube version of the global *upper* ratio and the local capacity bound. -/
theorem site_capacity {r : ℕ} {N m : Fin r → ℕ} [∀ i, NeZero (N i)]
    {A X Y : Finset (∀ i, ZMod (N i))} {δ : ℝ}
    (hh : Stage2Preserved279 A (1/4) X Y) (hA : A.Nonempty) (hr : 1 ≤ r)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/1024)
    (hn : ∀ i, 3 ≤ δ*(N i:ℝ)) (hm : ∀ i, m i ≤ shrunkM265 δ N i)
    (he : doubledCube263 N m = bohrSet hh.Γ hh.ρ) :
    (Y.card : ℝ) ≤ ((negSublevel269 A (1/16)).card : ℝ) ∧
    X.card ≤ (sublevelFinset269 A (1/16)).card := by
  have hc : (hh.C.card:ℝ) ≤ ((negSublevel269 A (1/16)).card:ℝ) := by
    rw [card_C_eq286 hh, ← he]
    exact (eta_upper_of_scaled hr hδ hd hn hm (Finset.Subset.refl _)).trans
      (card_negSublevel_ge275 hA)
  have hX : (X.card:ℝ) ≤ (hh.C.card:ℝ) := by
    exact_mod_cast Finset.card_le_card hh.hpair.1
  have hY : (Y.card:ℝ) ≤ (hh.Bδ.card:ℝ) := by
    exact_mod_cast Finset.card_le_card hh.hpair.2.1
  refine ⟨hY.trans (hh.hBC.trans hc), ?_⟩
  rw [card_negSublevel269] at hc
  exact_mod_cast hX.trans hc

theorem padded_fit {A X Y B : Finset G}
    (hh : Stage2Preserved279 A (1/4) X Y)
    (hcap : X.card ≤ (sublevelFinset269 A (1/16)).card)
    (hreg : IsRegularBohr hh.Γ hh.ρ) (hρ : 0 < hh.ρ)
    (hB : B ⊆ bohrSet hh.Γ (hh.η * hh.ρ)) :
    ∃ V : Finset G, locWindow279 X Y B ⊆ V ∧ (locFloc279 A (1/16) V).Nonempty ∧
      (X.card:ℝ) ≤ ((locL279 A (1/16) V).card:ℝ) ∧
      ((locL279 A (1/16) V).card:ℝ) ≤ 2 * (hh.C.card:ℝ) ∧
      (1:ℝ) / 2 ^ (Nat.ceil (2 * hh.d * (hh.k' : ℝ) + 1) + 1)
          ≤ (X.card:ℝ) / ((locL279 A (1/16) V).card:ℝ) := by
  let W := locWindow279 X Y (bohrSet hh.Γ (hh.η * hh.ρ))
  obtain ⟨V, hV, hcnt⟩ := pad (W := W) hcap
  have hv : locWindow279 X Y B ⊆ V := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hV (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hp).1, hB (Finset.mem_product.mp hp).2⟩, rfl⟩)
  have hxpos := Finset.card_pos.mpr hh.hpair.2.2.1
  have hxc := Finset.card_le_card hh.hpair.1
  have hxp : X.card ≤ (locFloc279 A (1/16) V).card :=
    hcnt.symm ▸ le_max_right _ _
  have hn := Finset.card_pos.mp (hxpos.trans_le hxp)
  have hlo : (X.card:ℝ) ≤ ((locL279 A (1/16) V).card:ℝ) := by
    rw [card_locL279]
    exact_mod_cast hxp
  have hhi : ((locL279 A (1/16) V).card:ℝ) ≤ (2:ℝ)^1 * (hh.C.card:ℝ) := by
    rw [card_locL279, locFloc279, hcnt, Nat.cast_max]
    apply max_le
    · exact le_trans (by exact_mod_cast (Finset.card_le_card
        (Finset.inter_subset_right : sublevelFinset269 A (1/16) ∩ W ⊆ W)))
        (window_card_le286 hh hreg hρ)
    · have hxr : (X.card:ℝ) ≤ (hh.C.card:ℝ) := by exact_mod_cast hxc
      linarith [Nat.cast_nonneg (α := ℝ) hh.C.card]
  have hp : (0:ℝ) < (hh.C.card:ℝ) := by exact_mod_cast hxpos.trans_le hxc
  have hpow := card_le_pow_mul_of_stage2_279 hhi hh.hpair.2.2.2.2.2.2 hp
  refine ⟨V, hv, hn, hlo, by simpa using hhi, ?_⟩
  have hlp : (0:ℝ) < ((locL279 A (1/16) V).card:ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hxpos) hlo
  rw [div_le_div_iff₀ (by positivity) hlp, one_mul, mul_comm (X.card:ℝ)]
  exact hpow

/-- Sub372's pairing identity needs containment, not equality of the window. -/
theorem inner_padded {X Y B A2 : Finset G} {εs : ℝ} {b : G}
    {V : Finset G} (hV : locWindow279 X Y B ⊆ V) (hb : b ∈ B) :
    innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => subInd262 A2 εs (x + b))
      = innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => locFunc279 A2 εs V (x + b)) := by
  unfold innerExp259 expectReal259
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  show convR260 (densR259 X) (densR259 Y) x * subInd262 A2 εs (x + b)
      = convR260 (densR259 X) (densR259 Y) x
        * locFunc279 A2 εs V (x + b)
  by_cases hx : x ∈ pairSum279 X Y
  · have hxb : x + b ∈ V := by
      obtain ⟨u, hu, v, hv, huv⟩ := mem_pairSum279.mp hx
      have heq : x + b = u + v + b := by rw [← huv]
      rw [heq]
      exact hV (add_mem_locWindow279 hu hv hb)
    have hloc : locFunc279 A2 εs V (x + b)
        = subInd262 A2 εs (x + b) := by
      show subInd262 A2 εs (x + b) * indR269 V (x + b)
          = subInd262 A2 εs (x + b)
      rw [indR269_apply_mem hxb, mul_one]
    rw [hloc]
  · rw [conv_dens_apply_eq_zero_of_not_mem279 hx]
    simp

theorem abs_padded
    {X Y B' B A2 : Finset G} {εs ε85 : ℝ}
    {V : Finset G} (hV : locWindow279 X Y B ⊆ V)
    (hX : X.Nonempty) (hY : Y.Nonempty) (h0B : (0 : G) ∈ B) (hBsub : B' ⊆ B)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs V)) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs V)) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))))
    {b : G} (hb : b ∈ B') :
    |innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => subInd262 A2 εs (x + b))
      - innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A2 εs)| ≤ 4 * ε85 := by
  classical
  have hbB : b ∈ B := hBsub hb
  have hidb := inner_locFunc_eq_smul_triple279 (X := X) (Y := Y) (A2 := A2)
    (εs := εs) V b
  have hid0 := inner_locFunc_eq_smul_triple279 (X := X) (Y := Y) (A2 := A2)
    (εs := εs) V (0 : G)
  simp only [neg_zero, add_zero] at hid0
  have hh := hinv b hb (-b)
  simp only [neg_add_cancel] at hh
  rw [norm_sub_rev] at hh
  have hnormeq :
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs V)) (-b)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs V)) 0‖
      = |convR260 (convR260 (indR269 X) (indR269 Y))
          (indR269 (locL279 A2 εs V)) (-b)
        - convR260 (convR260 (indR269 X) (indR269 Y))
          (indR269 (locL279 A2 εs V)) 0| := by
    rw [triple269_cast, triple269_cast, ← Complex.ofReal_sub]
    exact norm_ofReal269 _
  rw [hnormeq] at hh
  have hSnn := smul_scalar_nonneg269 X Y
  have hcancel := smul_scalar_mul_h85_rhs269 hX hY ε85
  have hloc : |innerExp259 (convR260 (densR259 X) (densR259 Y))
        (fun x => locFunc279 A2 εs V (x + b))
      - innerExp259 (convR260 (densR259 X) (densR259 Y))
        (locFunc279 A2 εs V)| ≤ 4 * ε85 := by
    calc |innerExp259 (convR260 (densR259 X) (densR259 Y))
            (fun x => locFunc279 A2 εs V (x + b))
          - innerExp259 (convR260 (densR259 X) (densR259 Y))
            (locFunc279 A2 εs V)|
        = (((Fintype.card G : ℝ) / (X.card : ℝ))
            * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
          * |convR260 (convR260 (indR269 X) (indR269 Y))
              (indR269 (locL279 A2 εs V)) (-b)
            - convR260 (convR260 (indR269 X) (indR269 Y))
              (indR269 (locL279 A2 εs V)) 0| := by
          rw [hidb, hid0, ← mul_sub, abs_mul, abs_of_nonneg hSnn]
      _ ≤ (((Fintype.card G : ℝ) / (X.card : ℝ))
            * ((Fintype.card G : ℝ) / (Y.card : ℝ)))
          * (4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
              * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) :=
          mul_le_mul_of_nonneg_left hh hSnn
      _ = 4 * ε85 := hcancel
  have hAb := inner_padded (X := X) (Y := Y) (B := B)
    (A2 := A2) (εs := εs) hV hbB
  have hA0 : innerExp259 (convR260 (densR259 X) (densR259 Y))
        (subInd262 A2 εs)
      = innerExp259 (convR260 (densR259 X) (densR259 Y))
        (locFunc279 A2 εs V) := by
    have h := inner_padded (X := X) (Y := Y) (B := B)
      (A2 := A2) (εs := εs) (b := (0 : G)) hV h0B
    simpa using h
  rw [hAb, hA0]
  exact hloc

/-- **Local stage-3 translate package**: local h85 invariance +
trigger ⟹ translate `P'` with `⟨densP', subInd⟩ ≤ δ0 + 4ε85`
(Sub320 `stage3_translate_of_h85_16` shape, at `L_loc`). -/
theorem stage3_translate_padded {P X Y B' B A2 : Finset G} {εs δ0 ε85 : ℝ}
    {V : Finset G} (hV : locWindow279 X Y B ⊆ V)
    (hP : P.Nonempty) (hX : X.Nonempty) (hY : Y.Nonempty) (hPsub : P ⊆ B')
    (hBsub : B' ⊆ B) (h0B : (0 : G) ∈ B)
    (htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 εs) ≤ δ0)
    (hinv : ∀ t ∈ B', ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs V)) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 εs V)) x‖
        ≤ 4 * ε85 * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ)))) :
    ∃ P' : Finset G, ∃ t : G, P' = P.image (fun p => p + t) ∧ P'.Nonempty
      ∧ innerExp259 (densR259 P') (subInd262 A2 εs) ≤ δ0 + 4 * ε85 := by
  classical
  have hpair : ∀ t ∈ B',
      innerExp259 (convR260 (densR259 X) (densR259 Y))
          (fun x => subInd262 A2 εs (x + t))
        ≤ innerExp259 (convR260 (densR259 X) (densR259 Y))
          (subInd262 A2 εs) + 4 * ε85 := by
    intro t ht
    have h := abs_padded hV hX hY h0B hBsub hinv ht
    have h2 := (abs_le.mp h).2
    linarith
  have htriple := Sub316B3.triple_le_of_pairing_inv268 hP hPsub hpair
  have hle : innerExp259
        (convR260 (convR260 (densR259 P) (densR259 X)) (densR259 Y))
        (subInd262 A2 εs) ≤ δ0 + 4 * ε85 := by linarith [htriple, htrig]
  obtain ⟨t, ht⟩ := Sub316B3.exists_translate_inner_le268 hP hX hY hle
  exact ⟨P.image (fun p => p + t), t, rfl, hP.image _, ht⟩

#print axioms site_capacity
#print axioms padded_fit
#print axioms stage3_translate_padded

theorem ss_padded {Γ : Finset (AddChar G ℂ)} {ρη : ℝ}
    {X Y A2 V : Finset G} {Dpar : ℕ}
    (hρη : 0 ≤ ρη) (hX : X.Nonempty) (_hY : Y.Nonempty)
    (hFloc : (locFloc279 A2 (1 / 16)
      V).Nonempty)
    (hXleL : (X.card : ℝ)
      ≤ ((locL279 A2 (1 / 16)
        V).card : ℝ))
    (hηfit : (1 : ℝ) / (2 : ℝ) ^ Dpar ≤ (X.card : ℝ)
      / ((locL279 A2 (1/16) V).card : ℝ))
    (hKexists : ∃ K : ℝ, 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ ((sumset265 Y (bohrSet Γ ρη)).card : ℝ) ≤ K * (Y.card : ℝ)) :
    ∃ (Dexp K : ℝ),
      Ss51Output264 (Γ₀ := Γ) (ρ := ρη) (A := Y) (M := X)
        (L := locL279 A2 (1 / 16) V)
        (Dpar + 10) (1 / 512) Dexp
      ∧ 1 ≤ K ∧ K ≤ (2 : ℝ) ^ Dpar
      ∧ (1 : ℝ) / (2 : ℝ) ^ Dpar
        ≤ (X.card : ℝ)
          / ((locL279 A2 (1 / 16)
            V).card : ℝ)
      ∧ Dexp ≤ Css271 * ((Dpar : ℝ) + 2) ^ 4 := by
  classical
  obtain ⟨K, hK1, hKle, hdbl⟩ := hKexists
  have hLne : (locL279 A2 (1 / 16)
      V).Nonempty :=
    hFloc.image _
  have hLpos : (0 : ℝ) < ((locL279 A2 (1 / 16)
      V).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hηpos : (0 : ℝ) < (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        V).card : ℝ) :=
    div_pos hXpos hLpos
  have hη1 : (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        V).card : ℝ) ≤ 1 :=
    (div_le_one hLpos).mpr hXleL
  have hSS := ss51_unconditional268 (Γ₀ := Γ) (ρ := ρη) (A := Y) (M := X)
    (L := locL279 A2 (1 / 16) V)
    (ε := 1 / 512) (K := K)
    (η := (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        V).card : ℝ))
    (p := 3 * Real.log (2 / ((X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        V).card : ℝ))))
    hρη (by norm_num) (by norm_num) hX hLne rfl rfl hXleL hK1 hdbl
    (kk := Dpar + 10)
  have hDexp := dexp_bound274 (Dpar := Dpar)
    (η := (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        V).card : ℝ)) (K := K)
    hηpos hη1 hηfit hK1 hKle
  exact ⟨_, K, hSS, hK1, hKle, hηfit, hDexp⟩

/-- Adaptation of Sub372.local279. No nonempty-F-local or |X| ≤ |L_local|
    premise: pad the test set once. Return the h85 radius floor and a universal
    translate conclusion so the progression can be chosen AFTER Δ and ρ'. -/
theorem local_stage {A2 Bδ C X Y : Finset G} {Γ : Finset (AddChar G ℂ)}
    {rhoEta d d0 : ℝ} {k_in k2 k3 aB : ℕ} {K63n : ℕ}
    (hpair : Stage2Pair269 A2 (1 / 4) Bδ C X Y d k3)
    (hd0nn : 0 ≤ d0) (hdnn : 0 ≤ d) (hdle : d ≤ d0 + 1)
    (hkin : k_in = 4 * (Nat.ceil (d0 + 1) + 1))
    (hk2 : (k2 : ℝ) ≤ 22 * (k_in : ℝ))
    (hk3le : k3 ≤ max k2 257) (haB : aB ≤ 2)
    (hK63ge : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (hρpos : 0 < rhoEta) (hρ2 : rhoEta ≤ 2) (hreg : IsRegularBohr Γ rhoEta)
    (hΓpos : 0 < (Γ.card : ℝ))
    {V : Finset G}
    (hV : locWindow279 X Y (bohrSet Γ rhoEta) ⊆ V)
    (hFloc : (locFloc279 A2 (1 / 16) V).Nonempty)
    (hXleL : (X.card : ℝ) ≤ ((locL279 A2 (1 / 16) V).card : ℝ))
    (hfit : (1:ℝ) / 2^(Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB) ≤
      (X.card:ℝ) / ((locL279 A2 (1/16) V).card:ℝ))
    (hYgrow : ((sumset265 Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ aB * (Bδ.card : ℝ)) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ rhoEta ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
      ((Γ ∪ Δ).card : ℝ) ≤ (Γ.card : ℝ) + (K63n : ℝ) * (d0 + 2) ^ 8 ∧
      ((Γ ∪ Δ).card:ℝ) ≤ (Γ.card:ℝ) +
        4 * (2 * Css271 * (((Nat.ceil (2*d*(k3:ℝ)+1) + aB : ℕ):ℝ) + 2)^4 + 4 * Real.log 2) ∧
      rhoEta * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ (Nat.ceil (2*d*(k3:ℝ)+1) + aB)) / 512)
        / (8000000 * (Γ.card : ℝ)^2 *
          (1 + (2 * Css271 * (((Nat.ceil (2*d*(k3:ℝ)+1) + aB : ℕ):ℝ) + 2)^4
            + 4 * Real.log 2))) ≤ ρ' ∧
      ∀ P : Finset G, P.Nonempty → P ⊆ bohrSet (Γ ∪ Δ) ρ' →
        ∃ (P' : Finset G) (t : G), P' = P.image (fun p => p + t) ∧ P'.Nonempty ∧
          innerExp259 (densR259 P') (subInd262 A2 (1/16)) ≤ 1/64 := by
  classical
  obtain ⟨hXC, hYBδ, hX, hY, htrig4, hratioY, hratioX⟩ := hpair
  have htrig : innerExp259 (convR260 (densR259 X) (densR259 Y))
      (subInd262 A2 (1 / 16)) ≤ 1 / 128 := by
    have h := htrig4
    norm_num at h
    exact h
  have hBδne : Bδ.Nonempty := by
    obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYBδ hy⟩
  have hBδpos : (0 : ℝ) < (Bδ.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBδne
  have hYdbl : ((sumset265 Y (bohrSet Γ rhoEta)).card : ℝ)
      ≤ (2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB) * (Y.card : ℝ) :=
    card_le_pow_mul_of_stage2_279 hYgrow hratioY hBδpos
  have hpow4 : (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
      ≤ (525 : ℝ) ^ 4 * (d0 + 2) ^ 8 :=
    Dpar279_pow4_le279 hd0nn hdnn hdle hkin hk2 hk3le haB
  have hLne : (locL279 A2 (1 / 16)
      V).Nonempty :=
    hFloc.image _
  obtain ⟨Dexp, K, hSS, hK1, hKle, hηfit, hDexp⟩ :=
    ss_padded (Γ := Γ) hρpos.le hX hY hFloc hXleL hfit
      ⟨(2 : ℝ) ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB),
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2), le_refl _, hYdbl⟩
  have hLpos : (0 : ℝ) < ((locL279 A2 (1 / 16)
      V).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hLne
  have hηpos : (0 : ℝ) < (X.card : ℝ)
      / ((locL279 A2 (1 / 16)
        V).card : ℝ) :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr hX) hLpos
  obtain ⟨ν, k, hν0, hν1, hνle, hνlow, hdecay, hkEq⟩ :=
    exists_params271 hηpos hηfit
  subst hkEq
  have hD263bd : 2 * Dexp + 4 * Real.log 2
      ≤ 2 * Css271 * (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
        + 4 * Real.log 2 := by linarith [hDexp]
  obtain ⟨Δ, ρ'out, _T, _X', _z, _hTsub, _hXeq, _hzT, hρ'pos, hρ'le, hreg',
    hrank, hfloor, _hsize, _hclose, hinv, _hcs, _hD263T⟩ :=
    exists_km85_of_ss51_output264 (Γ₀ := Γ) (ρ := rhoEta) (A := Y) (M := X)
      (L := locL279 A2 (1 / 16) V)
      (ε := 1 / 512) (ν := ν)
      (η := (X.card : ℝ)
        / ((locL279 A2 (1 / 16)
          V).card : ℝ))
      (D263 := 2 * Css271
        * (((Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB : ℕ) : ℝ) + 2) ^ 4
        + 4 * Real.log 2)
      (Dexp := Dexp)
      (k := Nat.ceil (2 * d * (k3 : ℝ) + 1) + aB + 10)
      hρpos hρ2 hreg hΓpos hX hLne (by norm_num) hν0 hν1 rfl hνle hdecay
      hSS hD263bd
  have hBsub : bohrSet (Γ ∪ Δ) ρ'out ⊆ bohrSet Γ rhoEta := by
    intro z hz
    rw [mem_bohrSet] at hz ⊢
    intro γ hγ
    have h := hz γ (Finset.mem_union_left Δ hγ)
    linarith [hρ'le, h]
  have hinv_loc : ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'out, ∀ x : G,
      ‖convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 (1 / 16)
            V)) (x + t)
        - convExp (convExp (indFun263 X) (indFun263 Y))
          (indFun263 (locL279 A2 (1 / 16)
            V)) x‖
        ≤ 4 * (1 / 512 : ℝ) * (((X.card : ℝ) / (Fintype.card G : ℝ))
            * ((Y.card : ℝ) / (Fintype.card G : ℝ))) := by
    intro t ht x
    have h := hinv t ht x
    rw [convExp_triple_swap279 (X := X) (Y := Y) (x + t),
      convExp_triple_swap279 (X := X) (Y := Y) x]
    have hscale : ((Y.card : ℝ) / (Fintype.card G : ℝ))
        * ((X.card : ℝ) / (Fintype.card G : ℝ))
        = ((X.card : ℝ) / (Fintype.card G : ℝ))
          * ((Y.card : ℝ) / (Fintype.card G : ℝ)) := mul_comm _ _
    rw [hscale] at h
    exact h

  let D := Nat.ceil (2*d*(k3:ℝ)+1) + aB
  have hD0 : (0 : ℝ) ≤ 2*Css271*((D:ℝ)+2)^4 + 4*Real.log 2 := by
    have hC := Css271_nonneg271
    have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have hden : (0:ℝ) < 8000000 * (Γ.card:ℝ)^2 *
      (1 + (2*Css271*((D:ℝ)+2)^4 + 4*Real.log 2)) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hΓpos 2)) (by linarith)
  have hu := rho'_floor_uniform271 hρpos.le hνlow hden hfloor
  have hallo := rank_allowance274 Css271_nonneg271 (M := (525 : ℝ) ^ 4)
    (by positivity) hK63ge hd0nn hpow4
  refine ⟨Δ, ρ'out, hρ'pos, hρ'le, hreg', by linarith [hrank, hallo], hrank, hu, ?_⟩
  intro P hPne hPsub
  obtain ⟨P', t, hP'eq, hP'ne, ht⟩ :=
    stage3_translate_padded (εs := 1 / 16) (δ0 := 1 / 128) (ε85 := 1 / 512)
      hV hPne hX hY hPsub hBsub (zero_mem_bohrSet hρpos.le) htrig hinv_loc
  exact ⟨P', t, hP'eq, hP'ne, by linarith [ht]⟩

#print axioms local_stage
theorem fit_from_window {A X Y B Bδ C : Finset G} {d : ℝ} {k3 : ℕ}
    (hh : Stage2Pair269 A (1/4) Bδ C X Y d k3)
    (hcap : X.card ≤ (sublevelFinset269 A (1/16)).card)
    (hwin : ((locWindow279 X Y B).card : ℝ) ≤ (2:ℝ)^1 * (C.card : ℝ)) :
    ∃ V : Finset G, locWindow279 X Y B ⊆ V ∧ (locFloc279 A (1/16) V).Nonempty ∧
      (X.card:ℝ) ≤ ((locL279 A (1/16) V).card:ℝ) ∧
      ((locL279 A (1/16) V).card:ℝ) ≤ 2 * (C.card:ℝ) ∧
      (1:ℝ) / 2 ^ (Nat.ceil (2 * d * (k3 : ℝ) + 1) + 1)
          ≤ (X.card:ℝ) / ((locL279 A (1/16) V).card:ℝ) := by
  let W := locWindow279 X Y B
  obtain ⟨V, hv, hcnt⟩ := pad (W := W) hcap
  have hxpos := Finset.card_pos.mpr hh.2.2.1
  have hxc := Finset.card_le_card hh.1
  have hxp : X.card ≤ (locFloc279 A (1/16) V).card :=
    hcnt.symm ▸ le_max_right _ _
  have hn := Finset.card_pos.mp (hxpos.trans_le hxp)
  have hlo : (X.card:ℝ) ≤ ((locL279 A (1/16) V).card:ℝ) := by
    rw [card_locL279]
    exact_mod_cast hxp
  have hhi : ((locL279 A (1/16) V).card:ℝ) ≤ (2:ℝ)^1 * (C.card:ℝ) := by
    rw [card_locL279, locFloc279, hcnt, Nat.cast_max]
    apply max_le
    · exact le_trans (by exact_mod_cast (Finset.card_le_card
        (Finset.inter_subset_right : sublevelFinset269 A (1/16) ∩ W ⊆ W)))
        hwin
    · have hxr : (X.card:ℝ) ≤ (C.card:ℝ) := by exact_mod_cast hxc
      linarith [Nat.cast_nonneg (α := ℝ) C.card]
  have hp : (0:ℝ) < (C.card:ℝ) := by exact_mod_cast hxpos.trans_le hxc
  have hpow := card_le_pow_mul_of_stage2_279 hhi hh.2.2.2.2.2.2 hp
  refine ⟨V, hv, hn, hlo, by simpa using hhi, ?_⟩
  have hlp : (0:ℝ) < ((locL279 A (1/16) V).card:ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hxpos) hlo
  rw [div_le_div_iff₀ (by positivity) hlp, one_mul, mul_comm (X.card:ℝ)]
  exact hpow


open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub281Km6
open Erdos787Analytic.Sub282Km58
open Erdos787Analytic.Sub284Km411
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage
open Erdos787Analytic.Sub294Km810
open Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub297OneStep
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub276Km5
open Erdos787Analytic.Sub312Bridges
open Erdos787Analytic.Sub316B3
open Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub321M45
open Erdos787Analytic.Sub330M1aResid
open Erdos787Analytic.Sub344EtaFit
open Erdos787Analytic.Sub350DblEta
open scoped Function

set_option maxRecDepth 4096 in
/-- Flexible, regular first dilate; directly fix the stage-2 exponent. -/
theorem regular_pair {A : Finset G} {Γ : Finset (AddChar G ℂ)} {ρ η d0 : ℝ} {k : ℕ}
    (hA : A.Nonempty) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hsmall : 100 * η * (Γ.card:ℝ) ≤ 1/16)
    (hηle : η ≤ 1 / (100 * (Γ.card:ℝ)))
    (hk : 1 ≤ k) (hreg : IsRegularBohr Γ ρ)
    (hdens : (2:ℝ)^(-(d0+1)) ≤ (A.card:ℝ)/(Fintype.card G:ℝ))
    (hnorm : 1 + 1/4 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ)) (starDens259 A) k) :
    ∃ (X Y : Finset G) (θ : G) (d : ℝ), 0 ≤ d ∧ d ≤ d0+1 ∧
      Stage2Pair269 A (1/4) (bohrSet Γ (η*ρ))
        ((bohrSet Γ ρ).image (fun b => θ - b)) X Y d (max k 257) := by
  classical
  let ε0 : ℝ := 1/4
  have hε0 : 0 < ε0 := by norm_num [ε0]
  have hε1 : ε0 ≤ 1 := by norm_num [ε0]
  have hηpos := hη
  have hB0ne : (bohrSet Γ ρ).Nonempty := ⟨0, zero_mem_bohrSet hρ⟩
  have hloss0 : 0 ≤ 100 * η * (Γ.card : ℝ) := by positivity
  obtain ⟨θ, _hθmem, hnormθ⟩ :=
    stage1_package_of_smoothing263 (ε0 := ε0) hA hρ hη.le hk hε0.le
      hloss0 (by linarith) hnorm
      (fun f hf => cor710_of_isRegular262 hρ hη hηle hreg hf)
      (pow_gap263 hε0.le hε1 hk hloss0 (by unfold ε0; linarith))
  have hBδne : (bohrSet Γ (η * ρ)).Nonempty :=
    ⟨0, zero_mem_bohrSet (mul_nonneg hηpos.le hρ)⟩
  have hCne : ((bohrSet Γ ρ).image (fun b => θ - b)).Nonempty :=
    hB0ne.image _
  have hstage1norm : 1 + 2 * (ε0 / 4) ≤ knormLoc261
      (convR260 (densR259 (bohrSet Γ (η * ρ)))
        (densR259 ((bohrSet Γ ρ).image (fun b => θ - b))))
      (starDens259 A) k := by
    have e : (1 : ℝ) + 2 * (ε0 / 4) = 1 + ε0 / 2 := by ring
    rw [e]
    exact hnormθ
  obtain ⟨d, hd, hd0, hd1⟩ := d_le_of_density274 hA hdens
  set ε : ℝ := ε0 / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hεle1 : ε ≤ 1 := by rw [hεdef]; linarith
  set a : ℝ := (2 : ℝ) ^ (-(ε / 2)) with hadef
  have ha0 : 0 ≤ a := by
    rw [hadef]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  have ha1 : a < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have heq : a = ((2 : ℝ) ^ (ε / 2))⁻¹ := by
      rw [hadef, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, heqn⟩ : ∃ n : ℕ, n = 257 := ⟨257, rfl⟩
  have ha256 : a ^ 256 = 1 / 256 := by
    have ha : a = (2:ℝ)^(-(1/32:ℝ)) := by norm_num [a, ε, ε0]
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have e : (-(1 / 32 : ℝ)) * ((256 : ℕ) : ℝ) = -(8 : ℝ) := by norm_num
    rw [e, show (-(8 : ℝ)) = -(((8 : ℕ) : ℝ)) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have hn : a ^ n < ε / 16 := by
    rw [heqn, show 257 = 256 + 1 by rfl]
    rw [pow_succ, ha256]
    rw [hεdef]; unfold ε0; linarith only [ha1]
  set k' : ℕ := max k n with hk'def
  have hk'ge : k ≤ k' := le_max_left _ _
  have hnge : n ≤ k' := le_max_right _ _
  have hapow : a ^ k' ≤ a ^ n := pow_le_pow_of_le_one ha0 ha1.le hnge
  have hbound : 2 * a ^ k' ≤ ε / 8 := by linarith [hn, hapow]
  -- Cor. 4.13 at (Bδ, C) (Sub312:894-896); hw2 retained verbatim.
  obtain ⟨B', C', hB'sub, hC'sub, _hw1, hw2, _hsizeprod, hsizeB, hsizeC⟩ :=
    cor413_local_witness262 hA hBδne hCne hk hk'ge hεpos.le hεle1 hd
      (by exact hstage1norm)
  have hsizepos : (0 : ℝ) < (1 / 2) * (2 : ℝ) ^ (-(2 * d * (k' : ℝ))) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB'ne : B'.Nonempty :=
    nonempty_of_ratio_pos263 hBδne (lt_of_lt_of_le hsizepos hsizeB)
  have hC'ne : C'.Nonempty :=
    nonempty_of_ratio_pos263 hCne (lt_of_lt_of_le hsizepos hsizeC)
  have htrig : innerExp259 (convR260 (densR259 C') (densR259 B'))
        (subInd262 A (ε0 / 4)) ≤ (ε0 / 4) / 8 := by
    calc innerExp259 (convR260 (densR259 C') (densR259 B'))
          (subInd262 A (ε0 / 4))
        = innerExp259 (convDens262 B' C') (sublevelInd262 A ε) := by
          rw [subInd_eq_sublevel263]
          congr 1
          funext x
          exact convR260_comm263 _ _ x
      _ ≤ 2 * (((2 : ℝ) ^ (-(ε / 2))) ^ k') := hw2
      _ ≤ ε / 8 := hbound
      _ = (ε0 / 4) / 8 := by rw [hεdef]
  rw [← heqn]
  exact ⟨C', B', θ, d, hd0, hd1, hC'sub, hB'sub, hC'ne, hB'ne, htrig, hsizeB, hsizeC⟩

omit [DecidableEq G] in
theorem reg_step {Γ : Finset (AddChar G ℂ)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (he : 0 < η) (hle : η ≤ 1/(100*(Γ.card:ℝ)))
    (hbudget : 100*η*(Γ.card:ℝ) ≤ 1) :
    ((bohrSet Γ ((1+η)*ρ)).card:ℝ) ≤ (2:ℝ)^1 * ((bohrSet Γ ρ).card:ℝ) :=
  (hreg η he hle).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem window_flexible {Γ : Finset (AddChar G ℂ)} {ρ η t : ℝ} {X Y : Finset G} {θ : G}
    (hreg : IsRegularBohr Γ ρ) (he : 0 < η) (hle : 2*η ≤ 1/(100*(Γ.card:ℝ)))
    (hbudget : 100*η*(Γ.card:ℝ) ≤ 1/16)
    (hX : X ⊆ (bohrSet Γ ρ).image (fun b => θ - b)) (hY : Y ⊆ bohrSet Γ (η*ρ))
    (ht : t ≤ η*ρ) :
    ((locWindow279 X Y (bohrSet Γ t)).card:ℝ) ≤ (2:ℝ)^1 * ((bohrSet Γ ρ).card:ℝ) := by
  have hs : locWindow279 X Y (bohrSet Γ t) ⊆
      (bohrSet Γ ((1+2*η)*ρ)).image (fun b => θ + b) := by
    intro z hz
    obtain ⟨⟨u,v⟩, hp, hpz⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    obtain ⟨x,hx,y,hy,heq⟩ := mem_pairSum279.mp hu
    obtain ⟨c,hc,hcx⟩ := Finset.mem_image.mp (hX hx)
    have hv' : v ∈ bohrSet Γ (η*ρ) := by
      rw [mem_bohrSet] at hv ⊢
      exact fun γ hγ => (hv γ hγ).trans ht
    have hu' := add_mem_bohrSet (add_mem_bohrSet (neg_mem_bohrSet hc) (hY hy)) hv'
    rw [show ρ + η*ρ + η*ρ = (1+2*η)*ρ by ring] at hu'
    refine Finset.mem_image.mpr ⟨-c + y + v, hu', ?_⟩
    change θ - c = x at hcx
    rw [← hpz, ← heq, ← hcx]
    abel
  exact (show ((locWindow279 X Y (bohrSet Γ t)).card:ℝ) ≤
      ((bohrSet Γ ((1+2*η)*ρ)).card:ℝ) by
    exact_mod_cast (Finset.card_le_card hs).trans Finset.card_image_le).trans
      (reg_step hreg (by positivity) hle (by linarith))

/- Direct local route from the outer norm. Both regular small scales are chosen
    here. No exponential rank/ambient-volume term and no universal hFloc.
    rho/(4*(1600*|Γ|)^2) ≤ t is the cost for the input to h85. -/
set_option maxHeartbeats 1200000 in
theorem from_norm {A : Finset G} {Γ : Finset (AddChar G ℂ)} {ρ d0 : ℝ} {k K63n : ℕ}
    (hA : A.Nonempty) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hg : 1 ≤ Γ.card)
    (hreg : IsRegularBohr Γ ρ)
    (hcap : ((bohrSet Γ ρ).card:ℝ) ≤ (Fintype.card G:ℝ) / 17)
    (hd0 : 0 ≤ d0)
    (hdens : (2:ℝ)^(-(d0+1)) ≤ (A.card:ℝ)/(Fintype.card G:ℝ))
    (hk : 1 ≤ k) (hkt : (k:ℝ) ≤ 22 * ((4 * (Nat.ceil (d0+1) + 1) : ℕ) : ℝ))
    (hK : 8 * (525 : ℝ) ^ 4 * Css271 + 16 ≤ (K63n : ℝ))
    (hnorm : 1 + 1/4 ≤ knormLoc261 (starDens259 (bohrSet Γ ρ)) (starDens259 A) k) :
    ∃ (D : ℕ) (t : ℝ) (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      ((D:ℝ)+2)^4 ≤ (525:ℝ)^4 * (d0+2)^8 ∧
      ρ / (4 * (1600 * (Γ.card:ℝ))^2) ≤ t ∧ t ≤ ρ ∧
      0 < ρ' ∧ ρ' ≤ t ∧ IsRegularBohr (Γ ∪ Δ) ρ' ∧
      ((Γ ∪ Δ).card:ℝ) ≤ (Γ.card:ℝ) + (K63n:ℝ) * (d0+2)^8 ∧
      ((Γ ∪ Δ).card:ℝ) ≤ (Γ.card:ℝ) +
        4 * (2 * Css271 * ((D:ℝ)+2)^4 + 4 * Real.log 2) ∧
      t * (Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ D) / 512)
        / (8000000 * (Γ.card : ℝ)^2 *
          (1 + (2 * Css271 * ((D:ℝ)+2)^4 + 4 * Real.log 2))) ≤ ρ' ∧
      ∀ P : Finset G, P.Nonempty → P ⊆ bohrSet (Γ ∪ Δ) ρ' →
        ∃ (P' : Finset G) (z : G), P' = P.image (fun p => p + z) ∧ P'.Nonempty ∧
          innerExp259 (densR259 P') (subInd262 A (1/16)) ≤ 1/64 := by
  classical
  have hgr : (1:ℝ) ≤ (Γ.card:ℝ) := by exact_mod_cast hg
  have hgp : (0:ℝ) < (Γ.card:ℝ) := by linarith
  let u : ℝ := 1 / (1600 * (Γ.card:ℝ))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := (div_le_one (by positivity : (0:ℝ)<1600*(Γ.card:ℝ))).mpr (by linarith)
  have hu2 : 2*u ≤ 1 / (100 * (Γ.card:ℝ)) := by
    unfold u
    field_simp
    norm_num
  have hu3 : 100 * u * (Γ.card:ℝ) = 1 / 16 := by
    unfold u
    field_simp
    ring
  have hule : u * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hu1
  obtain ⟨b, hb0, hb1, hbreg⟩ := exists_isRegularBohr_dilate
    (Γ := Γ) (ρ := u*ρ) (by positivity) (by linarith)
  have hb : 0 < b := (by positivity : 0 < u*ρ/2).trans_le hb0
  let η := b / ρ
  have heta : 0 < η := div_pos hb hρ
  have heq : η * ρ = b := div_mul_cancel₀ _ hρ.ne'
  have he : η ≤ u := (div_le_iff₀ hρ).mpr hb1
  have hes : 100 * η * (Γ.card:ℝ) ≤ 1 / 16 := by
    rw [← hu3]; gcongr
  obtain ⟨X,Y,θ,d,hd,hdle,hpair⟩ :=
    regular_pair hA hρ.le heta hes (by linarith) hk hreg hdens hnorm
  rw [heq] at hpair
  have hub : u*b ≤ b := mul_le_of_le_one_left hb.le hu1
  obtain ⟨t, ht0, ht1, htreg⟩ := exists_isRegularBohr_dilate
    (Γ := Γ) (ρ := u*b) (by positivity) (by linarith)
  have ht : 0 < t := (by positivity : 0 < u*b/2).trans_le ht0
  have htr : t ≤ ρ := ht1.trans (hub.trans (hb1.trans hule))
  have htl : ρ / (4 * (1600 * (Γ.card:ℝ))^2) ≤ t := by
    calc
      _ = u * (u * ρ / 2) / 2 := by unfold u; ring
      _ ≤ u*b/2 := by gcongr
      _ ≤ _ := ht0
  have hYgrow : ((sumset265 Y (bohrSet Γ t)).card:ℝ) ≤ (2:ℝ)^1 * ((bohrSet Γ b).card:ℝ) := by
    have hs : bohrSet Γ t ⊆ bohrSet Γ (u*b) := by
      intro z hz
      rw [mem_bohrSet] at hz ⊢
      exact fun γ hγ => (hz γ hγ).trans ht1
    have hsub := bohr_sum_subset269 hpair.2.1 hs
    rw [show b + u*b = (1+u)*b by ring] at hsub
    exact (show ((sumset265 Y (bohrSet Γ t)).card:ℝ) ≤
        ((bohrSet Γ ((1+u)*b)).card:ℝ) by exact_mod_cast Finset.card_le_card hsub).trans
      (reg_step hbreg hu (by linarith) (by linarith))
  have hcard : ((bohrSet Γ ρ).image (fun a => θ - a)).card = (bohrSet Γ ρ).card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact sub_right_injective hxy
  have hxcap : X.card ≤ (sublevelFinset269 A (1/16)).card := by
    have hF := hcap.trans (card_negSublevel_ge275 hA)
    rw [card_negSublevel269] at hF
    exact (Finset.card_le_card hpair.1).trans (hcard.le.trans (by exact_mod_cast hF))
  have hy : Y ⊆ bohrSet Γ (η*ρ) := by rw [heq]; exact hpair.2.1
  have hw := window_flexible hreg heta (by linarith) hes hpair.1 hy
    (t := t) (by rw [heq]; exact ht1.trans hub)
  rw [← hcard] at hw
  obtain ⟨V, hv, hn, hXle, _, hf⟩ := fit_from_window hpair hxcap hw
  have hD := Dpar279_pow4_le279 hd0 hd hdle rfl hkt
    (le_refl (max k 257)) (by decide : 1 ≤ 2)
  obtain ⟨Δ, ρ', hp, hpt, hreg', hrank, hr85, hfloor, htrans⟩ :=
    local_stage hpair hd0 hd hdle rfl hkt (le_refl (max k 257))
      (by decide : 1 ≤ 2) hK ht (by linarith) htreg hgp hv hn hXle hf hYgrow
  exact ⟨_, t, Δ, ρ', hD, htl, htr, hp, hpt, hreg', hrank, hr85, hfloor, htrans⟩

#print axioms regular_pair
#print axioms from_norm

end Erdos787Analytic.Sub405Local403.Padding

/-! Global quantifiers are inconsistent. Use the actual adjusted radius instead. -/
open Erdos787Analytic Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub399Capstone13
namespace Erdos787Analytic.Sub405Local403.Rho

theorem not_rho_log : ¬ RhoLog283 := by
  intro h
  let d : ℝ := max 30 (Lb272 K63_278)
  have hd : 30 ≤ d := le_max_left _ _
  have hl : Lb272 K63_278 ≤ d + 2 := by
    have : Lb272 K63_278 ≤ d := le_max_right _ _
    linarith
  let x := (d + 2)^2 + 1
  have hp : 0 < (2:ℝ)^x := by positivity
  have hle : 1 ≤ (2:ℝ)^x :=
    Real.one_le_rpow (by norm_num) (by unfold x; positivity)
  have hb := h (ρ := 1 / (2:ℝ)^x) hd hl (by positivity) ((div_le_one hp).mpr hle)
  rw [one_div_one_div, Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num)] at hb
  unfold x at hb
  linarith

theorem no_legacy_record : ¬ Nonempty KmInputs283 := by
  rintro ⟨h⟩
  exact not_rho_log h.hRho283.1

theorem pofWeak {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} :
    ∀ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ →
    IsRegularBohr (Γ ∪ Δ) ρ' → ∃ P : Finset G, P.Nonempty ∧ P ⊆ bohrSet (Γ ∪ Δ) ρ' := by
  intro Δ ρ' hp _ _
  exact ⟨{0}, Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr
    (zero_mem_bohrSet hp.le)⟩

/-- Weaker radius than Sub393: δ/12 suffices, with the SAME Lb+11 coefficient. -/
theorem rho_at_adjusted {δ ρ rn d0 : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hδpos : 0 < δ) (hrnpos : 0 < rn)
    (hρge : δ / 12 ≤ ρ) (hδeq : δ = (1 / 512) / (2 * rn))
    (hrnbound : rn ≤ Rmax272 K63 (d0 + 2)) :
    Real.logb 2 (1 / ρ) ≤ (Lb272 K63 + 11) * (d0 + 2) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ d0 + 2 := by linarith
  have hρpos : (0 : ℝ) < ρ :=
    lt_of_lt_of_le (by positivity) hρge
  have hle1 : (1 : ℝ) / ρ ≤ 16384 * rn := by
    have h := one_div_le_one_div_of_le (show (0:ℝ) < δ / 12 by positivity) hρge
    refine h.trans ?_
    rw [hδeq]
    have he : (1:ℝ) / ((1 / 512 / (2 * rn)) / 12) = 12288 * rn := by
      field_simp
      ring
    rw [he]
    linarith
  have hlog1 : Real.logb 2 (1 / ρ) ≤ 14 + Real.logb 2 rn := by
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 1 / ρ) hle1
    have hsplit : Real.logb 2 (16384 * rn) = 14 + Real.logb 2 rn := by
      rw [Real.logb_mul (by norm_num) hrnpos.ne']
      have e : (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
      rw [e, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rwa [hsplit] at hmono
  have hlogr : Real.logb 2 rn ≤ Lb272 K63 * (d0 + 2) :=
    le_trans (Real.logb_le_logb_of_le (by norm_num) hrnpos hrnbound)
      (logb2_Rmax272_le K63 hX1)
  have hXX : d0 + 2 ≤ (d0 + 2) ^ 2 := by
    calc d0 + 2 = (d0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d0 + 2) ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX2ge1 : (1 : ℝ) ≤ (d0 + 2) ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (d0 + 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hX1 2
  have h1 : Lb272 K63 * (d0 + 2) ≤ Lb272 K63 * (d0 + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hXX (Lb272_nonneg K63)
  have h2 : (14 : ℝ) ≤ 11 * (d0 + 2) ^ 2 := by nlinarith [sq_nonneg d0]
  nlinarith [hlog1, hlogr, h1, h2]

#print axioms no_legacy_record
#print axioms pofWeak
#print axioms rho_at_adjusted

/-- Local stage input radius after two regular dilations. -/
theorem rho_local {ρ t d0 g : ℝ} {K63 : ℕ}
    (hd0 : 0 ≤ d0) (hg : 0 < g) (hr : 0 < ρ)
    (hρlog : Real.logb 2 (1 / ρ) ≤ (Lb272 K63 + 11) * (d0 + 2)^2)
    (ht : ρ / (4 * (1600*g)^2) ≤ t) (hgmax : g ≤ Rmax272 K63 (d0+2)) :
    Real.logb 2 (1/t) ≤ (2 * Lb272 K63 + 17) * (d0+2)^2 := by
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hub : (1:ℝ)/t ≤ ((1:ℝ)/ρ) * ((2:ℝ)^24 * g^2) := by
    calc
      _ ≤ (1:ℝ)/(ρ/(4*(1600*g)^2)) := one_div_le_one_div_of_le (by positivity) ht
      _ = (1:ℝ)/ρ * (10240000*g^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 1/t) hub
  rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hh
  push_cast at hh
  have hX : (1:ℝ) ≤ d0 + 2 := by linarith
  have hlogg : Real.logb 2 g ≤ Lb272 K63 * (d0+2) :=
    (Real.logb_le_logb_of_le (by norm_num) hg hgmax).trans (logb2_Rmax272_le K63 hX)
  have hmul := mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg d0] : 2 * (d0 + 2) ≤ (d0+2)^2) (Lb272_nonneg K63)
  linarith [sq_nonneg d0]

#print axioms rho_local
end Erdos787Analytic.Sub405Local403.Rho

namespace Erdos787Analytic.Sub405Local403.Local
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub393Hfit283

noncomputable def localCoeff : ℝ :=
  Chlog285 (2 * Lb272 K63_278 + 17) (Lb272 K63_278 + 4) (Lb272 K63_278) + 1

theorem localCoeff_eq : localCoeff = 5 * Lb272 K63_278 + 324 := by
  unfold localCoeff Chlog285
  ring

set_option maxHeartbeats 1200000 in
/-- Direct replacement for the call at Sub399:4193-4196. This uses the SAME
    produced radius and progression for the size bound and density gain.
    No global eta budget, no Floc hypothesis, no ∀ Δ ρ' log bound. -/
theorem density_increment {r' : ℕ} {Ns' m : Fin r' → ℕ} [∀ i, NeZero (Ns' i)]
    {Γ : Finset (AddChar (∀ i, ZMod (Ns' i)) ℂ)} {ρ δ rn : ℝ}
    {A2 : Finset (∀ i, ZMod (Ns' i))} {d0 : ℝ} {k : ℕ}
    (hprime : ∀ i, Nat.Prime (Ns' i) ∧ Ns' i ≠ 2) (hinj : Function.Injective Ns')
    (hA : A2.Nonempty) (hk : 1 ≤ k)
    (hkt : (k:ℝ) ≤ 22 * ((4 * (Nat.ceil (d0+1) + 1) : ℕ) : ℝ))
    (hreg : IsRegularBohr Γ ρ) (hρfloor : δ / 12 < ρ) (hρle1 : ρ ≤ 1)
    (hΓ1 : 1 ≤ Γ.card) (hΓcard : Γ.card = r')
    (hrank : (r':ℝ) ≤ rn) (hrn : rn ≤ Rmax272 K63_278 (d0 + 2))
    (hδeq : δ = (1/512) / (2 * rn))
    (hlarge : ∀ i, 3 ≤ δ * (Ns' i : ℝ))
    (hm : ∀ i, m i ≤ shrunkM265 δ Ns' i) (hB : doubledCube263 Ns' m = bohrSet Γ ρ)
    (hd0 : 0 ≤ d0) (hdens : (2:ℝ)^(-(d0+1)) ≤
      (A2.card:ℝ)/(Fintype.card (∀ i, ZMod (Ns' i)):ℝ))
    (hnorm : 1 + (1 / 4 : ℝ) ≤ Erdos787Analytic.Sub282Km58.knormLoc261
      (starDens259 (bohrSet Γ ρ)) (starDens259 A2) k) :
    ∃ P : Finset (∀ i, ZMod (Ns' i)), ∃ rprog : ℕ,
      ∃ θ : ∀ i, ZMod (Ns' i), IsProperProg262 P rprog
      ∧ P ⊆ (bohrSet Γ ρ).image (fun β => β + θ)
      ∧ (rprog : ℝ) ≤ (Γ.card:ℝ) + (K63_278:ℝ) * (d0+2)^8
      ∧ (Fintype.card (∀ i, ZMod (Ns' i)):ℝ) *
        (2:ℝ)^(-((localCoeff * (K63_278:ℝ)) * (d0+2)^10
          + localCoeff * (d0+2)^2 * ((r':ℝ)+1))) ≤ (P.card : ℝ)
      ∧ (1 + (1 / 4 : ℝ) / 8) * ((A2.card : ℝ)
          / ((Fintype.card (∀ i, ZMod (Ns' i))) : ℝ))
        ≤ ((A2 ∩ P).card : ℝ) / (P.card : ℝ) := by
  classical
  have hg : (1:ℝ) ≤ (Γ.card:ℝ) := by exact_mod_cast hΓ1
  have hgg : (Γ.card:ℝ) ≤ (r':ℝ) := by exact_mod_cast hΓcard.le
  have hΓmax := hgg.trans (hrank.trans hrn)
  have hrn1 : (1:ℝ) ≤ rn := hg.trans (hgg.trans hrank)
  have hrp : 0 < rn := by linarith
  have hd : 0 < δ := by rw [hδeq]; positivity
  have hδ : δ ≤ 1/1024 := by
    rw [hδeq, div_le_iff₀ (by positivity : (0:ℝ)<2*rn)]
    linarith
  have hρpos : 0 < ρ := by linarith
  have hcap : ((bohrSet Γ ρ).card:ℝ) ≤ (Fintype.card (∀ i, ZMod (Ns' i)):ℝ)/17 := by
    rw [← hB]
    exact eta_upper_of_scaled (hΓ1.trans hΓcard.le) hd.le hδ hlarge hm (Finset.Subset.refl _)
  obtain ⟨D, s, Δ, ρ', hpow, hslow, hsle, hp, hps, _, _, hr85, hf, hall⟩ :=
    Erdos787Analytic.Sub405Local403.Padding.from_norm hA hρpos hρle1 hΓ1 hreg hcap hd0 hdens hk hkt
      K63_278_ge525 hnorm
  have hρlog := Erdos787Analytic.Sub405Local403.Rho.rho_at_adjusted hd0 hd hrp hρfloor.le hδeq hrn
  have hslog := Erdos787Analytic.Sub405Local403.Rho.rho_local hd0 (by linarith : 0 < (Γ.card:ℝ))
    hρpos hρlog hslow hΓmax
  have hcoef : 0 ≤ 2 * Lb272 K63_278 + 17 := by linarith [Lb272_nonneg K63_278]
  obtain ⟨P, rprog, θ', hprog, hPne, hPsmall, hPsubS, hrank, hsize⟩ :=
    hpof285_at_produced_pair hprime hinj (hp.trans_le hps) (hsle.trans hρle1)
      hΓ1 hgg hd0 hcoef hpow hΓmax hslog hp hps hf hr85
  have hPsub : P ⊆ (bohrSet Γ ρ).image (fun β => β + θ') := by
    refine hPsubS.trans (Finset.image_mono _ ?_)
    intro a ha
    rw [mem_bohrSet] at ha ⊢
    exact fun γ hγ => (ha γ hγ).trans hsle
  obtain ⟨P', t, hP'eq, hP'ne, hP'inner⟩ := hall P hPne hPsmall
  have hε0' : (0 : ℝ) ≤ (1 / 4 : ℝ) / 4 := by norm_num
  have hε1' : (1 / 4 : ℝ) / 4 ≤ 1 := by norm_num
  have hP'inner' : innerExp259 (densR259 P') (subInd262 A2 ((1 / 4 : ℝ) / 4))
      ≤ (1 / 4 : ℝ) / 4 / 4 := by
    have e1 : ((1 / 4 : ℝ) / 4) = 1 / 16 := by norm_num
    have e2 : ((1 / 4 : ℝ) / 4 / 4) = 1 / 64 := by norm_num
    rw [e2, e1]
    exact hP'inner
  have hstar := inner_star_ge_of_inner_ind_le262 hA hP'ne hε0' hε1' hP'inner'
  have heq8 : ((1 / 4 : ℝ) / 4) / 2 = (1 / 4 : ℝ) / 8 := by norm_num
  obtain ⟨b, _hbA, hb⟩ := exists_translate_density_ge262 hA hP'ne
    (η := (1 / 4 : ℝ) / 8) (by rw [← heq8]; exact hstar)
  have hprog' : IsProperProg262 P' rprog := by
    rw [hP'eq]
    exact hprog.translate262 t
  have hcP' : (P'.card : ℝ) = (P.card : ℝ) := by
    rw [hP'eq]
    exact_mod_cast card_image_add262 P t
  have hcP'' : ((P'.image (fun p => p + b)).card : ℝ) = (P'.card : ℝ) := by
    exact_mod_cast card_image_add262 P' b
  have hP''ne : (P'.image (fun p => p + b)).Nonempty := hP'ne.image _
  have hP''pos : (0 : ℝ) < ((P'.image (fun p => p + b)).card : ℝ) :=
    cardA_posR259 hP''ne
  have hGpos : (0 : ℝ) < (Fintype.card (∀ i, ZMod (Ns' i)) : ℝ) :=
    cardG_posR259 (G := ∀ i, ZMod (Ns' i))
  refine ⟨P'.image (fun p => p + b), rprog, θ' + (t + b),
    hprog'.translate262 b, ?_, hrank, ?_, ?_⟩
  · rw [hP'eq]
    exact prog_subset_translate262 hPsub
  · rw [hcP'', hcP']
    simp only [zero_mul, add_zero] at hsize
    exact hsize
  · rw [← mul_div_assoc, div_le_div_iff₀ hGpos hP''pos, hcP'']
    exact hb

#print axioms density_increment
end Erdos787Analytic.Sub405Local403.Local
