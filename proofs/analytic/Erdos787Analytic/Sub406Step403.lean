import Erdos787Analytic.Sub404Adjusted403
import Erdos787Analytic.Sub405Local403
import Erdos787Analytic.Sub369Rank2Red

/-! Interface test. A nice output is now consumed to a new integer box, not
    just to a cyclic progression. Contains no KmInputs record argument. -/
open Erdos787Analytic
open Erdos787Analytic.Sub285Km7
open Erdos787Analytic.Sub281Km6 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub295Km89Avg
open Erdos787Analytic.Sub301Ex73 Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub324PrimeSmall Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub338PrimeStrong Erdos787Analytic.Sub347Red810
open Erdos787Analytic.Sub349Ex73Adj Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub404Adjusted403 Erdos787Analytic.Sub405Local403.Local
namespace Erdos787Analytic.Sub406Step403

noncomputable def loss (d0 : ℝ) (r : ℕ) :=
  localCoeff * (K63_278:ℝ) * (d0+2)^10 + localCoeff * (d0+2)^2 * ((r:ℝ)+1)

theorem loss_nonneg {d0 : ℝ} (hd0 : 0 ≤ d0) (r : ℕ) : 0 ≤ loss d0 r := by
  have h := Lb272_nonneg K63_278
  unfold loss
  rw [localCoeff_eq]
  positivity

theorem loss_mono {d0 : ℝ} {r s : ℕ} (hrs : r ≤ s) : loss d0 r ≤ loss d0 s := by
  have h := Lb272_nonneg K63_278
  unfold loss
  rw [localCoeff_eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hrs 1)
    (by positivity)) _

theorem rank_pos {r : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)} {δ : ℝ}
    (hne : A.Nonempty) (hadj : AdjustedNice δ Ns A) : 1 ≤ r := by
  by_contra! h
  have he : r = 0 := by omega
  subst r
  obtain ⟨m,hn,_⟩ := hadj
  obtain ⟨x,hx⟩ := hne
  have hc : A.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => by
    funext i; exact Fin.elim0 i
  have h1 : (1:ℝ) ≤ (rPlus262 A (x+x) : ℝ) := by
    have hp : 1 ≤ rPlus262 A (x+x) :=
      Finset.card_pos.mpr ⟨(x,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hx⟩,rfl⟩⟩
    exact_mod_cast hp
  have hd := density261_le_one hn.2.2.1
  have hu := hn.2.2.2.2.2 x hx
  have ha : (A.card:ℝ) ≤ 1 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) A.card)]

theorem retained {n g p a z : ℝ} (hg : 0 < g) (hp : 0 < p) (ha : 0 ≤ a)
    (_hz : 0 ≤ z) (hs : g * z ≤ p)
    (hd : (1 + 1 / 4 / 8) * (a / g) ≤ n / p) : z * a ≤ n := by
  have hb : a / g ≤ n / p := by linarith [div_nonneg ha hg.le]
  calc z * a = (a / g) * (g * z) := by field_simp
       _ ≤ (a / g) * p := mul_le_mul_of_nonneg_left hs (div_nonneg ha hg.le)
       _ ≤ n := (le_div_iff₀ hp).mp hb

set_option maxHeartbeats 1400000 in
theorem nice_to_box {r R : ℕ} {N : Fin r → ℕ} {A : Finset (Fin r → ℤ)} {d0 : ℝ}
    (hrR : r ≤ R) (hmax : (R:ℝ) ≤ Rmax272 K63_278 (d0+2))
    (hd0 : 0 ≤ d0) (hdens : (2:ℝ)^(-(d0+1)) ≤ density261 A (box261 N))
    (hnice : AdjustedNice (delta269 R) N A) :
    ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
      T ⊆ box261 M ∧ (1+1/32) * density261 A (box261 N) ≤ density261 T (box261 M) ∧
      (s:ℝ) ≤ (r:ℝ) + (K63_278:ℝ)*(d0+2)^8 ∧
      (2:ℝ)^(-loss d0 r) * (A.card:ℝ) ≤ (T.card:ℝ) ∧
      midCount261 T ≤ midCount261 A := by
  classical
  have hpos := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hdens
  have hA : A.Nonempty := by
    by_contra h
    simp [density261,Finset.not_nonempty_iff_eq_empty.mp h] at hpos
  have hr := rank_pos hA hnice
  have hR : (1:ℝ) ≤ (R:ℝ) := by exact_mod_cast hr.trans hrR
  have hδ : 0 < delta269 R := by unfold delta269; positivity
  have hδle : delta269 R ≤ 1/2 := by
    unfold delta269
    rw [div_le_iff₀ (by linarith : (0:ℝ)<2 * (R:ℝ))]
    linarith
  have hcNice := hnice
  obtain ⟨_, hn, _⟩ := hcNice
  obtain ⟨hprime,hinjNs,_,_,_,h4⟩ := hn
  have hN : ∀ i, 0 < N i := fun i => (hprime i).1.pos
  have instN : ∀ i, NeZero (N i) := fun i => ⟨(hN i).ne'⟩
  obtain ⟨m,ρ,hm,hlarge,hB,hreg,hΓcard,hρ,hρ1,hfloor,
    v,M,δ',hp,hle,hmargin,hU,hinj,hinjMod,hvmid,hRmid,hcardIm,h3⟩ :=
    repair hδ hδle hnice
  have hbox : 0 < ((box261 N).card:ℝ) := by
    rw [card_box261]
    exact_mod_cast Finset.prod_pos (fun i _ => hN i)
  let d : ℕ := Nat.ceil (d0+1)
  have hμd : ((2:ℝ)^d)⁻¹ ≤ density261 A (box261 N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (neg_le_neg (Nat.le_ceil (d0+1)))).trans hdens
  have hchoice : (2 : ℝ) ^ (d + 1) ≤ (3 / 2) ^ (4*(d + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨k, hk, hkt, hnorm⟩ := prop89_of_hRepairAdjusted275 hA hbox
    hinj hvmid hRmid hcardIm cardK265 h4
    (show Even (4*(d+1)) from ⟨2*(d+1), by ring⟩) (by omega) hchoice h3 hμd hρ.le hB hreg
  have hd2 : (2:ℝ)^(-(d0+1)) ≤ ((A.image (modMap262 N)).card:ℝ) /
      (Fintype.card (∀ i, ZMod (N i)):ℝ) := by
    rw [hcardIm, cardK265]
    exact hdens
  obtain ⟨P, s, θ, hprog, hPsub, hrank, hPge, hdP⟩ :=
    density_increment hprime hinjNs (hA.image _) hk hkt hreg hfloor hρ1
      (by rw [hΓcard]; exact hr) hΓcard (by exact_mod_cast hrR : (r:ℝ) ≤ (R:ℝ))
      hmax rfl hlarge hm hB hd0 hd2 hnorm
  have hsafe := bohr_isSafe_of_doubledCube_eq264 hN hp hle hmargin hU hB
  have hfree : Freiman2HomG262 (A.filter (fun x => modMap262 N x ∈ P)) (modMap262 N) := by
    intro x hx y hy u hu w hw hsum
    have hs := hsafe θ
    rw [Finset.mem_filter] at hx hy hu hw
    exact hs x (Finset.mem_filter.mpr ⟨hx.1, hPsub hx.2⟩)
      y (Finset.mem_filter.mpr ⟨hy.1, hPsub hy.2⟩)
      u (Finset.mem_filter.mpr ⟨hu.1, hPsub hu.2⟩)
      w (Finset.mem_filter.mpr ⟨hw.1, hPsub hw.2⟩) hsum
  obtain ⟨M',T,hT,hde,hmids,hc⟩ := nextPack269_of_267 (Ns := N) (Ns' := N)
    (A := A) (A' := A) (φ810 := id) (A2 := A.image (modMap262 N)) (Finset.Subset.refl _)
    (by rw [Finset.image_id]) hprog (by rw [Finset.image_id]; exact hfree)
    (fun _ _ _ _ _ _ _ _ e => e) (by rw [Finset.image_id]; exact hinjMod)
  refine ⟨s,M',T,hT,?_,by rwa [hΓcard] at hrank,?_,by exact_mod_cast hmids⟩
  · rw [hcardIm, cardK265, show ((1:ℝ)+1/4/8) = 1+1/32 by norm_num] at hdP
    unfold density261
    rw [hde]
    exact hdP
  · rw [hc, ← hcardIm]
    have hg : (0:ℝ) < (Fintype.card (∀ i, ZMod (N i)):ℝ) := by positivity
    have hPpos := (mul_pos hg (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)).trans_le hPge
    exact retained hg hPpos (by positivity) (by positivity) hPge hdP

#print axioms nice_to_box

/-- A genuine increment or many progressions on the reduced large-coordinate
box. This is NOT the full iteration: one must select and pull back the
large coordinates and account for the at-most-one-large-coordinate case. -/
theorem reduced_step {r R : ℕ} {Ns : Fin r → ℕ} {A : Finset (Fin r → ℤ)}
    {d0 : ℝ} (hr : 2 ≤ r) (hrR : r ≤ R) (hA : A ⊆ box261 Ns)
    (hd0 : 0 ≤ d0) (hmax : (R:ℝ) ≤ Rmax272 K63_278 (d0+2))
    (hd : (2:ℝ)^(-d0) ≤ density261 A (box261 Ns))
    (hlarge : ∀ i, T271Strong273 R ≤ delta269 R * (Ns i:ℝ)) :
    (r:ℝ)^(-(Cp272_512 R r * (r:ℝ))) * density261 A (box261 Ns) * (A.card:ℝ)^2
      ≤ (midCount261 A:ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
      T ⊆ box261 M ∧ (1+1/1024) * density261 A (box261 Ns) ≤ density261 T (box261 M) ∧
      (s:ℝ) ≤ (r:ℝ) + (K63_278:ℝ)*(d0+2)^8 ∧
      (2:ℝ)^(-loss d0 r) * ((r:ℝ)^(-(Cs272_512 R r * (r:ℝ))) * (A.card:ℝ)) ≤
        (T.card:ℝ) ∧ midCount261 T ≤ midCount261 A := by
  classical
  rcases reduced_at_strong hr hrR hA hlarge with
      hmany | ⟨q, N, B, f, hb, hbox, hfree, hqr, hsize, hbr⟩
  · exact Or.inl hmany
  right
  have hcard : (B.image f).card = B.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => hfree.injOn261 x hx y hy hxy)
  have hcnt := (midCount_image_le261 hfree).trans (midCount261_mono hb)
  have hqr' : (q:ℝ) ≤ (r:ℝ) := by exact_mod_cast hqr
  have hμ : 0 ≤ density261 A (box261 Ns) := density261_nonneg _ _
  have hnn := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-loss d0 r)
  rcases hbr with ⟨hret,hnice⟩ | hinc
  · have hμ' : (2:ℝ)^(-(d0+1)) ≤ density261 (B.image f) (box261 N) := by
      have he : (2:ℝ)^(-(d0+1)) = (2:ℝ)^(-d0) / 2 := by
        rw [neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2),
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) 1, Real.rpow_one, div_eq_mul_inv]
      rw [he, density261, hcard]
      linarith
    obtain ⟨s,M,T,hT,hdT,hrT,hsT,hmT⟩ :=
      nice_to_box (hqr.trans hrR) hmax hd0 hμ' hnice
    refine ⟨s,M,T,hT,?_,by linarith,?_,hmT.trans hcnt⟩
    · rw [density261, hcard] at hdT
      linarith
    · rw [hcard] at hsT
      exact (mul_le_mul_of_nonneg_left hsize hnn).trans
        ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (neg_le_neg (loss_mono hqr))) (Nat.cast_nonneg _)).trans hsT)
  · refine ⟨q,N,B.image f,?_,?_,?_,?_,hcnt⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact hbox a ha
    · change _ ≤ ((B.image f).card:ℝ) / ((box261 N).card:ℝ)
      rw [hcard]
      linarith
    · exact hqr'.trans (le_add_of_nonneg_right (by positivity))
    · rw [hcard]
      have hone : (2:ℝ)^(-loss d0 r) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (loss_nonneg hd0 r))
      exact (mul_le_mul_of_nonneg_left hsize hnn).trans
        (mul_le_of_le_one_left (by positivity) hone)

#print axioms reduced_step


open Erdos787Analytic.Sub369Rank2Red

theorem B279_bound : B279 ≤ 2^29 := by
  have hL : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hT := T271Strong273_le273 2
  unfold X0S273 at hT
  norm_num at hT
  have hu : T271Strong273 2 ≤ 100000 := by linarith
  unfold B279
  apply Nat.ceil_le.mpr
  push_cast
  linarith

theorem split_bound : 4 * B279 * (B279+1) ≤ 2^62 := by
  have hb := B279_bound
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb)
    (Nat.add_le_add_right hb 1)) (by norm_num)

theorem diag_terminal {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)} (hsub : A ⊆ box261 Ns)
    (hsmall : Ns 0 < 4 * B279 * (B279+1)) :
    (2:ℝ)^(-(62:ℝ)) * density261 A (box261 Ns) * (A.card:ℝ)^2 ≤ (midCount261 A:ℝ) := by
  have hcard : A.card ≤ Ns 0 := by
    have h := Finset.card_le_card hsub
    rwa [Erdos787Analytic.Sub345Rank1Realize.card_box261_one274] at h
  have hc : (A.card:ℝ) ≤ (2:ℝ)^(62:ℕ) := by
    exact_mod_cast hcard.trans (hsmall.le.trans split_bound)
  have hh : density261 A (box261 Ns) * (A.card:ℝ) ≤ (2:ℝ)^(62:ℕ) :=
    (mul_le_of_le_one_left (by positivity) (density261_le_one hsub)).trans hc
  have hdiag : (A.card:ℝ) ≤ (midCount261 A:ℝ) :=
    Erdos787Analytic.Sub378Rank1Term.card_le_midCount282 A
  have he : (2:ℝ)^(-(62:ℝ)) * ((2:ℝ)^(62:ℕ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  have hpos := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-(62:ℝ))
  calc
    _ = ((2:ℝ)^(-(62:ℝ)) * (density261 A (box261 Ns) * A.card)) * A.card := by ring
    _ ≤ ((2:ℝ)^(-(62:ℝ)) * ((2:ℝ)^(62:ℕ))) * A.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hpos) (by positivity)
    _ ≤ _ := by rw [he, one_mul]; exact hdiag

/-- All rank-one sizes. This is a strict gain, not a StepProps275 successor.
    Charge the effective rank max(2,r) and at most 78 extra size bits. -/
theorem rank_one_step {Ns : Fin 1 → ℕ} {A : Finset (Fin 1 → ℤ)} {d0 : ℝ}
    (hsub : A ⊆ box261 Ns) (hd0 : 0 ≤ d0)
    (hdens : (2:ℝ)^(-d0) ≤ density261 A (box261 Ns)) :
    (2:ℝ)^(-(62:ℝ)) * density261 A (box261 Ns) * (A.card:ℝ)^2 ≤ (midCount261 A:ℝ)
    ∨ ∃ (s : ℕ) (M : Fin s → ℕ) (T : Finset (Fin s → ℤ)),
      T ⊆ box261 M ∧ (1+1/1024) * density261 A (box261 Ns) ≤ density261 T (box261 M) ∧
      (s:ℝ) ≤ 2 + (K63_278:ℝ)*(d0+2)^8 ∧
      (2:ℝ)^(-(loss d0 2 + 78)) * (A.card:ℝ) ≤ (T.card:ℝ) ∧
      midCount261 T ≤ midCount261 A := by
  by_cases hlarge : 4 * B279 * (B279+1) ≤ Ns 0
  swap
  · exact Or.inl (diag_terminal hsub (not_le.mp hlarge))
  classical
  have hBpos := B279_pos279
  have hlift := Erdos787Analytic.Sub368RankSplit.rank_one_split
    hBpos hlarge hsub
  unfold Erdos787Analytic.Sub368RankSplit.Lift at hlift
  obtain ⟨Ns', A', φ, hside, hA'sub, hφbox, hφfree, hcardIm, hcardle,
    hdenle, hmidle⟩ := hlift
  have hAimgSub : A'.image φ ⊆ box261 Ns' :=
    Finset.image_subset_iff.mpr hφbox
  have hscale : ∀ i, T271Strong273 2 ≤ delta269 2 * (Ns' i:ℝ) := by
    intro i
    have hi : (B279:ℝ) ≤ (Ns' i:ℝ) := by exact_mod_cast hside i
    rw [delta269_two279]
    linarith [B279_ge279]
  have hmax : ((2:ℕ):ℝ) ≤ Rmax272 K63_278 (d0+2) := by
    have hx : (2:ℝ) ≤ d0+2 := by linarith
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 9
    unfold Rmax272
    push_cast
    exact (show (2:ℝ) ≤ (d0+2)^9 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (Acoef272_ge_one K63_278))
  rcases reduced_step (by decide : 2 ≤ 2) (le_refl 2) hAimgSub hd0 hmax
    (hdens.trans hdenle) hscale with hm | ⟨s,M,T,hT,hinc,hRank,hsize,hcnt⟩
  · left
    rw [← many279_coeff_eq279]
    rw [Cp272_512_two_two279] at hm
    push_cast at hm
    rw [show (28 : ℝ) * 2 = 56 by norm_num, hcardIm] at hm
    have hμnn : (0 : ℝ) ≤ density261 A (box261 Ns) :=
      density261_nonneg _ _
    have hμ'nn : (0 : ℝ)
        ≤ density261 (A'.image φ) (box261 Ns') := density261_nonneg _ _
    have hcardSq : (A.card : ℝ) ^ 2 ≤ 16 * (A'.card : ℝ) ^ 2 := by
      have hleR : (A.card : ℝ) ≤ 4 * (A'.card : ℝ) := by
        exact_mod_cast hcardle
      calc (A.card : ℝ) ^ 2 ≤ (4 * (A'.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 2
        _ = 16 * (A'.card : ℝ) ^ 2 := by ring
    have hprodge : density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64
        ≤ density261 (A'.image φ) (box261 Ns') * (A'.card : ℝ) ^ 2 := by
      have h1 : density261 A (box261 Ns) * (A.card : ℝ) ^ 2
          ≤ density261 (A'.image φ) (box261 Ns')
            * (16 * (A'.card : ℝ) ^ 2) :=
        mul_le_mul hdenle hcardSq (by positivity) hμ'nn
      have hnn : (0 : ℝ) ≤ density261 (A'.image φ) (box261 Ns')
          * (A'.card : ℝ) ^ 2 :=
        mul_nonneg hμ'nn (sq_nonneg _)
      calc density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64
          ≤ (density261 (A'.image φ) (box261 Ns')
            * (16 * (A'.card : ℝ) ^ 2)) / 64 := by linarith [h1]
        _ = (density261 (A'.image φ) (box261 Ns')
            * (A'.card : ℝ) ^ 2) / 4 := by ring
        _ ≤ density261 (A'.image φ) (box261 Ns')
            * (A'.card : ℝ) ^ 2 := by linarith [hnn]
    have hfactor : (0 : ℝ) ≤ (2 : ℝ) ^ (-(56 : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    calc (1 / 64 : ℝ) * (2 : ℝ) ^ (-(56 : ℝ))
          * density261 A (box261 Ns) * (A.card : ℝ) ^ 2
        = (2 : ℝ) ^ (-(56 : ℝ))
            * (density261 A (box261 Ns) * (A.card : ℝ) ^ 2 / 64) := by ring
      _ ≤ (2 : ℝ) ^ (-(56 : ℝ))
            * (density261 (A'.image φ) (box261 Ns')
              * (A'.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprodge hfactor
      _ = (2 : ℝ) ^ (-(56 : ℝ))
            * density261 (A'.image φ) (box261 Ns')
            * (A'.card : ℝ) ^ 2 := by ring
      _ ≤ ((midCount261 (A'.image φ) : ℕ) : ℝ) := hm
      _ ≤ ((midCount261 A : ℕ) : ℝ) := by exact_mod_cast hmidle
  · right
    push_cast at hRank hsize
    refine ⟨s,M,T,hT, (mul_le_mul_of_nonneg_left hdenle (by norm_num)).trans hinc,
      hRank, ?_, hcnt.trans hmidle⟩
    have hleR : (A.card:ℝ) ≤ 4 * ((A'.image φ).card:ℝ) := by
      rw [hcardIm]; exact_mod_cast hcardle
    have hf : (2:ℝ)^(-(loss d0 2 + 78)) * 4 ≤
        (2:ℝ)^(-loss d0 2) * (2:ℝ)^(-(Cs272_512 2 2 * 2)) := by
      rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0:ℝ)<2),
          ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      rw [Cs272_512_two_two279]
      linarith [Erdos787Analytic.Sub347Red810.logb2_24_le5]
    refine le_trans (mul_le_mul_of_nonneg_left hleR (by positivity)) ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans (by rwa [mul_assoc])

#print axioms diag_terminal
#print axioms rank_one_step

end Erdos787Analytic.Sub406Step403
