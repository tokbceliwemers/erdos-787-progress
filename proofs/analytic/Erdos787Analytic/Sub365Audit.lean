import Erdos787Analytic.Sub361Capstone6
import Erdos787Analytic.Sub233Assembly

/- Independent audit of the precise fields in the Sub364 working tree.
   This is a refutation of an auxiliary formulation, not of the asymptotic bound. -/
open Erdos787Analytic
open Erdos787Analytic.Sub241KMFormal Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub276Km5 Erdos787Analytic.Sub288Km8
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub320M1a
open Erdos787Analytic.Sub321M45 Erdos787Analytic.Sub350DblEta
open Erdos787Analytic.Sub361Capstone6
namespace Erdos787Analytic.Sub365Audit

theorem not_KMInput233 (C : ℝ) : ¬ Sub233Assembly.KMInput233 C :=
  Sub302KmAssembly.not_kmInput230265 C

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem star_zero {A : Finset G} (ha : A.Nonempty) :
    starDens259 A 0 = (Fintype.card G : ℝ) / A.card := by
  classical
  have he : rMinus241 A 0 = A.card := by
    have hdiag : (A ×ˢ A).filter (fun p => p.1 - p.2 = 0) = A.image (fun x => (x,x)) := by
      ext ⟨x,y⟩
      simp only [Finset.mem_filter, Finset.mem_product, sub_eq_zero, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x,hx,rfl,rfl⟩
      · rintro ⟨a,ha,rfl,rfl⟩
        exact ⟨⟨ha,ha⟩,rfl⟩
    unfold rMinus241
    rw [hdiag]
    exact Finset.card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.fst h)
  rw [starDens_eq259 ha 0, he]
  have hne : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  field_simp

theorem singleton_shape {A : Finset G} (ha : A.Nonempty)
    (h : (17 : ℝ) * A.card < 16 * (Fintype.card G : ℝ)) :
    Stage2Shape269 A (1/4) {0} {0} := by
  classical
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ha
  have hstar : 1 + (1 / 4 : ℝ) / 4 < starDens259 A 0 := by
    rw [star_zero ha, lt_div_iff₀ ha']
    linarith
  have hz : subInd262 A ((1 / 4) / 4) 0 = 0 := ite_eq_right (not_le.mpr hstar)
  have hmul : ∀ x : G, convR260 (densR259 {0}) (densR259 {0}) x *
      subInd262 A (1 / 4 / 4) x = 0 := by
    intro x
    by_cases hx : x = 0
    · rw [hx,hz,mul_zero]
    · rw [convR_dens_eq263 (Finset.singleton_nonempty _)]
      simp [densR259, hx]
  refine ⟨0, 1, {0}, {0}, ⟨Finset.Subset.refl _, Finset.Subset.refl _,
    Finset.singleton_nonempty _, Finset.singleton_nonempty _, ?_, ?_, ?_⟩, le_rfl⟩
  · unfold innerExp259 expectReal259
    simp_rw [hmul]
    norm_num
  · norm_num
  · norm_num

theorem large_half (hG : 4 ≤ Fintype.card G) :
    ∃ A : Finset G, A.Nonempty ∧
      (2:ℝ) ^ (-(1:ℝ)) ≤ (A.card : ℝ) / (Fintype.card G : ℝ) ∧
      Stage2Shape269 A (1/4) {0} {0} := by
  classical
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset G)) (n := (Fintype.card G + 1) / 2)
    (by rw [Finset.card_univ]; omega)
  have ha : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨A, ha, ?_, singleton_shape ha ?_⟩
  · rw [le_div_iff₀ (show (0 : ℝ) < Fintype.card G by exact_mod_cast (by omega : 0 < Fintype.card G))]
    have h' : (Fintype.card G : ℝ) ≤ 2 * A.card := by
      exact_mod_cast (by omega : Fintype.card G ≤ 2 * A.card)
    norm_num
    linarith
  · exact_mod_cast (by omega : 17 * A.card < 16 * Fintype.card G)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem not_dblEta {K63 : ℕ} {C10 Cd2 Cr : ℝ} :
    ¬ DblEtaRepaired277 (K63 := K63) (C10 := C10) (Cd2 := Cd2) (Cr := Cr) := by
  classical
  intro h
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 2100 ≤ L := ⟨2100, le_rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((17 : ℝ) * (2 : ℝ) ^ L)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n+4)
  have hp4 : 4 ≤ p := by omega
  let Ns : Fin 1 → ℕ := fun _ => p
  have hpi : NeZero p := ⟨by omega⟩
  let V := Fin 1 → ZMod p
  have hcard : Fintype.card V = p := by
    unfold V
    rw [Fintype.card_pi]
    simp [ZMod.card]
  let Γ : Finset (AddChar V ℂ) := {0}
  obtain ⟨ρ, hρ, hρ1, hreg⟩ := exists_isRegularBohr_dilate (Γ := Γ)
    (ρ := 1) (by norm_num) (by norm_num)
  obtain ⟨A, ha, hden, hpair⟩ := large_half (G := V) (by rw [hcard]; exact hp4)
  have hg : Γ.card = 1 := Finset.card_singleton _
  obtain ⟨D,K,hD,_,_,_,_,hfit,_⟩ := h (r' := 1) (Ns' := Ns)
    (Γ := Γ) (ρ := ρ) (A2 := A) (d0 := 0)
    (fun _ => ⟨hprime, show p ≠ 2 by omega⟩)
    (fun _ _ _ => Subsingleton.elim _ _) hreg (by linarith) hρ1 hg.ge
    (by rw [hg]) ha (by rw [zero_add]; exact hden) (by norm_num) hpair
  have hDle : D ≤ 2100 := by
    by_contra! hgt
    have hg' : (2100 : ℝ) < (D : ℝ) := by exact_mod_cast hgt
    have hlt := pow_lt_pow_left₀ (show (2100:ℝ) < (D:ℝ) + 2 by linarith)
      (by norm_num) (by decide : (4:ℕ) ≠ 0)
    linarith
  have hneg := card_negSublevel_ge275 ha
  rw [hcard] at hneg
  have hp' : (17 : ℝ) * (2 : ℝ) ^ L < p :=
    lt_of_lt_of_le hn (by exact_mod_cast (by omega : n ≤ p))
  have hlarge : (2:ℝ)^D < ((negSublevel269 A (1 / 16)).card : ℝ) := by
    apply lt_of_le_of_lt (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (hDle.trans hL))
    refine lt_of_lt_of_le ?_ hneg
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 17), mul_comm]
    exact hp'
  rw [Finset.card_singleton, Nat.cast_one] at hfit
  exact (not_lt.mpr hfit) (one_div_lt_one_div_of_lt (by positivity) hlarge)

theorem no_KmInputs277 (K63 : ℕ) (Cprog Csize C10 Cd2 Cr Css : ℝ) :
    ¬ Nonempty (KmInputs277 K63 Cprog Csize C10 Cd2 Cr Css) :=
  fun ⟨h⟩ => not_dblEta h.hDblEta277

#print axioms Erdos787Analytic.Sub365Audit.not_KMInput233
#print axioms Erdos787Analytic.Sub365Audit.no_KmInputs277
end Erdos787Analytic.Sub365Audit
