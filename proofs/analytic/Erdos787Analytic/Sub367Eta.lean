import Erdos787Analytic.Sub350DblEta
import Erdos787Analytic.Sub301Ex73
import Erdos787Analytic.Sub307Prop810

/- Even after scope repair, global eta-fit forces a rank bound on actual
   adjusted cubes. The upper ratio |Y| ≤ |G|/17 and the lower ratio
   2^{-D} ≤ |Y| / |-F| are distinct issues. -/
open Erdos787Analytic
open Erdos787Analytic.Sub291Km89Stage Erdos787Analytic.Sub301Ex73
open Erdos787Analytic.Sub320M1a Erdos787Analytic.Sub350DblEta
namespace Erdos787Analytic.Sub367Eta

variable {r : ℕ} {N : Fin r → ℕ} [∀ i, NeZero (N i)] {m : Fin r → ℕ}
  {A Y : Finset (∀ i, ZMod (N i))} {δ : ℝ}

theorem volume {b : ℕ}
    (hsides : ∀ i, (2:ℕ)^b * (2 * m i + 1) ≤ N i)
    (hY : Y ⊆ doubledCube263 N m) :
    (2:ℕ)^(b*r) * Y.card ≤ Fintype.card (∀ i, ZMod (N i)) := by
  classical
  have hc : Y.card ≤ (cubeBox263 m).card :=
    (Finset.card_le_card hY).trans (by unfold doubledCube263; exact Finset.card_image_le)
  rw [Sub307Prop810.card_cubeBox810] at hc
  have hp := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
    (f := fun i => (2:ℕ)^b * (2*m i+1)) (g := fun i => N i) (fun i _ => hsides i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul] at hp
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  exact (Nat.mul_le_mul_left _ hc).trans hp

omit [∀ i, NeZero (N i)] in
theorem coarse_sides (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (hn : ∀ i, 3 ≤ N i)
    (hm : ∀ i, m i ≤ shrunkM265 δ N i) :
    ∀ i, (2:ℕ)^1 * (2*m i+1) ≤ N i := by
  intro i
  have hh : (m i : ℝ) ≤ δ*(N i : ℝ)/12 :=
    le_trans (by exact_mod_cast hm i : (m i : ℝ) ≤ (shrunkM265 δ N i : ℝ))
      (Nat.floor_le (by positivity))
  have h3 : (3:ℝ) ≤ (N i : ℝ) := by exact_mod_cast hn i
  have e : (2:ℝ)^1 * (2*(m i : ℝ)+1) ≤ (N i:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (N i))]
  exact_mod_cast e

omit [∀ i, NeZero (N i)] in
theorem scaled_sides (hδ : 0 ≤ δ) (hd : δ ≤ 1/1024)
    (hn : ∀ i, 3 ≤ δ*(N i:ℝ)) (hm : ∀ i, m i ≤ shrunkM265 δ N i) :
    ∀ i, (2:ℕ)^11 * (2*m i+1) ≤ N i := by
  intro i
  have hh : (m i : ℝ) ≤ δ*(N i : ℝ)/12 :=
    le_trans (by exact_mod_cast hm i : (m i : ℝ) ≤ (shrunkM265 δ N i : ℝ))
      (Nat.floor_le (by positivity))
  have e : (2:ℝ)^11 * (2*(m i : ℝ)+1) ≤ (N i:ℝ) := by
    linarith [hn i,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (N i))]
  exact_mod_cast e

theorem eta_upper_of_scaled (hr : 1 ≤ r)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/1024)
    (hn : ∀ i, 3 ≤ δ*(N i:ℝ)) (hm : ∀ i, m i ≤ shrunkM265 δ N i)
    (hY : Y ⊆ doubledCube263 N m) :
    (Y.card : ℝ) ≤ (Fintype.card (∀ i, ZMod (N i)) : ℝ) / 17 := by
  have hvol := volume (scaled_sides hδ hd hn hm) hY
  have h17 : 17 ≤ (2:ℕ)^(11*r) :=
    (by decide : 17 ≤ (2:ℕ)^5).trans (pow_le_pow_right₀ (by decide) (by omega))
  have h : 17 * Y.card ≤ Fintype.card (∀ i, ZMod (N i)) :=
    (Nat.mul_le_mul_right _ h17).trans hvol
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast h

theorem eta_fit_rank_cap {b D : ℕ} (ha : A.Nonempty)
    (hsides : ∀ i, (2:ℕ)^b * (2*m i+1) ≤ N i)
    (hY : Y ⊆ doubledCube263 N m)
    (hfit : (1:ℝ)/2^D ≤ (Y.card:ℝ)/((negSublevel269 A (1/16)).card : ℝ)) :
    b*r ≤ D+4 := by
  have hvol : (2:ℝ)^(b*r) * Y.card ≤ (Fintype.card (∀ i, ZMod (N i)) : ℝ) :=
    by exact_mod_cast volume hsides hY
  have hneg := card_negSublevel_ge275 ha
  have hpos : (0:ℝ) < (Fintype.card (∀ i, ZMod (N i)) : ℝ) := by positivity
  have hfpos : (0:ℝ) < ((negSublevel269 A (1/16)).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hneg
  rw [div_le_div_iff₀ (by positivity) hfpos, one_mul] at hfit
  by_contra! hc
  have hp : (2:ℝ)^(D+5) ≤ (2:ℝ)^(b*r) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at hp
  have hh := (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) Y.card)).trans hvol
  linarith

#print axioms Erdos787Analytic.Sub367Eta.coarse_sides
#print axioms Erdos787Analytic.Sub367Eta.scaled_sides
#print axioms Erdos787Analytic.Sub367Eta.eta_upper_of_scaled
#print axioms Erdos787Analytic.Sub367Eta.eta_fit_rank_cap
end Erdos787Analytic.Sub367Eta
