import Erdos787Analytic.Sub427Drop425
import Erdos787Analytic.Sub237HFNum
import Erdos787Analytic.Sub419CoreS

/- Spectral detour obstruction. This verifies the moment-test implication,
   not the construction of the CRT example; see the companion note. -/
open Erdos787Analytic Erdos787Analytic.Sub426Window425 Erdos787Analytic.Sub427Drop425
open Erdos787Analytic.Sub31ZModConfig Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub57FinalAssembly Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub217TailGain Erdos787Analytic.Sub218SignedMain
open Erdos787Analytic.Sub263SignedMain Erdos787Analytic.Sub419CoreS
open Classical

namespace Erdos787Analytic.Sub429Obstruction425
noncomputable section
set_option maxRecDepth 8192
variable {N k : ℕ} [NeZero N] {S : Finset (ZMod N)}
variable {F R V : ℝ}

theorem coefficients : 32 * (17 * Real.exp (-17)) * Real.exp 6 < 1 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h11 : (544:ℝ) < Real.exp 11 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 11
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  rw [show (32:ℝ) * (17 * Real.exp (-17)) * Real.exp 6 =
    544 * (Real.exp (-17) * Real.exp 6) by ring, ← Real.exp_add,
    show (-(17:ℝ))+6 = -11 by norm_num, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr h11

theorem scalar {n t a m g w : ℝ} (hn : 0 < n) (ht : 0 < t)
    (ha : 0 < a) (hm : t*n ≤ m) (hg : 0 < g)
    (hcs : m^2 ≤ g * (V * n * (2*t)^2))
    (hR : 0 ≤ R) (hV : 32*R*V < 1)
    (hw : w ≤ R*a*m) : w < 1/8 * a * t * g := by
  have hm' : 0 < m := (mul_pos ht hn).trans_le hm
  have hlin : m ≤ 4 * V * t * g := by
    apply le_of_mul_le_mul_left _ (mul_pos ht hn)
    calc
      _ ≤ m^2 := by rw [sq]; gcongr
      _ ≤ _ := hcs
      _ = _ := by ring
  calc w ≤ R*a*m := hw
       _ ≤ R*a*(4*V*t*g) := mul_le_mul_of_nonneg_left hlin (by positivity)
       _ = (32*R*V) * (1/8*a*t*g) := by ring
       _ < _ := mul_lt_of_lt_one_left (by positivity) hV

def MomentTest (S : Finset (ZMod N)) (R V : ℝ) : Prop :=
  0 ≤ R ∧ 32*R*V < 1 ∧
  wedge S 1 ≤ V * (S.card:ℝ) * (2*tau1Canon S)^2 ∧
  ∀ y ∈ goodTuples (midpointGoodPred S) 1,
    p S y ≤ R * ((S.card:ℝ)/(N:ℝ)) * e S y ^ 2

theorem weak_fails (ho : Odd N) (hs : 0 < S.card) (hF : 0 < F)
    (h : MomentTest S R V) :
    (∑ y ∈ goodPrefixes S (tau44 (tau1Canon S) F) 1, p S y / e S y) <
    (1/8) * ((S.card:ℝ)/(N:ℝ)) * tau44 (tau1Canon S) F 1 *
      ((goodPrefixes S (tau44 (tau1Canon S) F) 1).card:ℝ) := by
  obtain ⟨hR,hV,h2,hp⟩ := h
  let G := goodPrefixes S (tau44 (tau1Canon S) F) 1
  have hn : (0:ℝ) < S.card := by exact_mod_cast hs
  have hnp : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht := tau1Canon_pos hs
  have hm : tau1Canon S * (S.card:ℝ) ≤ ∑ y ∈ G, e S y := by
    have hh := sum_good1_E_ge237 (K := F) ho hs
    rw [pair_eq_midRep237 ho] at hh
    rw [tau1Canon,div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_cancel_right₀ _ hn.ne']
    exact hh
  have hg : (0:ℝ) < G.card := by
    by_contra! hle
    have hzero : G.card = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg G.card))
    rw [Finset.card_eq_zero.mp hzero,Finset.sum_empty] at hm
    exact (not_le.mpr (mul_pos ht hn)) hm
  rw [tau44_one]
  refine scalar hn ht (div_pos hn hnp) hm hg ?_ hR hV ?_
  · have hh := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) (fun y => e S y)
    simp only [one_mul, one_pow, Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (goodPrefixes_subset_goodTuples S _ 1)
        (fun y _ _ => sq_nonneg (e S y))).trans h2) hg.le)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have he : 0 < e S y :=
      (tau44_pos (r:=1) ht hF).trans_le (tau44_le_card_extSet38_of_mem_goodPrefixes le_rfl hy)
    rw [div_le_iff₀ he, mul_assoc _ (e S y), ← sq]
    exact hp y (goodPrefixes_subset_goodTuples S _ 1 hy)

theorem tail_incompatible (ho : Odd N) (hs : 0 < S.card) (hF : 0 < F)
    (h : MomentTest S R V) (hk : 1 < k) {D : Finset (AddChar (ZMod N) ℂ)}
    (ht : TailGain217 (kf := k) S (tau1Canon S) F D) :
    ¬ PartLower257 (kf := k) S (tau1Canon S) F D ∧
    ¬ TripleTau218 S (tau1Canon S) F D ∧
    ¬ SignedMainInput257 (kf := k) S (tau1Canon S) F D := by
  have hf := weak_fails ho hs hF h
  have he := cores419_split_pair ho S (tau1Canon S) F 1 D
  have hh := outside419_re_ge_of_tailGain ho ht (by decide : 1 ≤ 1) hk
  unfold p e at hf
  rw [he] at hf
  have hpart : ¬ PartLower257 (kf := k) S (tau1Canon S) F D := by
    intro hp
    linarith only [hf,hh,hp 1 le_rfl hk]
  refine ⟨hpart,?_,fun hIn => hpart (partLower257_of_signedMainInput257 (tau1Canon_pos hs) hF hIn)⟩
  intro htr
  have ht3 := (tripleTau218_iff_part218 ho S (tau1Canon S) F D).mp htr 1 le_rfl
  have hnn := tau44_nonneg (r:=1) (tau1Canon_pos hs).le hF
  have hpos : 0 ≤ ((S.card:ℝ)/(N:ℝ)) * tau44 (tau1Canon S) F 1 *
      ((goodPrefixes S (tau44 (tau1Canon S) F) 1).card:ℝ) := by positivity
  linarith only [ht3, hpos, hh, hf]

#print axioms coefficients
#print axioms weak_fails
#print axioms tail_incompatible
end
end Erdos787Analytic.Sub429Obstruction425
