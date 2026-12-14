import Erdos787Analytic.Sub439C2Audit
import Erdos787Analytic.Sub443Sampler
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub299Ss51
import Erdos787Analytic.Sub298CrootSisask
import Erdos787Analytic.Sub448Recentre

/-!
# Sub452: Sampler438 from Ss51Output264 — exact scope

Scratch only: `C:\Temp\opencode\sub452_sampler438.lean`.
Namespace `Erdos787Analytic.Sub452Sampler438`.

Findings encoded below:
* `Ss51Output264` (Sub298) gives invariance only for tuple shifts
  `∑ⱼ(bⱼ-aⱼ)`, `a,b` from its output set `S ⊆ bohrSet Γ₀ ρ`;
  no Bohr-set invariance in `Ss51Output264` itself
  (`ss51_rowAvg_tuple_inv452`).
* With `A:=W`, `M:={0}`, `L:=-T` (image neg), the triple
  convolution is a scalar multiple of `rowAvg438 W T`
  (`triple_eq452`), and `ss51_unconditional268` (Sub317) supplies
  the `Ss51Output264` instance at `eps452 = δs/(4|W|)`,
  `η = |M|/|L| = 1/|T|`, `p = 3log(2/η)` (`ss51_inst452`).
* Bohr-set invariance is the KM85 output
  (`exists_km85_of_ss51_output264`, Sub298), not Ss51 output.
  Averaging over that Bohr set gives the centred sampler
  `Sampler438c448` (`sampler438c_proof452`), at centre `x₀+t`.
* The verbatim `Sampler438` (centre `0`) is proved modulo the
  explicitly named `ZeroCentre452` maximality for that Bohr set
  (`sampler438_proof452`).  It is false in general without such a
  hypothesis (`not_sampler438_singleton452`), even though the
  Ss51 instance above exists; Ss51/KM85 give a centre `x₀+t`,
  never `0`.
* Rank: the Ss51/KM85 budget `rankBd452` is `ε⁻²`-shaped
  (`rankBd452_eq452`), not the `24000000·p·r²/ε` A.5 budget
  `rankBd442` of Sub443/Sub450.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub439C2Audit
open Erdos787Analytic.Sub443Sampler
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub299Ss51
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub292Km85Dyadic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub448Recentre

namespace Erdos787Analytic.Sub452Sampler438

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1600000

/-! ## §0. Verbatim audits -/

theorem sampler438_verbatim452 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs rankBd : ℝ) :
    Sampler438 Γj ρj W T X δs rankBd ↔
      ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
        Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
        bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
        ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
        (1 - δs) * rowAvg438 W T x₀ ≤ density438 W (bohrSet Γ' ρ') :=
  Iff.rfl

theorem ss51_verbatim452 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ} {A M L : Finset G}
    (k : ℕ) (ε Dexp : ℝ) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) k ε Dexp ↔
      ∃ T : Finset G, T ⊆ bohrSet Γ₀ ρ ∧ T.Nonempty ∧
        Real.exp (-Dexp) * ((bohrSet Γ₀ ρ).card : ℝ) ≤ (T.card : ℝ) ∧
        ∀ a b : Fin k → G, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) → ∀ x : G,
          ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)
                (x + ∑ j, (b j - a j)) -
              convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
            ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) :=
  Iff.rfl

/-! ## §1. Ss51 parameters at `A:=W, M:={0}, L:=-T` -/

noncomputable def eps452 (δs : ℝ) (W : Finset G) : ℝ :=
  δs / (4 * (W.card : ℝ))

noncomputable def eta452 (T : Finset G) : ℝ :=
  1 / (T.card : ℝ)

noncomputable def p452 (T : Finset G) : ℝ :=
  3 * Real.log (2 / eta452 T)

noncomputable def dexp452 (δs : ℝ) (W T : Finset G) (K : ℝ) (kk : ℕ) : ℝ :=
  C0268 * p452 T * (kk : ℝ) ^ 2 * Real.log (2 * K) / (eps452 δs W / 2) ^ 2 + 1

noncomputable def d263452 (δs : ℝ) (W T : Finset G) (K : ℝ) (kk : ℕ) : ℝ :=
  2 * dexp452 δs W T K kk + 4 * Real.log 2

noncomputable def rankBd452 (δs : ℝ) (W T : Finset G) (K : ℝ) (kk : ℕ) : ℝ :=
  4 * d263452 δs W T K kk

theorem card_image_neg452 (T : Finset G) :
    (T.image (fun y : G => -y)).card = T.card := by
  rw [Finset.card_image_of_injOn]
  intro a _ b _ h
  exact neg_inj.mp h

theorem eta452_eq_card452 (T : Finset G) :
    eta452 T = ((({0} : Finset G).card : ℝ) /
      ((T.image (fun y : G => -y)).card : ℝ)) := by
  unfold eta452
  rw [card_image_neg452, Finset.card_singleton]
  simp

theorem eps452_pos452 {δs : ℝ} {W : Finset G} (hδs : 0 < δs) (hW : W.Nonempty) :
    0 < eps452 δs W := by
  unfold eps452
  have hWc : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  positivity

theorem eps452_le_one452 {δs : ℝ} {W : Finset G} (hδs1 : δs ≤ 1) (hW : W.Nonempty) :
    eps452 δs W ≤ 1 := by
  have hWc : (1 : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hW
  unfold eps452
  rw [div_le_one (by positivity : (0 : ℝ) < 4 * (W.card : ℝ))]
  nlinarith [hδs1, hWc]

theorem eta452_pos452 {T : Finset G} (hT : T.Nonempty) : 0 < eta452 T := by
  unfold eta452
  have hTc : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  positivity

theorem eta452_le_one452 {T : Finset G} (hT : T.Nonempty) : eta452 T ≤ 1 := by
  have hTc : (1 : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  unfold eta452
  rw [div_le_one (by positivity : (0 : ℝ) < (T.card : ℝ))]
  exact hTc

theorem exists_kk452 {δs : ℝ} {W T : Finset G}
    (hδs : 0 < δs) (hW : W.Nonempty) (hT : T.Nonempty) :
    ∃ kk : ℕ, 2 * (1 / 2 : ℝ) ^ kk ≤ eps452 δs W * Real.sqrt (eta452 T) := by
  have hpos : (0 : ℝ) < eps452 δs W * Real.sqrt (eta452 T) :=
    mul_pos (eps452_pos452 hδs hW) (Real.sqrt_pos.mpr (eta452_pos452 hT))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (eps452 δs W * Real.sqrt (eta452 T)) / 2 by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨n, by linarith [hn]⟩

theorem rankBd452_eq452 {δs : ℝ} {W T : Finset G} {K : ℝ} {kk : ℕ}
    (hε : eps452 δs W ≠ 0) :
    rankBd452 δs W T K kk =
      32 * C0268 * p452 T * (kk : ℝ) ^ 2 * Real.log (2 * K) /
          (eps452 δs W) ^ 2 + (8 + 16 * Real.log 2) := by
  unfold rankBd452 d263452 dexp452
  field_simp [hε]
  ring

/-! ## §2. Convolution = rowAvg at `M={0}`, `L=-T` -/

theorem sum_ind_pair452 (W T : Finset G) (x : G) :
    (∑ y, indFun263 W y * indFun263 (T.image (fun y : G => -y)) (x - y)) =
      ((T.filter (fun t => x + t ∈ W)).card : ℂ) := by
  have hterm : ∀ y : G,
      indFun263 W y * indFun263 (T.image (fun y : G => -y)) (x - y) =
        (if (y ∈ W ∧ x - y ∈ T.image (fun y : G => -y)) then (1 : ℂ) else 0) := by
    intro y
    unfold indFun263
    by_cases hy : y ∈ W <;> by_cases hl : x - y ∈ T.image (fun y : G => -y) <;>
      simp [hy, hl]
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_boole]
  have hcard : (Finset.univ.filter
        (fun y => y ∈ W ∧ x - y ∈ T.image (fun y : G => -y))).card =
      (T.filter (fun t => x + t ∈ W)).card := by
    refine Finset.card_bij (fun y _ => y - x) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      obtain ⟨_, hyW, hxim⟩ := hy
      obtain ⟨t, htT, htx⟩ := Finset.mem_image.mp hxim
      have hteq : t = y - x := by
        have h := congrArg Neg.neg htx
        simpa using h
      refine ⟨?_, ?_⟩
      · rw [← hteq]; exact htT
      · have heq : x + (y - x) = y := by abel
        rw [heq]; exact hyW
    · intro a _ b _ hab
      have h := congrArg (· + x) hab
      simpa using h
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨htT, hxW⟩ := ht
      refine ⟨x + t, ?_, by abel⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hxW, ?_⟩
      have himage : x - (x + t) ∈ T.image (fun y : G => -y) := by
        refine Finset.mem_image.mpr ⟨t, htT, ?_⟩
        abel
      exact himage
  rw [hcard]

theorem pair_conv452 {W T : Finset G} (hT : T.Nonempty) (x : G) :
    convExp (indFun263 W) (indFun263 (T.image (fun y : G => -y))) x =
      ((Fintype.card G : ℂ)⁻¹ * (T.card : ℂ)) *
        ((rowAvg438 W T x : ℝ) : ℂ) := by
  have hTne : ((T.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have hrow : ((T.filter (fun t => x + t ∈ W)).card : ℝ) =
      (T.card : ℝ) * rowAvg438 W T x := by
    unfold rowAvg438
    rw [Finset.sum_boole, ← mul_assoc, mul_inv_cancel₀ hTne, one_mul]
  have hrowC : ((T.filter (fun t => x + t ∈ W)).card : ℂ) =
      (T.card : ℂ) * ((rowAvg438 W T x : ℝ) : ℂ) := by
    exact_mod_cast hrow
  unfold convExp
  rw [sum_ind_pair452, hrowC]
  ring

theorem inner_singleton452 (W : Finset G) (z : G) :
    convExp (indFun263 W) (indFun263 ({0} : Finset G)) z =
      (Fintype.card G : ℂ)⁻¹ * indFun263 W z := by
  have hsum : (∑ y, indFun263 W y * indFun263 ({0} : Finset G) (z - y)) =
      indFun263 W z * indFun263 ({0} : Finset G) (z - z) := by
    refine Finset.sum_eq_single z ?_ ?_
    · intro y _ hyz
      have hmem : (z - y) ∉ ({0} : Finset G) := by
        rw [Finset.mem_singleton]
        exact sub_ne_zero.mpr (Ne.symm hyz)
      simp [indFun263, hmem]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  unfold convExp
  rw [hsum]
  simp [indFun263]

theorem convExp_smul_left452 (c : ℂ) (f g : G → ℂ) (x : G) :
    convExp (fun y => c * f y) g x = c * convExp f g x := by
  have hsum : (∑ y, (c * f y) * g (x - y)) = c * ∑ y, f y * g (x - y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold convExp
  rw [hsum]
  ring

theorem triple_eq452 {W T : Finset G} (hT : T.Nonempty) (x : G) :
    convExp (convExp (indFun263 W) (indFun263 ({0} : Finset G)))
        (indFun263 (T.image (fun y : G => -y))) x =
      ((((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) : ℝ) : ℂ) *
        ((rowAvg438 W T x : ℝ) : ℂ) := by
  have hinner : convExp (indFun263 W) (indFun263 ({0} : Finset G)) =
      fun z => (Fintype.card G : ℂ)⁻¹ * indFun263 W z :=
    funext fun z => inner_singleton452 W z
  rw [hinner, convExp_smul_left452, pair_conv452 hT x]
  push_cast
  ring

theorem factor_mul_abs452 {W T : Finset G} (hT : T.Nonempty) {u v : G} {C : ℝ}
    (h : ‖convExp (convExp (indFun263 W) (indFun263 ({0} : Finset G)))
            (indFun263 (T.image (fun y : G => -y))) u -
          convExp (convExp (indFun263 W) (indFun263 ({0} : Finset G)))
            (indFun263 (T.image (fun y : G => -y))) v‖ ≤ C) :
    ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) *
        |rowAvg438 W T u - rowAvg438 W T v| ≤ C := by
  rw [triple_eq452 hT u, triple_eq452 hT v] at h
  have hdiff : ((((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) : ℝ) : ℂ) *
        ((rowAvg438 W T u : ℝ) : ℂ) -
      ((((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) : ℝ) : ℂ) *
        ((rowAvg438 W T v : ℝ) : ℂ) =
      ((((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) : ℝ) : ℂ) *
        (((rowAvg438 W T u - rowAvg438 W T v : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hdiff, norm_mul] at h
  have hnormf : ‖((((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
      (T.card : ℝ)) : ℝ) : ℂ)‖ =
      (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [hnormf, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem factor452_pos452 {T : Finset G} (hT : T.Nonempty) :
    (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ) := by
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hTc : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  exact mul_pos (mul_pos (inv_pos.mpr hG) (inv_pos.mpr hG)) hTc

/-! ## §3. What Ss51Output264 itself gives: tuple shifts only -/

theorem ss51_rowAvg_tuple_inv452 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T : Finset G} {kk : ℕ} {εss Dexp : ℝ} (hT : T.Nonempty)
    (hSS : Ss51Output264 (Γ₀ := Γj) (ρ := ρj) (A := W) (M := ({0} : Finset G))
      (L := T.image (fun y : G => -y)) kk εss Dexp) :
    ∃ S : Finset G, S ⊆ bohrSet Γj ρj ∧ S.Nonempty ∧
      Real.exp (-Dexp) * ((bohrSet Γj ρj).card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ a b : Fin kk → G, (∀ j, a j ∈ S) → (∀ j, b j ∈ S) → ∀ x : G,
        |rowAvg438 W T (x + ∑ j, (b j - a j)) - rowAvg438 W T x| ≤
          εss * (W.card : ℝ) / (T.card : ℝ) := by
  obtain ⟨S, hSsub, hSne, hdens, hinv⟩ := hSS
  refine ⟨S, hSsub, hSne, hdens, fun a b ha hb x => ?_⟩
  have hnorm := hinv a b ha hb x
  simp only [Finset.card_singleton, Nat.cast_one] at hnorm
  have hfac := factor_mul_abs452 hT hnorm
  have hG : ((Fintype.card G : ℝ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hTne : ((T.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have heq : εss * ((W.card : ℝ) / (Fintype.card G : ℝ) *
        (1 / (Fintype.card G : ℝ))) =
      ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) *
        (εss * (W.card : ℝ) / (T.card : ℝ)) := by
    field_simp [hG, hTne]
  rw [heq] at hfac
  exact le_of_mul_le_mul_left hfac (factor452_pos452 hT)

/-! ## §4. Averaging: rowAvg average = density-at-centre average -/

theorem dens127_eq_avg452 (W B : Finset G) (c : G) :
    dens127 W B c =
      (B.card : ℝ)⁻¹ * ∑ z ∈ B, (if c + z ∈ W then (1 : ℝ) else 0) := by
  have hcard : (B.filter (fun z => c + z ∈ W)).card =
      (W ∩ B.image (fun b : G => c + b)).card := by
    refine Finset.card_bij (fun z _ => c + z) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzB, hzW⟩ := hz
      exact Finset.mem_inter.mpr ⟨hzW, Finset.mem_image.mpr ⟨z, hzB, rfl⟩⟩
    · intro a _ b _ hab
      exact add_left_cancel hab
    · intro y hy
      obtain ⟨hyW, hyimg⟩ := Finset.mem_inter.mp hy
      obtain ⟨z, hzB, hzy⟩ := Finset.mem_image.mp hyimg
      have hzeq : z = y - c := by
        rw [← hzy]
        abel
      refine ⟨y - c, ?_, by abel⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [← hzeq]; exact hzB
      · have heq : c + (y - c) = y := by abel
        rw [heq]; exact hyW
  unfold dens127 d127
  rw [Finset.sum_boole, hcard]
  exact (div_eq_mul_inv _ _).trans (mul_comm _ _)

theorem avg_rowAvg_eq_avg_dens452 {W T B : Finset G} (x₀ : G) :
    avg438 B (fun z => rowAvg438 W T (x₀ + z)) =
      avg438 T (fun t => dens127 W B (x₀ + t)) := by
  unfold avg438 rowAvg438
  have hdens : ∀ t : G, dens127 W B (x₀ + t) =
      (B.card : ℝ)⁻¹ * ∑ z ∈ B,
        (if (x₀ + t) + z ∈ W then (1 : ℝ) else 0) :=
    fun t => dens127_eq_avg452 W B (x₀ + t)
  rw [Finset.sum_congr rfl (fun t _ => hdens t)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
  rw [show (x₀ + z) + t = (x₀ + t) + z by abel]
  ring

theorem exists_avg_ge452 {T : Finset G} (hT : T.Nonempty) (f : G → ℝ) :
    ∃ t ∈ T, avg438 T f ≤ f t := by
  by_contra hcon
  push_neg at hcon
  have hcardne : ((T.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hT).ne'
  have hlt := Finset.sum_lt_sum_of_nonempty hT hcon
  have heq : (T.card : ℝ) * avg438 T f = ∑ y ∈ T, f y := by
    unfold avg438
    rw [← mul_assoc, mul_inv_cancel₀ hcardne, one_mul]
  have hconst : (∑ _y ∈ T, avg438 T f) = (T.card : ℝ) * avg438 T f := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, heq] at hlt
  exact lt_irrefl _ hlt

theorem exists_centre452 {W T B : Finset G} (hT : T.Nonempty) (hB : B.Nonempty)
    {x₀ : G} {δs Err : ℝ}
    (hinv : ∀ z ∈ B, |rowAvg438 W T (x₀ + z) - rowAvg438 W T x₀| ≤ Err)
    (hErr : Err ≤ δs * rowAvg438 W T x₀) :
    ∃ t ∈ T, (1 - δs) * rowAvg438 W T x₀ ≤ dens127 W B (x₀ + t) := by
  have hBcardne : ((B.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hge_avg : rowAvg438 W T x₀ - Err ≤
      avg438 B (fun z => rowAvg438 W T (x₀ + z)) := by
    have hsum : (∑ z ∈ B, (rowAvg438 W T x₀ - Err)) ≤
        ∑ z ∈ B, rowAvg438 W T (x₀ + z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have h := (abs_le.mp (hinv z hz)).1
      linarith [h]
    have heq : rowAvg438 W T x₀ - Err =
        avg438 B (fun _ => rowAvg438 W T x₀ - Err) := by
      unfold avg438
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hBcardne, one_mul]
    rw [heq]
    unfold avg438
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [avg_rowAvg_eq_avg_dens452] at hge_avg
  obtain ⟨t, htT, htge⟩ := exists_avg_ge452 hT (fun t => dens127 W B (x₀ + t))
  refine ⟨t, htT, ?_⟩
  have heq : (1 - δs) * rowAvg438 W T x₀ =
      rowAvg438 W T x₀ - δs * rowAvg438 W T x₀ := by ring
  rw [heq]
  linarith [hge_avg, htge, hErr]

theorem inv_card_le_rowAvg452 {W T : Finset G} {x : G} (hT : T.Nonempty)
    (hpos : 0 < rowAvg438 W T x) :
    (T.card : ℝ)⁻¹ ≤ rowAvg438 W T x := by
  have hcardpos : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT
  have hsum_eq : (∑ t ∈ T, (if x + t ∈ W then (1 : ℝ) else 0)) =
      ((T.filter (fun t => x + t ∈ W)).card : ℝ) :=
    Finset.sum_boole _ _
  have hsumpos : 0 < ∑ t ∈ T, (if x + t ∈ W then (1 : ℝ) else 0) := by
    by_contra hc
    push_neg at hc
    have hr := hpos
    unfold rowAvg438 at hr
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hcardpos.le) hc
    linarith [hr, hnonpos]
  have hcard1 : (1 : ℝ) ≤ ((T.filter (fun t => x + t ∈ W)).card : ℝ) := by
    have hpos' : (0 : ℝ) < ((T.filter (fun t => x + t ∈ W)).card : ℝ) := by
      rw [← hsum_eq]; exact hsumpos
    have hn : 0 < (T.filter (fun t => x + t ∈ W)).card := by
      exact_mod_cast hpos'
    exact_mod_cast hn
  unfold rowAvg438
  rw [hsum_eq]
  calc (T.card : ℝ)⁻¹ = (T.card : ℝ)⁻¹ * 1 := by rw [mul_one]
    _ ≤ (T.card : ℝ)⁻¹ * ((T.filter (fun t => x + t ∈ W)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard1 (inv_nonneg.mpr hcardpos.le)

/-! ## §5. Ss51 instantiation from `ss51_unconditional268` -/

theorem ss51_inst452 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ} {W T : Finset G}
    {δs K : ℝ} {kk : ℕ}
    (hρj : 0 < ρj) (hδs : 0 < δs) (hδs1 : δs ≤ 1)
    (hW : W.Nonempty) (hT : T.Nonempty) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ)) :
    Ss51Output264 (Γ₀ := Γj) (ρ := ρj) (A := W) (M := ({0} : Finset G))
      (L := T.image (fun y : G => -y)) kk (eps452 δs W) (dexp452 δs W T K kk) := by
  have hε : 0 < eps452 δs W := eps452_pos452 hδs hW
  have hε1 : eps452 δs W ≤ 1 := eps452_le_one452 hδs1 hW
  have hM : ({0} : Finset G).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hL : (T.image (fun y : G => -y)).Nonempty := hT.image _
  have hηle : (({0} : Finset G).card : ℝ) ≤
      ((T.image (fun y : G => -y)).card : ℝ) := by
    rw [card_image_neg452, Finset.card_singleton]
    simp only [Nat.cast_one]
    exact_mod_cast Finset.card_pos.mpr hT
  exact ss51_unconditional268 (Γ₀ := Γj) (ρ := ρj) (A := W)
    (M := ({0} : Finset G)) (L := T.image (fun y : G => -y))
    (ε := eps452 δs W) (K := K) (η := eta452 T) (p := p452 T) (kk := kk)
    hρj.le hε hε1 hM hL (eta452_eq_card452 T) rfl hηle hK1 hdbl

/-! ## §6. KM85 Bohr invariance in rowAvg form -/

def BohrInv452 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ) (W T : Finset G)
    (δs rankBd : ℝ) : Prop :=
  ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
    Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
    bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
    ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
    ∀ t ∈ bohrSet Γ' ρ', ∀ x : G,
      |rowAvg438 W T (x + t) - rowAvg438 W T x| ≤ δs / (T.card : ℝ)

theorem km85_bohrInv452 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T : Finset G} {δs K : ℝ} {kk : ℕ}
    (hρj0 : 0 < ρj) (hρj2 : ρj ≤ 2) (hreg : IsRegularBohr Γj ρj)
    (hdpos : 0 < (Γj.card : ℝ))
    (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hW : W.Nonempty) (hT : T.Nonempty)
    (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ))
    (hkk : 2 * (1 / 2 : ℝ) ^ kk ≤ eps452 δs W * Real.sqrt (eta452 T)) :
    BohrInv452 Γj ρj W T δs (rankBd452 δs W T K kk) := by
  have hSS : Ss51Output264 (Γ₀ := Γj) (ρ := ρj) (A := W) (M := ({0} : Finset G))
      (L := T.image (fun y : G => -y)) kk (eps452 δs W) (dexp452 δs W T K kk) :=
    ss51_inst452 hρj0 hδs hδs1 hW hT hK1 hdbl
  have hM : ({0} : Finset G).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hL : (T.image (fun y : G => -y)).Nonempty := hT.image _
  have hε : 0 < eps452 δs W := eps452_pos452 hδs hW
  have hε1 : eps452 δs W ≤ 1 := eps452_le_one452 hδs1 hW
  have hsqrt1 : Real.sqrt (eta452 T) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (eta452_le_one452 hT)
    simpa using h
  have hν1 : eps452 δs W * Real.sqrt (eta452 T) ≤ 1 := by
    have h := mul_le_mul hε1 hsqrt1 (Real.sqrt_nonneg _) (by norm_num)
    simpa using h
  obtain ⟨Δ, ρ', S, Xs, z, _hSsub, _hXeq, _hzS, hρpos, hρle, hreg', hrank,
    _hfloor, _hsize, _hspec, hinvarB, _hsmooth, _hlog⟩ :=
    exists_km85_of_ss51_output264 (Γ₀ := Γj) (ρ := ρj) (A := W)
      (M := ({0} : Finset G)) (L := T.image (fun y : G => -y))
      (ε := eps452 δs W) (ν := eps452 δs W * Real.sqrt (eta452 T))
      (η := eta452 T) (D263 := d263452 δs W T K kk) (Dexp := dexp452 δs W T K kk)
      (k := kk) hρj0 hρj2 hreg hdpos hM hL hε.le
      (mul_pos hε (Real.sqrt_pos.mpr (eta452_pos452 hT))) hν1
      (eta452_eq_card452 T) (le_refl _) hkk hSS (by unfold d263452; exact le_rfl)
  refine ⟨Γj ∪ Δ, ρ', Finset.subset_union_left, hρpos, hρle, hreg',
    bohrSet_subset438 Finset.subset_union_left hρle, ?_, ?_⟩
  · unfold rankBd452
    exact hrank
  · intro t ht x
    have hnorm := hinvarB t ht x
    simp only [Finset.card_singleton, Nat.cast_one] at hnorm
    have hfac := factor_mul_abs452 hT hnorm
    have hG : ((Fintype.card G : ℝ)) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hTne : ((T.card : ℝ)) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hT).ne'
    have hWne : ((W.card : ℝ)) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hW).ne'
    have heq : 4 * eps452 δs W * (((W.card : ℝ) / (Fintype.card G : ℝ)) *
          (1 / (Fintype.card G : ℝ))) =
        ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * (T.card : ℝ)) *
          (δs / (T.card : ℝ)) := by
      unfold eps452
      field_simp [hG, hTne, hWne]
    rw [heq] at hfac
    exact le_of_mul_le_mul_left hfac (factor452_pos452 hT)

/-! ## §7. Centred sampler (proved) and verbatim Sampler438 (modulo ZeroCentre) -/

def ZeroCentre452 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ) (W T X : Finset G)
    (δs rankBd : ℝ) : Prop :=
  ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
    Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
    bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
    ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
    (∀ t ∈ bohrSet Γ' ρ', ∀ x : G,
      |rowAvg438 W T (x + t) - rowAvg438 W T x| ≤ δs / (T.card : ℝ)) ∧
    ∀ x₀ ∈ X, ∀ t ∈ T,
      dens127 W (bohrSet Γ' ρ') (x₀ + t) ≤ density438 W (bohrSet Γ' ρ')

theorem sampler438c_proof452 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs K : ℝ} {kk : ℕ}
    (hρj0 : 0 < ρj) (hρj2 : ρj ≤ 2) (hreg : IsRegularBohr Γj ρj)
    (hdpos : 0 < (Γj.card : ℝ))
    (hδs : 0 < δs) (hδs1 : δs ≤ 1) (hW : W.Nonempty) (hT : T.Nonempty)
    (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 W (bohrSet Γj ρj)).card : ℝ) ≤ K * (W.card : ℝ))
    (hkk : 2 * (1 / 2 : ℝ) ^ kk ≤ eps452 δs W * Real.sqrt (eta452 T)) :
    Sampler438c448 Γj ρj W T X δs (rankBd452 δs W T K kk) := by
  obtain ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg', hBsub, hrank, hinv⟩ :=
    km85_bohrInv452 hρj0 hρj2 hreg hdpos hδs hδs1 hW hT hK1 hdbl hkk
  intro x₀ hx₀
  have hBne : (bohrSet Γ' ρ').Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  by_cases hrow0 : rowAvg438 W T x₀ = 0
  · refine ⟨Γ', ρ', 0, hΓsub, hρpos, hρle, hreg', hBsub, hrank, ?_⟩
    rw [hrow0, mul_zero]
    exact dens127_nonneg W _ 0
  · have hrowpos : 0 < rowAvg438 W T x₀ :=
      lt_of_le_of_ne (rowAvg438_nonneg W T x₀) (Ne.symm hrow0)
    have hErr : δs / (T.card : ℝ) ≤ δs * rowAvg438 W T x₀ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_card_le_rowAvg452 hT hrowpos) hδs.le
    obtain ⟨t, htT, hge⟩ := exists_centre452 hT hBne
      (fun z hz => hinv z hz x₀) hErr
    exact ⟨Γ', ρ', x₀ + t, hΓsub, hρpos, hρle, hreg', hBsub, hrank, hge⟩

theorem sampler438_proof452 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {δs rankBd : ℝ} (hT : T.Nonempty)
    (hzero : ZeroCentre452 Γj ρj W T X δs rankBd) :
    Sampler438 Γj ρj W T X δs rankBd := by
  obtain ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg', hBsub, hrank, hinv, hmax⟩ := hzero
  intro x₀ hx₀
  have hBne : (bohrSet Γ' ρ').Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  refine ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg', hBsub, hrank, ?_⟩
  by_cases hrow0 : rowAvg438 W T x₀ = 0
  · rw [hrow0, mul_zero]
    unfold density438
    positivity
  · have hδs : (0 : ℝ) ≤ δs := by
      -- Err = δs/|T| ≥ 0 is forced by hinv at any `z ∈ B'`, `x = x₀`
      -- (take `z = 0`); the multiplicative bound argued below only
      -- needs `δs ≥ 0` together with `Err ≤ δs * row`.
      have h0 := hinv 0 (zero_mem_bohrSet hρpos.le) x₀
      have hnn : (0 : ℝ) ≤ δs / (T.card : ℝ) :=
        le_trans (abs_nonneg _) h0
      have hTc : (0 : ℝ) < (T.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hT
      have hδeq : δs = (δs / (T.card : ℝ)) * (T.card : ℝ) :=
        (div_mul_cancel₀ δs hTc.ne').symm
      rw [hδeq]
      exact mul_nonneg hnn hTc.le
    have hrowpos : 0 < rowAvg438 W T x₀ :=
      lt_of_le_of_ne (rowAvg438_nonneg W T x₀) (Ne.symm hrow0)
    have hErr : δs / (T.card : ℝ) ≤ δs * rowAvg438 W T x₀ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_card_le_rowAvg452 hT hrowpos) hδs
    obtain ⟨t, htT, hge⟩ := exists_centre452 hT hBne
      (fun z hz => hinv z hz x₀) hErr
    exact le_trans hge (hmax x₀ hx₀ t htT)

/-! ## §8. Obstruction: verbatim Sampler438 is false in general -/

theorem not_sampler438_singleton452 {Γj : Finset (AddChar G ℂ)} {ρj δs rankBd : ℝ}
    (hδ : δs < 1 / 2) {a : G} (ha : a ≠ 0) :
    ¬ Sampler438 Γj ρj {a} {0} {a} δs rankBd := by
  intro h
  obtain ⟨Γ', ρ', _hΓsub, hρpos, _hρle, _hreg, _hBsub, _hrank, hineq⟩ :=
    h a (Finset.mem_singleton_self a)
  have hrow : rowAvg438 ({a} : Finset G) ({0} : Finset G) a = 1 := by
    simp [rowAvg438]
  have hdensle : density438 ({a} : Finset G) (bohrSet Γ' ρ') ≤ 1 / 2 := by
    by_cases haB : a ∈ bohrSet Γ' ρ'
    · have h0mem : (0 : G) ∈ bohrSet Γ' ρ' := zero_mem_bohrSet hρpos.le
      have hnum : ((({a} : Finset G) ∩ bohrSet Γ' ρ').card : ℝ) ≤ 1 := by
        have hnat : (({a} : Finset G) ∩ bohrSet Γ' ρ').card ≤ 1 := by
          have hsub : (({a} : Finset G) ∩ bohrSet Γ' ρ') ⊆ ({a} : Finset G) :=
            Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          simpa using hle
        exact_mod_cast hnat
      have hden : (2 : ℝ) ≤ ((bohrSet Γ' ρ').card : ℝ) := by
        have hsub : ({0, a} : Finset G) ⊆ bohrSet Γ' ρ' :=
          Finset.insert_subset h0mem (Finset.singleton_subset_iff.mpr haB)
        have hcard2 : ({0, a} : Finset G).card = 2 := Finset.card_pair (Ne.symm ha)
        have hle := Finset.card_le_card hsub
        rw [hcard2] at hle
        exact_mod_cast hle
      unfold density438
      rw [div_le_iff₀ (by linarith [hden] : (0 : ℝ) < ((bohrSet Γ' ρ').card : ℝ))]
      linarith [hnum, hden]
    · have hempty : ({a} : Finset G) ∩ bohrSet Γ' ρ' = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hyB⟩
        exact haB hyB
      unfold density438
      rw [hempty]
      simp
  rw [hrow] at hineq
  simp only [mul_one] at hineq
  linarith [hineq, hdensle, hδ]

theorem not_sampler438_singleton_setup452 {δs rankBd : ℝ} (hδ : δs < 1 / 2)
    {a : G} (ha : a ≠ 0) :
    ¬ Sampler438 (∅ : Finset (AddChar G ℂ)) 1 {a} {0} {a} δs rankBd :=
  not_sampler438_singleton452 hδ ha

#print axioms ss51_inst452
#print axioms ss51_rowAvg_tuple_inv452
#print axioms km85_bohrInv452
#print axioms sampler438c_proof452
#print axioms sampler438_proof452
#print axioms not_sampler438_singleton452

end Erdos787Analytic.Sub452Sampler438
