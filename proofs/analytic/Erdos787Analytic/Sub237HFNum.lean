import Erdos787Analytic.Sub235CliqueKM
import Erdos787Analytic.Sub231WeakFibre
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub214OffDiag
import Erdos787Analytic.Sub215FourierPair

/-!
# Sub237: discharge Scale236 (levels r>=2), hybrid level-1, HF235 const-tuple bounds

Scratch only: C:\\Temp\\opencode\\sub237_hfnum.lean. No edits to proofs/, verify_all.py, README.
No lake build, no sorry/native_decide. Verify: lake env lean C:\\Temp\\opencode\\sub237_hfnum.lean
from C:\\Users\\skaya\\Desktop\\temp\\proofs\\analytic.
Base copied verbatim from sub236_hfnum.lean (Sub236 olean missing; flagged): swap identity,
Phi bound, HFpp/HFprime reductions, Scale236 def + HNum235_of_scale236 implication,
avgPairWeak236_produced assembly (namespace renamed Sub237HFNum, lemma names keep 236 suffixes).

## Verdict
- Task 2 (r=1): HNum235(1) is FALSE at produced scale (subgroup ratio 2exp(-C*l^12),
  l=log(2/alpha)->infty; interval exp(-C(B+log8)^12); exact small analogues in
  sub237_numeric.py: C=1 KM RHS underflows to 0, loss=1 already fails random60 0.248).
  Level-1 AvgPairWeak is proved instead by the hybrid bound (diagonal pair>=|E| and
  per-fibre KM pair(E)>=|E|^2 L(tau1), max of the two): suffices L(tau1)>=2/K, i.e.
  budget C*(B+C*B^12+2)^12 <= 363kf (exists_kf0_scale237, tendsto (logx)^144/x).
- Task 1 (r>=2): Scale236 discharged from the explicit big-pair lower bound hBig237
  (Sigma_{|Tfin|>=t0}|Tfin|^2 >= |S|^4 L^4 exp(-2C*Lam1^12)/8, t0=|S|L/2) + budgets
  (exists_kf0_scale237) + crude bounds (tau1<=|S|/2, #good<=|S|^r Sub214,
  Sigma|Tfin|^r<=|S|^{r+2}); log|S| cancels (Sub227 log_card not needed).
  hBig237 (Q1^2/#P route) is the remaining analytic input, verified in scaled models.
- Task 3: HF235 holds all numerics (Sub236: interval/subgroup equality/two-interval/random);
  HF'/HF'' strengthenings false random (Sub236). New: const-tuple lower bounds
  F_r(U)>=sum_{t in U}|E_t| and Sigma_{GT_r}|E|pair(E)>=sum_t|E_t|pair(E_t), giving
  Sigma_pairs F_r(Tfin) >= sum_t|E_t|pair(E_t); HF235 proof still needs doubling.
KMInput230 remains hypothesis (Sub229 scope) where used.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub235CliqueKM
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub237HFNum

set_option maxRecDepth 8192

/-! ## §1. Pair-energy form and the F-mass swap identity -/

/-- `a + b ∈ twoS38 S ↔ ∃ z ∈ S, a + b = z + z` (definitional). -/
theorem mem_twoS_iff236 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a b : ZMod N) :
    a + b ∈ Sub38ExtensionEnergy.twoS38 S ↔ ∃ z ∈ S, a + b = z + z := by
  unfold Sub38ExtensionEnergy.twoS38
  constructor
  · intro h
    obtain ⟨z, hz, hzz⟩ := Finset.mem_image.mp h
    exact ⟨z, hz, hzz.symm⟩
  · rintro ⟨z, hz, hzz⟩
    exact Finset.mem_image.mpr ⟨z, hz, hzz.symm⟩

/-- `pairEnergy38` as a `twoS38`-filter card (real cast). -/
theorem pairEnergy38_eq_card236 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (y : Fin r → ZMod N) :
    ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
      = ((((Sub38ExtensionEnergy.extSet38 S r y)
          ×ˢ (Sub38ExtensionEnergy.extSet38 S r y)).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
  have hfilter : (((Sub38ExtensionEnergy.extSet38 S r y)
        ×ˢ (Sub38ExtensionEnergy.extSet38 S r y)).filter
        (fun p => ∃ z ∈ S, p.1 + p.2 = z + z))
      = (((Sub38ExtensionEnergy.extSet38 S r y)
          ×ˢ (Sub38ExtensionEnergy.extSet38 S r y)).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)) :=
    Finset.filter_congr (fun p _ => (mem_twoS_iff236 S p.1 p.2).symm)
  unfold Sub38ExtensionEnergy.pairEnergy38
  rw [hfilter]

/-- **Swap identity**: `Σ_{(a,b):a+b∈2S} F_r(Tfin_{a,b})
= Σ_{y∈GT_r} |E_y|·pair(E_y)`. -/
theorem sum_Fmass_pairs_eq236 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2))
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  have hF : ∀ U : Finset (ZMod N),
      Erdos787Analytic.Sub231WeakFibre.Fmass231 S r U
        = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            if (∀ j, y j ∈ U)
            then ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) else 0 := by
    intro U
    unfold Erdos787Analytic.Sub231WeakFibre.Fmass231
    rw [Finset.sum_filter]
  have hinner : ∀ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          if (∀ j, y j ∈ Tfin225 S p.1 p.2)
          then ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) else 0)
        = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
    intro y hyGT
    have hyS : ∀ j, y j ∈ S :=
      (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hyGT).1
    have hset : ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
          (fun p => ∀ j, y j ∈ Tfin225 S p.1 p.2)
        = ((Sub38ExtensionEnergy.extSet38 S r y)
            ×ˢ (Sub38ExtensionEnergy.extSet38 S r y)).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S) := by
      ext p
      obtain ⟨a, b⟩ := p
      simp only [Finset.mem_filter, Finset.mem_product]
      have hmem : ∀ x : ZMod N, x ∈ Tfin225 S a b
          ↔ x ∈ S ∧ a + x ∈ Sub38ExtensionEnergy.twoS38 S
            ∧ b + x ∈ Sub38ExtensionEnergy.twoS38 S :=
        fun x => mem_Tfin225 S a b x
      have haE : a ∈ Sub38ExtensionEnergy.extSet38 S r y
          ↔ a ∈ S ∧ ∀ j, y j + a ∈ Sub38ExtensionEnergy.twoS38 S :=
        Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS
      have hbE : b ∈ Sub38ExtensionEnergy.extSet38 S r y
          ↔ b ∈ S ∧ ∀ j, y j + b ∈ Sub38ExtensionEnergy.twoS38 S :=
        Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS
      constructor
      · rintro ⟨⟨⟨haS, hbS⟩, hab⟩, hyT⟩
        refine ⟨⟨?_, ?_⟩, hab⟩
        · rw [haE]
          exact ⟨haS, fun j => by rw [add_comm]; exact (hmem (y j)).mp (hyT j) |>.2.1⟩
        · rw [hbE]
          exact ⟨hbS, fun j => by rw [add_comm]; exact (hmem (y j)).mp (hyT j) |>.2.2⟩
      · rintro ⟨⟨haE', hbE'⟩, hab⟩
        rw [haE] at haE'
        rw [hbE] at hbE'
        refine ⟨⟨⟨haE'.1, hbE'.1⟩, hab⟩, ?_⟩
        intro j
        rw [hmem]
        exact ⟨hyS j, by rw [add_comm]; exact haE'.2 j,
          by rw [add_comm]; exact hbE'.2 j⟩
    calc (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            if (∀ j, y j ∈ Tfin225 S p.1 p.2)
            then ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) else 0)
        = ∑ _p ∈ ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ∀ j, y j ∈ Tfin225 S p.1 p.2),
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
          (Finset.sum_filter _ _).symm
      _ = ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
          rw [hset, Finset.sum_const, nsmul_eq_mul, ← pairEnergy38_eq_card236 S r y,
            mul_comm]
  calc (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2))
      = ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            if (∀ j, y j ∈ Tfin225 S p.1 p.2)
            then ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) else 0 :=
        Finset.sum_congr rfl (fun p _ => hF _)
    _ = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            if (∀ j, y j ∈ Tfin225 S p.1 p.2)
            then ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
        Finset.sum_congr rfl hinner

/-! ## §2. The Φ bound, HF′/HF″ reductions, and HF at r=1 -/

/-- `Σ_{b∈E_a}|E_a ∩ E_b| = pair(E_a)` (double count). -/
theorem sum_inter_Efib_eq_pair236 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (a : ZMod N) :
    (∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
        ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)))
      = ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => a) : ℕ) : ℝ) := by
  classical
  have hcard1 : ∀ b : ZMod N,
      ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
        ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
        = ∑ x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
            if x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) then (1 : ℝ) else 0 := by
    intro b
    have hfilter : (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).filter
          (fun x => x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
        = (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) := by
      ext x
      simp [Finset.mem_filter, Finset.mem_inter]
    calc ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
        = ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).filter
            (fun x => x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
            if x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) then (1 : ℝ) else 0 := by
          rw [Finset.card_filter]
          push_cast
          rfl
  calc (∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
          ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)))
      = ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
          ∑ x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
            if x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun b _ => hcard1 b)
    _ = ∑ x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
          ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
            if x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b) then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
          ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
            if b + x ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxS : x ∈ S := Sub38ExtensionEnergy.extSet38_subset S 1 _ hx
        apply Finset.sum_congr rfl
        intro b _
        have hiff : (x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b))
            ↔ b + x ∈ Sub38ExtensionEnergy.twoS38 S := by
          rw [mem_Efib223]
          exact ⟨fun h => h.2, fun h => ⟨hxS, h⟩⟩
        by_cases hb : b + x ∈ Sub38ExtensionEnergy.twoS38 S
        · rw [if_pos (hiff.mpr hb), if_pos hb]
        · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
    _ = ∑ x ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
          ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a),
            if x + b ∈ Sub38ExtensionEnergy.twoS38 S then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro b _
        rw [add_comm b x]
    _ = ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => a) : ℕ) : ℝ) := by
        rw [pairEnergy38_eq_card236, Finset.card_filter, Finset.sum_product]
        push_cast
        rfl

/-- **Φ bound**: `Σ_{pairs}|Tfin|^{2r} ≤ Σ_{z∈S}|E_z|^{2r−1}·pair(E_z)`
(`r≥1`; the `|∩|≤|E_a|` double-count, twice). -/
theorem sum_Tfin_pow_le236 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r))
      ≤ ∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 1)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ) := by
  classical
  have hTsub : ∀ a b : ZMod N, Tfin225 S a b
      ⊆ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) := by
    intro a b
    unfold Tfin225
    exact Finset.inter_subset_left
  have hstep1 : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r))
      ≤ ∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ)
          * ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
              ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1)) := by
    have hterm : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r)
          ≤ (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r - 1)
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ) := by
      intro p _
      have hle : (((Tfin225 S p.1 p.2).card : ℝ))
          ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hTsub p.1 p.2)
      calc (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r)
          = (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r - 1)
            * (((Tfin225 S p.1 p.2).card : ℝ)) := by
            nth_rewrite 1 [show 2 * r = (2 * r - 1) + 1 by omega]
            rw [pow_succ]
        _ ≤ (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r - 1)
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    have hsumle := Finset.sum_le_sum hterm
    have heq : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r - 1)
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => p.1)).card : ℝ))
        = ∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ)
          * ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
              ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
                ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1)) := by
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter, ← Efib223_eq_filter S a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      unfold Tfin225
      ring
    exact le_trans hsumle (le_of_eq heq)
  have hstep2 : ∀ z ∈ S,
      (∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
          ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1)))
        ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ) := by
    intro z _
    have hterm : ∀ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
        ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1))
          ≤ ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2) := by
      intro b _
      have hle : ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
          ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have heqpow : ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1))
          = ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
            * ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 2)) := by
        rw [show 2 * r - 1 = (2 * r - 2) + 1 by omega, pow_succ']
      rw [heqpow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) (Nat.cast_nonneg _)
    calc (∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
            ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1)))
        ≤ ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
            ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2) :=
          Finset.sum_le_sum hterm
      _ = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2)
            * ∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
                ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
                  ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2)
            * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ) := by
            rw [sum_inter_Efib_eq_pair236]
  refine le_trans hstep1 ?_
  apply Finset.sum_le_sum
  intro z hz
  have h : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ)
        * (∑ b ∈ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z),
            ((((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z))
              ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => b)).card : ℝ) ^ (2 * r - 1)))
      ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ)
        * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (hstep2 z hz) (Nat.cast_nonneg _)
  have heq : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ)
        * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 2)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ))
      = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 1)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ) := by
    rw [show 2 * r - 1 = (2 * r - 2) + 1 by omega, pow_succ]
    ring
  rwa [heq] at h

/-- `midRep(U) ≤ |U|²` (odd `N`). -/
theorem midRep_le_sq236 {N : ℕ} [NeZero N] (hNodd : Odd N) (U : Finset (ZMod N)) :
    Sub44Propagation.midRepSum44 U ≤ (U.card : ℝ) ^ 2 := by
  have hle := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := U) hNodd 0
    (0 : Fin 0 → ZMod N)
  rw [Sub38ExtensionEnergy.extSet38_zero] at hle
  refine le_trans hle ?_
  have hcard : ((Sub38ExtensionEnergy.pairEnergy38 U 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
      ≤ ((U.card * U.card : ℕ) : ℝ) := by
    unfold Sub38ExtensionEnergy.pairEnergy38
    rw [Sub38ExtensionEnergy.extSet38_zero, ← Finset.card_product]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  push_cast at hcard
  have heq : (U.card : ℝ) * (U.card : ℝ) = (U.card : ℝ) ^ 2 := by ring
  linarith [hcard, heq]

/-- **Level bound `HF' ⇒ HF`** (odd `N`): if
`Σ_{pairs}|Tfin|^{2r} ≤ |S|^{r−1}·Σ_{pairs}F_r(Tfin)` then the
`HF235` level inequality holds (`midRep(Tfin) ≤ |Tfin|²`). -/
theorem HF235_level_of_HFprime236 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ)
    (hHF' : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ)) ^ (2 * r))
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2)) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) := by
  refine le_trans ?_ hHF'
  apply Finset.sum_le_sum
  intro p _
  have h1 : Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r
      ≤ (((Tfin225 S p.1 p.2).card : ℝ) ^ 2) ^ r :=
    pow_le_pow_left₀ (midRepSum44_nonneg235 _) (midRep_le_sq236 hNodd _) r
  rwa [← pow_mul] at h1

/-- **`HF''236`**: `Σ_z|E_z|^{2r−1}pair(E_z) ≤
|S|^{r−1}·Σ_{y∈GT_r}|E_y|pair(E_y)`. False for random sets at
`r≥2` (numerics, header); equality at `r=1`. -/
def HFpp236 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 1)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ))
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)

/-- **`HF'' ⇒ HF'`** (Φ bound + swap identity), hence `⇒ HF235`
at each level (odd `N`). -/
theorem HF235_level_of_HFpp236 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r)
    (hHFpp : (∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 1)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ))
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) := by
  apply HF235_level_of_HFprime236 hNodd S r
  rw [sum_Fmass_pairs_eq236 S r]
  refine le_trans (sum_Tfin_pow_le236 S r hr) ?_
  calc (∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * r - 1)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ))
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := hHFpp

/-- **`HF''` at `r=1` is equality** (`GT₁` = const tuples). -/
theorem HFpp236_one236 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    (∑ z ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => z)).card : ℝ) ^ (2 * 1 - 1)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => z) : ℕ) : ℝ))
      ≤ (S.card : ℝ) ^ (1 - 1)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1,
            ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ) := by
  classical
  have hGT1 : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1,
        ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ))
      = ∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
    rw [goodTuples_one_eq_image235 S, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  rw [hGT1]
  simp only [show (1 : ℕ) - 1 = 0 from rfl, pow_zero, one_mul,
    show 2 * 1 - 1 = 1 from rfl, pow_one]
  exact le_refl _

/-- **`HF235` at `r=1`** (odd `N`), via `HF'`+Φ (independent
confirmation of Sub235 `Fmass_one_ge235`). -/
theorem HF235_one236 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ 1)
      ≤ (S.card : ℝ) ^ (1 - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S 1 (Tfin225 S p.1 p.2) :=
  HF235_level_of_HFpp236 hNodd S 1 (le_refl 1) (HFpp236_one236 S)

/-! ## §3. `Scale236 ⇒ HNum235` (levels `r≥2` at produced scale) -/

/-- **Dyadic scale hypothesis (`Scale236`)**: at each level
`2≤r<kf` a main-pair family `P'` with `|Tfin|≥t0` and
`log(2N/|Tfin|)≤Λ` on `P'`, and the numeric domination of the
`HNum235` LHS by `exp(−rCΛ¹²)·t0^{2r−2}·Σ_{P'}|Tfin|²`.
Verified in interval/subgroup/random scaled models with
`C·B¹² ≤ ε·kf` (header); isolating it here. -/
def Scale236 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K C : ℝ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → r < kf →
    ∃ (P' : Finset (ZMod N × ZMod N)) (t0 Λ : ℝ),
      P' ⊆ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)
      ∧ 0 < t0
      ∧ (∀ p ∈ P', t0 ≤ (((Tfin225 S p.1 p.2).card : ℝ)))
      ∧ (∀ p ∈ P', Real.log (2 * (N : ℝ)
          / (((Tfin225 S p.1 p.2).card : ℝ))) ≤ Λ)
      ∧ (S.card : ℝ) ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ K r
              * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                * (S.card : ℝ) ^ 2)
        ≤ Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
          * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)

/-- **`Scale236 ⇒ HNum235` level inequality** (`0≤C`, `r≥1`;
no KM used — the KM loss is already `HNum235`'s RHS). -/
theorem HNum235_level_of_scale236 {C : ℝ} (hCnn : 0 ≤ C)
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (r : ℕ) (hr : 1 ≤ r)
    (hScale : ∃ (P' : Finset (ZMod N × ZMod N)) (t0 Λ : ℝ),
      P' ⊆ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)
      ∧ 0 < t0
      ∧ (∀ p ∈ P', t0 ≤ (((Tfin225 S p.1 p.2).card : ℝ)))
      ∧ (∀ p ∈ P', Real.log (2 * (N : ℝ)
          / (((Tfin225 S p.1 p.2).card : ℝ))) ≤ Λ)
      ∧ (S.card : ℝ) ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ K r
              * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                * (S.card : ℝ) ^ 2)
        ≤ Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
          * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)) :
    Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1) := by
  classical
  obtain ⟨P', t0, Λ, hP'sub, ht0, hT0, hΛ, hNumScale⟩ := hScale
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hper : ∀ p ∈ P',
      Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
          * (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2
        ≤ (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r := by
    intro p hp
    set T := Tfin225 S p.1 p.2 with hTdef
    have hTposR : (0 : ℝ) < (T.card : ℝ) :=
      lt_of_lt_of_le ht0 (hT0 p hp)
    have hTleN : (T.card : ℝ) ≤ (N : ℝ) := by
      have h := Finset.card_le_univ T
      rw [ZMod.card N] at h
      exact_mod_cast h
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / (T.card : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hTposR]
      linarith [hTleN, hNposR]
    have hpowle : (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12 ≤ Λ ^ 12 :=
      pow_le_pow_left₀ hlognn (hΛ p hp) 12
    have hexp : Real.exp (-((r : ℝ) * (C * Λ ^ 12)))
        ≤ Real.exp (-((r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) := by
      apply Real.exp_le_exp.mpr
      have h1 : (0 : ℝ) ≤ (r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12) := by
        positivity
      have h2 : (r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)
          ≤ (r : ℝ) * (C * Λ ^ 12) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [h1, h2]
    have hTpow : t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2
        ≤ (T.card : ℝ) ^ (2 * r) := by
      have h1 : (T.card : ℝ) ^ (2 * r)
          = (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ (2 * r - 2) := by
        nth_rewrite 1 [show 2 * r = 2 + (2 * r - 2) by omega]
        rw [pow_add]
      have h2 : t0 ^ (2 * r - 2) ≤ (T.card : ℝ) ^ (2 * r - 2) :=
        pow_le_pow_left₀ ht0.le (hT0 p hp) _
      rw [h1]
      calc t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2
          = (T.card : ℝ) ^ 2 * t0 ^ (2 * r - 2) := by ring
        _ ≤ (T.card : ℝ) ^ 2 * (T.card : ℝ) ^ (2 * r - 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have heq : ((((T.card : ℝ)) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) ^ r)
        = (T.card : ℝ) ^ (2 * r)
          * Real.exp (-((r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      have harg : ((r : ℝ) * (-(C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)))
          = -((r : ℝ) * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12)) := by ring
      rw [harg]
    rw [heq]
    calc Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2
        = (t0 ^ (2 * r - 2) * (T.card : ℝ) ^ 2)
          * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) := by ring
      _ ≤ (T.card : ℝ) ^ (2 * r) * Real.exp (-((r : ℝ) * (C * Λ ^ 12))) :=
          mul_le_mul_of_nonneg_right hTpow (Real.exp_pos _).le
      _ ≤ (T.card : ℝ) ^ (2 * r)
          * Real.exp (-((r : ℝ)
              * (C * (Real.log (2 * (N : ℝ) / (T.card : ℝ))) ^ 12))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsumP' : (∑ p ∈ P', Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
        * (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
      ≤ ∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r :=
    Finset.sum_le_sum hper
  have hfactor : (∑ p ∈ P', Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
        * (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2)
      = Real.exp (-((r : ℝ) * (C * Λ ^ 12))) * t0 ^ (2 * r - 2)
        * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
  have hsubset : (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hP'sub
      (fun p _ _ => pow_nonneg
        (mul_nonneg (sq_nonneg (((Tfin225 S p.1 p.2).card : ℝ))) (Real.exp_pos _).le) r)
  rw [le_div_iff₀ (pow_pos hsposR _)]
  linarith [hNumScale, hsumP', hfactor, hsubset]

/-- **`HNum235` at levels `2≤r<kf` from `Scale236`** (produced
`S`, `τ₁`, `K` form; `0≤C`). -/
theorem HNum235_of_scale236 {C : ℝ} (hCnn : 0 ≤ C)
    {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hScale : Scale236 (kf := kf) S τ₁ K C) :
    ∀ r : ℕ, 2 ≤ r → r < kf →
      Sub44Propagation.tau44 τ₁ K r
            * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
          + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
              * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
              * (S.card : ℝ) ^ 2
        ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
              * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                  / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
          / (S.card : ℝ) ^ (r - 1) := by
  intro r hr2 hrkf
  exact HNum235_level_of_scale236 hCnn hSpos r (by omega) (hScale r hr2 hrkf)

/-- **Produced assembly**: `KMInput230 C` + `HF235` + `Scale236`
(levels `r≥2`) + Sub235's level-1 numeric hypothesis ⇒
`AvgPairWeak231` at produced tuples, levels `1≤r<kf`. -/
theorem avgPairWeak236_produced {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hF : HF235 (kf := kf) (X''.image f))
    (hScale : Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C)
    (hNum1 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) 1
          * (∑ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
              ((((Tfin225 (X''.image f) p.1 p.2).card : ℝ)) ^ 1))
        + 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) (1 + 1)
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
            * ((X''.image f).card : ℝ) ^ 2
      ≤ (∑ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
          (((Tfin225 (X''.image f) p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 (X''.image f) p.1 p.2).card : ℝ)))) ^ 12))) ^ 1)
        / ((X''.image f).card : ℝ) ^ (1 - 1)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hdens := Erdos787Analytic.Sub215FourierPair.density_of_produced215 hprod
  have hkpos : 0 < kf := hprod.1.1
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  intro r hr1 hrkf
  by_cases hr1eq : r = 1
  · subst hr1eq
    exact avgPairWeak_level1_of_num235 hKM hNodd hSpos hKpos hNum1
  · have hr2 : 2 ≤ r := by omega
    exact avgPairWeak_level_of_HF_HNum235 hKM hSpos hτpos hKpos r hr1
      (hF r hr1 hrkf)
      (HNum235_of_scale236 hCnn hSpos hScale r hr2 hrkf)

/-! ## §A. Eventual budgets via `(log x)^144 / x → 0` -/

/-- Log budget `B = 1000·log kf + 3000` (Sub230 `log_two_mul_div_le230`). -/
noncomputable def B237 (kf : ℕ) : ℝ := 1000 * Real.log (kf : ℝ) + 3000

theorem B237_nonneg237 {kf : ℕ} (hkf : 1 ≤ kf) : 0 ≤ B237 kf := by
  have h1 : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hlog : (0 : ℝ) ≤ Real.log (kf : ℝ) := Real.log_nonneg h1
  unfold B237
  linarith [hlog]

/-- **Eventual budgets**: for every `C > 0` there is `kf0` such that
for all `kf ≥ kf0`: `C·(B + C·B¹² + 2)¹² ≤ kf` and `C·B¹² ≤ kf`
(`B = B237 kf`). Proof: `(log x)¹⁴⁴/x → 0`
(`Real.tendsto_pow_log_div_mul_add_atTop` at `144`), Sub230
`exists_kf0_km230` pattern with `B + C·B¹² + 2 ≤ (C+2)(2000·log x)¹²`
for `log x ≥ 3`. -/
theorem exists_kf0_scale237 {C : ℝ} (hC : 0 < C) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ)
      ∧ C * (B237 kf) ^ 12 ≤ (kf : ℝ) := by
  classical
  set K0 : ℝ := C * (C + 2) ^ 12 * (2000 : ℝ) ^ 144 with hK0def
  have hK0pos : 0 < K0 := by
    rw [hK0def]
    exact mul_pos (mul_pos hC (pow_pos (by linarith) _)) (pow_pos (by norm_num) _)
  set ε : ℝ := 1 / K0 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; exact one_div_pos.mpr hK0pos
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 144 one_ne_zero
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ 144 / x < ε ∧ 3 ≤ Real.log x ∧ (1 : ℝ) ≤ x := by
    have hratio : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 144 / x < ε := by
      have h := hlim.eventually (Iio_mem_nhds hεpos)
      refine h.mono (fun x hx => ?_)
      simpa using hx
    have hlog3 : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually_ge_atTop 3
    have hx1 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x :=
      Filter.eventually_ge_atTop 1
    filter_upwards [hratio, hlog3, hx1] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨kf0, hkf0ge⟩ := exists_nat_ge X0
  refine ⟨kf0, fun kf hkfge => ?_⟩
  have hkfgeR : X0 ≤ (kf : ℝ) := by
    calc X0 ≤ (kf0 : ℝ) := hkf0ge
      _ ≤ (kf : ℝ) := by exact_mod_cast hkfge
  obtain ⟨hratio, hlog3, hkf1R⟩ := hX0 (kf : ℝ) hkfgeR
  have hkposR : (0 : ℝ) < (kf : ℝ) := by linarith [hkf1R]
  have hkf1 : 1 ≤ kf := by exact_mod_cast hkf1R
  have hLnn : (0 : ℝ) ≤ Real.log (kf : ℝ) := by linarith [hlog3]
  have hBnn : 0 ≤ B237 kf := B237_nonneg237 hkf1
  have hBle : B237 kf ≤ 2000 * Real.log (kf : ℝ) := by
    unfold B237
    linarith [hlog3]
  set Λ₁ : ℝ := B237 kf + C * (B237 kf) ^ 12 + 2 with hΛdef
  have hΛnn : 0 ≤ Λ₁ := by
    rw [hΛdef]
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hC.le (pow_nonneg hBnn 12)
    linarith [hBnn, hnn]
  have h2000ge1 : (1 : ℝ) ≤ 2000 * Real.log (kf : ℝ) := by linarith [hlog3]
  have hbase12 : (2000 : ℝ) * Real.log (kf : ℝ) ≤ (2000 * Real.log (kf : ℝ)) ^ 12 := by
    calc (2000 : ℝ) * Real.log (kf : ℝ) = (2000 * Real.log (kf : ℝ)) ^ 1 := by rw [pow_one]
      _ ≤ (2000 * Real.log (kf : ℝ)) ^ 12 :=
          pow_le_pow_right₀ h2000ge1 (by norm_num)
  have h2le12 : (2 : ℝ) ≤ (2000 * Real.log (kf : ℝ)) ^ 12 :=
    le_trans (by linarith [hlog3]) hbase12
  have hCB : C * (B237 kf) ^ 12 ≤ C * (2000 * Real.log (kf : ℝ)) ^ 12 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBle 12) hC.le
  have hΛle : Λ₁ ≤ (C + 2) * (2000 * Real.log (kf : ℝ)) ^ 12 := by
    rw [hΛdef]
    have hterm1 : B237 kf ≤ (2000 * Real.log (kf : ℝ)) ^ 12 :=
      le_trans hBle hbase12
    linarith [hterm1, hCB, h2le12]
  have hΛpow : Λ₁ ^ 12 ≤ (C + 2) ^ 12 * (2000 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 144 := by
    calc Λ₁ ^ 12 ≤ ((C + 2) * (2000 * Real.log (kf : ℝ)) ^ 12) ^ 12 :=
          pow_le_pow_left₀ hΛnn hΛle 12
      _ = (C + 2) ^ 12 * (2000 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 144 := by ring
  have hLlt : (Real.log (kf : ℝ)) ^ 144 < ε * (kf : ℝ) :=
    (div_lt_iff₀ hkposR).mp hratio
  have hmain : C * Λ₁ ^ 12 < (kf : ℝ) := by
    calc C * Λ₁ ^ 12 ≤ K0 * (Real.log (kf : ℝ)) ^ 144 := by
          rw [hK0def]
          calc C * Λ₁ ^ 12
              ≤ C * ((C + 2) ^ 12 * (2000 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 144) :=
                mul_le_mul_of_nonneg_left hΛpow hC.le
            _ = (C * (C + 2) ^ 12 * (2000 : ℝ) ^ 144) * (Real.log (kf : ℝ)) ^ 144 := by ring
      _ < K0 * (ε * (kf : ℝ)) := mul_lt_mul_of_pos_left hLlt hK0pos
      _ = (kf : ℝ) := by
          rw [hεdef]
          have hK0ne : K0 ≠ 0 := hK0pos.ne'
          field_simp
  have hBΛ : B237 kf ≤ Λ₁ := by
    rw [hΛdef]
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hC.le (pow_nonneg hBnn 12)
    linarith [hnn]
  refine ⟨hmain.le, ?_⟩
  calc C * (B237 kf) ^ 12 ≤ C * Λ₁ ^ 12 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBΛ 12) hC.le
    _ ≤ (kf : ℝ) := hmain.le

/-! ## §B. Level 1: hybrid diagonal/KM bound -/

/-- `pair(S,0) = midRep(S)` (odd `N`), real cast form. -/
theorem pair_eq_midRep237 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
      = Sub44Propagation.midRepSum44 S :=
  (Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hNodd
    (y := (0 : Fin 0 → ZMod N))).symm

/-- `good_1` as const-tuple image of the level-1 filter. -/
theorem good1_eq_image237 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) :
    goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      = (S.filter (fun t => Sub44Propagation.tau44 τ₁ K 1
          ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))).image
          (fun t => (fun _ : Fin 1 => t)) := by
  classical
  ext y
  constructor
  · intro hy
    have hyGT : y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) 1 :=
      goodPrefixes_subset_goodTuples S (Sub44Propagation.tau44 τ₁ K) 1 hy
    rw [goodTuples_one_eq_image235 S] at hyGT
    obtain ⟨t, htS, hty⟩ := Finset.mem_image.mp hyGT
    have hτle : Sub44Propagation.tau44 τ₁ K 1
        ≤ ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) :=
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes (le_refl 1) hy
    rw [← hty] at hτle
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, hτle⟩, hty⟩
  · intro hy
    obtain ⟨t, htA, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at htA
    rw [goodPrefixes_succ, Finset.mem_filter]
    refine ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => htA.1) (fun i j _ => ⟨t, htA.1, rfl⟩), ?_⟩
    rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38,
      extSet38_const223 S 0 t]
    exact htA.2

/-- `τ₁ ≤ |S|/2` for `τ₁ = tau1Canon S`, `S` nonempty. -/
theorem tau1Canon_le_half237 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card) :
    Sub57FinalAssembly.tau1Canon S ≤ (S.card : ℝ) / 2 := by
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hdef : Sub57FinalAssembly.tau1Canon S
      = Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) := rfl
  rw [hdef]
  have hle : Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ))
      ≤ (S.card : ℝ) ^ 2 / (2 * (S.card : ℝ)) :=
    (div_le_div_iff_of_pos_right (mul_pos (by norm_num) hsposR)).mpr
      (Sub57FinalAssembly.midRepSum44_le_sq_card)
  have heq : (S.card : ℝ) ^ 2 / (2 * (S.card : ℝ)) = (S.card : ℝ) / 2 := by
    field_simp
  linarith [hle, heq.le]

/-- `Σ_{good_1}|E| ≥ pair(S)/2` (odd `N`, `τ₁ = tau1Canon S`). -/
theorem sum_good1_E_ge237 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} :
    (((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)) / 2
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set A : Finset (ZMod N) := S.filter
    (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) with hAdef
  have hgood1 : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      = A.image (fun t => (fun _ : Fin 1 => t)) := by
    have h := good1_eq_image237 S τ₁ K
    rwa [Sub44Propagation.tau44_one] at h
  have hsumgood : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      = ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hgood1, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  have htotal : (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [pair_eq_midRep237 hNodd S]
    exact sum_card_Efib_eq_midRep223 hNodd S
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
    (fun t => ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
  have hbadle : (∑ t ∈ S.filter
        (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ τ₁ * (S.card : ℝ) := by
    calc (∑ t ∈ S.filter
          (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
        ≤ ∑ _t ∈ S.filter
            (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
            τ₁ := by
          apply Finset.sum_le_sum
          intro t ht
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ht).2)
      _ = (((S.filter
            (fun t => ¬ τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))).card : ℝ)
            * τ₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * τ₁ :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_filter_le S _) hτpos.le
      _ = τ₁ * (S.card : ℝ) := by ring
  have hmid := midRep_eq223 hNodd hSpos
  have hτS : τ₁ * (S.card : ℝ)
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) / 2 := by
    rw [pair_eq_midRep237 hNodd S]
    rw [← hτdef] at hmid
    linarith [hmid]
  have hAeq : ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
      = ∑ t ∈ S.filter (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)),
          ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := rfl
  rw [hsumgood]
  linarith [hsplit, hbadle, htotal, hτS, hAeq]

/-- `#good_1 ≤ pair(S)/τ₁` (odd `N`). -/
theorem card_good1_le237 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {K : ℝ} :
    ((goodPrefixes S
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ (((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ))
        / Sub57FinalAssembly.tau1Canon S := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set A : Finset (ZMod N) := S.filter
    (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) with hAdef
  have hgood1 : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      = A.image (fun t => (fun _ : Fin 1 => t)) := by
    have h := good1_eq_image237 S τ₁ K
    rwa [Sub44Propagation.tau44_one] at h
  have hcardA : (A.card : ℝ)
      = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) := by
    rw [hgood1, Finset.card_image_of_injective]
    intro x y hxy
    have h0 := congrFun hxy (0 : Fin 1)
    simpa using h0
  have hτle : τ₁ * (A.card : ℝ)
      ≤ ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    calc τ₁ * (A.card : ℝ)
        = ∑ _t ∈ A, τ₁ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          exact (Finset.mem_filter.mp ht).2
  have htotal : (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [pair_eq_midRep237 hNodd S]
    exact sum_card_Efib_eq_midRep223 hNodd S
  have hle : (∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  rw [hcardA] at hτle
  have hmul : τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    linarith [hτle, hle]
  rw [le_div_iff₀ hτpos]
  linarith [hmul]

/-- KM level-0: `|S|·exp(−C·B¹²)/2 ≤ τ₁` (density floor + `KMInput230 C`). -/
theorem tau1Canon_ge237 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ)) :
    (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2
      ≤ Sub57FinalAssembly.tau1Canon S := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hℓB : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ B237 kf := hℓle
  have hmidKM := midRep_ge_KM235 hKM S
  have hexp : Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12 ≤ (B237 kf) ^ 12 :=
      pow_le_pow_left₀ hℓnn hℓB 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have hmid : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S :=
    le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) hmidKM
  have hdef : Sub57FinalAssembly.tau1Canon S
      = Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) := rfl
  rw [hdef]
  have hdiv : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12)) / (2 * (S.card : ℝ))
      ≤ Sub44Propagation.midRepSum44 S / (2 * (S.card : ℝ)) :=
    (div_le_div_iff_of_pos_right
      (mul_pos (show (0 : ℝ) < 2 by norm_num) hsposR)).mpr hmid
  have heq : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12)) / (2 * (S.card : ℝ))
      = (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 := by
    field_simp
  linarith [hdiv, heq.le]

/-- `log(2N/x) ≤ B + C·B¹² + 2` for `x ≥ |S|·exp(−C·B¹²)/2` (density floor). -/
theorem log_two_div_le237 {C : ℝ} (hCnn : 0 ≤ C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    {x : ℝ} (hxpos : 0 < x)
    (hxge : (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 ≤ x) :
    Real.log (2 * (N : ℝ) / x) ≤ B237 kf + C * (B237 kf) ^ 12 + 2 := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hLpos : (0 : ℝ) < Real.exp (-(C * (B237 kf) ^ 12)) := Real.exp_pos _
  have hhalfpos : (0 : ℝ) < (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 :=
    div_pos (mul_pos hsposR hLpos) (by norm_num)
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hle1 : 2 * (N : ℝ) / x
      ≤ 2 * (N : ℝ) / ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2) :=
    div_le_div_of_nonneg_left (by linarith [hNposR]) hhalfpos hxge
  have heq1 : 2 * (N : ℝ) / ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
      = (4 * (N : ℝ) / (S.card : ℝ)) / Real.exp (-(C * (B237 kf) ^ 12)) := by
    field_simp
    ring
  have hlogle : Real.log (2 * (N : ℝ) / x)
      ≤ Real.log ((4 * (N : ℝ) / (S.card : ℝ)) / Real.exp (-(C * (B237 kf) ^ 12))) :=
    Real.log_le_log (div_pos (by linarith [hNposR]) hxpos) (le_trans hle1 (le_of_eq heq1))
  have hlogsplit : Real.log ((4 * (N : ℝ) / (S.card : ℝ)) / Real.exp (-(C * (B237 kf) ^ 12)))
      = Real.log (4 * (N : ℝ) / (S.card : ℝ)) + C * (B237 kf) ^ 12 := by
    rw [Real.log_div (div_pos (by linarith [hNposR]) hsposR).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have hlog4 : Real.log (4 * (N : ℝ) / (S.card : ℝ)) ≤ B237 kf + 1 := by
    have heq4 : 4 * (N : ℝ) / (S.card : ℝ) = 2 * (2 * (N : ℝ) / (S.card : ℝ)) := by ring
    have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_two_lt_d9
      linarith [h]
    have hpos2 : (0 : ℝ) < 2 * (N : ℝ) / (S.card : ℝ) :=
      div_pos (by linarith [hNposR]) hsposR
    calc Real.log (4 * (N : ℝ) / (S.card : ℝ))
        = Real.log 2 + Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
          rw [heq4, Real.log_mul (by norm_num) hpos2.ne']
      _ ≤ 1 + B237 kf := by unfold B237 at *; linarith [hlog2le, hℓle]
      _ = B237 kf + 1 := by ring
  linarith [hlogle, hlogsplit, hlog4]

/-- Per-fibre bound on `good_1`: `|E_t|·exp(−C(log(2N/τ₁))¹²) ≤ pair(E_t)/|E_t|`. -/
theorem pair_div_ge237 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)} {t : ZMod N} {τ₁ : ℝ}
    (hτpos : 0 < τ₁)
    (ht : τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) :
    ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
  classical
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hEposR : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) :=
    lt_of_lt_of_le hτpos ht
  have hEleN : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ≤ (N : ℝ) := by
    have h1 : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S 1 _)
    have h2 : (S.card : ℝ) ≤ (N : ℝ) := by
      have h := Finset.card_le_univ S
      rw [ZMod.card N] at h
      exact_mod_cast h
    linarith [h1, h2]
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)
      / ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hEposR]
    linarith [hEleN, hNposR]
  have hlogle : Real.log (2 * (N : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ Real.log (2 * (N : ℝ) / τ₁) :=
    Real.log_le_log (div_pos (by linarith [hNposR]) hEposR)
      (div_le_div_of_nonneg_left (by linarith [hNposR]) hτpos ht)
  have hexp : Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle := pow_le_pow_left₀ hlognn hlogle 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have hpairge : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ) := by
    have hKM1 := midRep_ge_KM235 hKM (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t))
    have hmidle := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := S) hNodd 1
      (fun _ => t)
    exact le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _))
      (le_trans hKM1 hmidle)
  rw [le_div_iff₀ hEposR]
  have heq : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
        * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
      = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) := by ring
  rwa [heq]

/-- **Level-1 AvgPairWeak (hybrid)**: odd `N`, `KMInput230 C`,
`0≤C`, density floor, and budget
`C·(B+C·B¹²+2)¹² ≤ log(K/2)` imply the level-1 weak bound at
`τ₁ = tau1Canon S`. (Per-fibre `pair ≥ |E|²·L(τ₁)` via KM;
`Σ_{good_1}|E| ≥ pair/2`; `#good_1 ≤ pair/τ₁`.) -/
theorem avgPairWeak_level1_hybrid237 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    {K : ℝ} (hKpos : 0 < K)
    (hBud : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ Real.log (K / 2)) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (1 + 1))
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set pairS : ℝ := ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
    with hpairdef
  have hpairpos : 0 < pairS := by
    rw [hpairdef, pair_eq_midRep237 hNodd S]
    have hmid := midRep_eq223 hNodd hSpos
    rw [hmid]
    exact mul_pos (mul_pos (by norm_num) hsposR) hτpos
  -- L(τ₁) ≥ 2/K from the budget
  have hτge : (S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2 ≤ τ₁ :=
    tau1Canon_ge237 hCnn hKM hkf2 hSpos hdens
  have hΛnn : (0 : ℝ) ≤ B237 kf + C * (B237 kf) ^ 12 + 2 := by
    have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hCnn (pow_nonneg hBnn 12)
    linarith [hBnn, hnn]
  have hlognn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) / τ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hτpos]
    have hτleN : τ₁ ≤ (N : ℝ) := by
      have h1 : τ₁ ≤ (S.card : ℝ) := Sub57FinalAssembly.tau1Canon_le_card
      have h2 : (S.card : ℝ) ≤ (N : ℝ) := by
        have h := Finset.card_le_univ S
        rw [ZMod.card N] at h
        exact_mod_cast h
      linarith [h1, h2]
    linarith [hτleN, hNposR]
  have hlogle : Real.log (2 * (N : ℝ) / τ₁) ≤ B237 kf + C * (B237 kf) ^ 12 + 2 :=
    log_two_div_le237 hCnn hkf2 hSpos hdens hτpos hτge
  have hLge : 2 / K ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) := by
    have hexp : Real.exp (-(C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) := by
      apply Real.exp_le_exp.mpr
      have hpowle := pow_le_pow_left₀ hlognn hlogle 12
      have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
      linarith [hmul]
    have heq : Real.exp (-Real.log (K / 2)) = 2 / K := by
      rw [Real.exp_neg, Real.exp_log (div_pos hKpos (by norm_num)), inv_div]
    have hle : Real.exp (-Real.log (K / 2))
        ≤ Real.exp (-(C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12)) :=
      Real.exp_le_exp.mpr (by linarith [hBud])
    linarith [hexp, hle, heq.le]
  -- good_1 as filter image; fibre bound summed
  set A : Finset (ZMod N) := S.filter
    (fun t => τ₁ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)) with hAdef
  have hgood1 : goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1
      = A.image (fun t => (fun _ : Fin 1 => t)) := by
    have h := good1_eq_image237 S τ₁ K
    rwa [Sub44Propagation.tau44_one] at h
  have hsumgood : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      = ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hgood1, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  have hsumdiv : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
        ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
      = ∑ t ∈ A, ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    rw [hgood1, Finset.sum_image]
    · intro x _ y _ hxy
      have h0 := congrFun hxy (0 : Fin 1)
      simpa using h0
  have hmain : pairS / K
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 S 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := by
    have hterm : ∀ t ∈ A,
        ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
            * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
          ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
      intro t ht
      exact pair_div_ge237 hCnn hKM hNodd hτpos (Finset.mem_filter.mp ht).2
    have hsumge := Finset.sum_le_sum hterm
    have hfactor : (∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
          * Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)))
        = Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
          * ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    have hEg := sum_good1_E_ge237 hNodd hSpos (K := K)
    have hEg' : pairS / 2
        ≤ ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
      have h1 : pairS / 2
          ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1,
              ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) := hEg
      rwa [hsumgood] at h1
    have hLnn : (0 : ℝ) ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12)) :=
      (Real.exp_pos _).le
    have hge : (2 / K) * (pairS / 2)
        ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / τ₁)) ^ 12))
          * ∑ t ∈ A, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) :=
      mul_le_mul hLge hEg' (by linarith [hpairpos]) (by linarith [hLge, hKpos])
    have heq2 : (2 / K) * (pairS / 2) = pairS / K := by field_simp
    rw [hsumdiv]
    linarith [hsumge, hfactor, hge, heq2.le]
  -- target bound: 2τ(2)#good_1 = τ₁#good_1/K ≤ pairS/K
  have htarget : (2 * Sub44Propagation.tau44 τ₁ K (1 + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
      ≤ pairS / K := by
    have hτ2 : Sub44Propagation.tau44 τ₁ K (1 + 1) = τ₁ / (2 * K) := by
      simp [Sub44Propagation.tau44]
    have hcard := card_good1_le237 hNodd hSpos (K := K)
    have hmul : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) * τ₁
        ≤ pairS := by
      have h := (le_div_iff₀ hτpos).mp hcard
      have hpairS : pairS = ((Sub38ExtensionEnergy.pairEnergy38 S 0
          (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := rfl
      rw [← hpairS] at h
      exact h
    have heq : (2 * Sub44Propagation.tau44 τ₁ K (1 + 1))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ)
        = (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) 1).card : ℝ) * τ₁) / K := by
      rw [hτ2]
      field_simp
    rw [heq]
    exact (div_le_div_iff_of_pos_right hKpos).mpr hmul
  exact le_trans htarget hmain

/-- **Produced level-1 hybrid bound**: `KMInput230 C`, budget
`C·(B+C·B¹²+2)¹² ≤ kf` (from `exists_kf0_scale237`) at produced
tuples imply level-1 `AvgPairWeak`. -/
theorem avgPairWeak_level1_produced237 {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) (1 + 1))
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1,
          ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 1 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 (X''.image f) 1 y).card : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  have hk2 : 2 ≤ kf := (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hkpos : 0 < kf := by omega
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens34]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hlogK2 : Real.log ((8 * Real.exp (363 * (kf : ℝ))) / 2)
      = 363 * (kf : ℝ) + Real.log 4 := by
    have heq : (8 * Real.exp (363 * (kf : ℝ))) / 2 = 4 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hBud : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12
      ≤ Real.log ((8 * Real.exp (363 * (kf : ℝ))) / 2) := by
    rw [hlogK2]
    have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hkfR : (0 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkpos.le
    linarith [hkfBig, hlog4nn, hkfR]
  exact avgPairWeak_level1_hybrid237 hC.le hKM hNodd hk2 hSpos hdens34 hKpos hBud

/-! ## §C. Scale236 discharge (levels `r≥2`) from the big-pair bound -/

/-- `Σ_{pairs}|Tfin|^r ≤ |S|^{r+2}` (crude: `#pairs ≤ |S|²`, `|Tfin| ≤ |S|`). -/
theorem sum_Tfin_pow_le237 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
      ≤ (S.card : ℝ) ^ (r + 2) := by
  classical
  have hTleS : ∀ p : ZMod N × ZMod N, ((Tfin225 S p.1 p.2).card : ℝ) ≤ (S.card : ℝ) := by
    intro p
    have hsub : Tfin225 S p.1 p.2 ⊆ S :=
      fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
    exact_mod_cast Finset.card_le_card hsub
  calc (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
      ≤ ∑ _p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (S.card : ℝ) ^ r := by
        apply Finset.sum_le_sum
        intro p _
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hTleS p) r
    _ = (((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
          * (S.card : ℝ) ^ r := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) ^ 2 * (S.card : ℝ) ^ r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card
            ≤ (S ×ˢ S).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_product] at h1
        have h2 : ((((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))
            ≤ (((S.card * S.card : ℕ)) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        have heq : (S.card : ℝ) * (S.card : ℝ) = (S.card : ℝ) ^ 2 := by ring
        linarith [h2, heq.le]
    _ = (S.card : ℝ) ^ (r + 2) := by
        rw [← pow_add]
        congr 1
        ring

/-- **Scale236 discharge**: given the budgets
`C·Λ₁¹² ≤ kf` (`Λ₁ = B+C·B¹²+2`, from `exists_kf0_scale237`),
the big-pair bound `hBig237`
(`Σ_{|Tfin|≥t0}|Tfin|² ≥ |S|⁴L⁴exp(−2CΛ₁¹²)/8`, `t0=|S|L/2`,
`L=exp(−C·B¹²)` — the `Q₁²/#P` route, remaining analytic input),
density floor, and `log|S|`-free crude bounds, `Scale236`
holds at levels `2≤r<kf` with `K = 8·exp(363·kf)`. -/
theorem Scale236_of_big237 {C : ℝ} (hCnn : 0 ≤ C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    (hBud1 : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hBig : (S.card : ℝ) ^ 4 * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
          * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
        ≤ ∑ p ∈ ((S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
            (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) :
    Scale236 (kf := kf) S (Sub57FinalAssembly.tau1Canon S)
      (8 * Real.exp (363 * (kf : ℝ))) C := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  set τ₁ : ℝ := Sub57FinalAssembly.tau1Canon S with hτdef
  set Kprod : ℝ := 8 * Real.exp (363 * (kf : ℝ)) with hKdef
  set L : ℝ := Real.exp (-(C * (B237 kf) ^ 12)) with hLdef
  set Λ₁ : ℝ := B237 kf + C * (B237 kf) ^ 12 + 2 with hΛdef
  set t0 : ℝ := (S.card : ℝ) * L / 2 with ht0def
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hΛnn : 0 ≤ Λ₁ := by
    rw [hΛdef]
    have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
      mul_nonneg hCnn (pow_nonneg hBnn 12)
    linarith [hBnn, hnn]
  have hLpos : 0 < L := by rw [hLdef]; exact Real.exp_pos _
  have ht0pos : 0 < t0 := by
    rw [ht0def]
    exact div_pos (mul_pos hsposR hLpos) (by norm_num)
  have hKpos : 0 < Kprod := by rw [hKdef]; positivity
  have hKge1 : (1 : ℝ) ≤ Kprod := by
    rw [hKdef]
    have h1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    linarith [h1]
  have h2Kpos : (0 : ℝ) < 2 * Kprod := by linarith [hKpos]
  have h2Kge2 : (2 : ℝ) ≤ 2 * Kprod := by linarith [hKge1]
  have hτhalf : τ₁ ≤ (S.card : ℝ) / 2 := tau1Canon_le_half237 hSpos
  have hτhalf2 : 2 * τ₁ ≤ (S.card : ℝ) := by linarith [hτhalf]
  have hBud2 : C * (B237 kf) ^ 12 ≤ (kf : ℝ) := by
    have hBΛ : B237 kf ≤ Λ₁ := by
      rw [hΛdef]
      have hnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
        mul_nonneg hCnn (pow_nonneg hBnn 12)
      linarith [hnn]
    calc C * (B237 kf) ^ 12 ≤ C * Λ₁ ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBΛ 12) hCnn
      _ ≤ (kf : ℝ) := hBud1
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    ring
  have hKlog : Real.log (2 * Kprod) = 363 * (kf : ℝ) + Real.log 16 := by
    rw [hKdef]
    have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
        = 16 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  intro r hr2 hrkf
  have hr1 : 1 ≤ r := by omega
  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hkf1R : (1 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (show 1 ≤ kf by omega)
  set P' : Finset (ZMod N × ZMod N) := ((S ×ˢ S).filter
      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
      (fun p => t0 ≤ ((Tfin225 S p.1 p.2).card : ℝ)) with hP'def
  refine ⟨P', t0, Λ₁, Finset.filter_subset _ _, ht0pos, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    exact log_two_div_le237 hCnn hkf2 hSpos hdens
      (lt_of_lt_of_le ht0pos (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hp).2
  · -- numeric domination
    have hτr : Sub44Propagation.tau44 τ₁ Kprod r = τ₁ / (2 * Kprod) ^ (r - 1) := rfl
    have hτr1 : Sub44Propagation.tau44 τ₁ Kprod (r + 1) = τ₁ / (2 * Kprod) ^ r := by
      unfold Sub44Propagation.tau44
      rw [Nat.add_sub_cancel]
    have hSumTfin := sum_Tfin_pow_le237 S r
    have hgood : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
        ≤ (S.card : ℝ) ^ r := by
      have h := Erdos787Analytic.Sub214OffDiag.card_goodPrefixes_le214 S
        (Sub44Propagation.tau44 τ₁ Kprod) r
      have hc : (((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℕ) : ℝ)
          ≤ (((S.card ^ r : ℕ)) : ℝ) := by exact_mod_cast h
      push_cast at hc
      exact hc
    have hterm1 : Sub44Propagation.tau44 τ₁ Kprod r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        ≤ (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
      calc Sub44Propagation.tau44 τ₁ Kprod r
            * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
          = (τ₁ / (2 * Kprod) ^ (r - 1))
            * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                (((Tfin225 S p.1 p.2).card : ℝ)) ^ r) := by rw [hτr]
        _ ≤ (τ₁ / (2 * Kprod) ^ (r - 1)) * (S.card : ℝ) ^ (r + 2) :=
            mul_le_mul_of_nonneg_left hSumTfin (div_nonneg hτpos.le (pow_pos h2Kpos _).le)
        _ ≤ (((S.card : ℝ) / 2) / (2 * Kprod) ^ (r - 1)) * (S.card : ℝ) ^ (r + 2) :=
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_right (pow_pos h2Kpos _)).mpr hτhalf)
              (pow_nonneg hsposR.le _)
        _ = (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
            rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
            field_simp
            ring
    have hterm2 : 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
          * (S.card : ℝ) ^ 2
        ≤ (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
      have hpow2K : (2 * Kprod) ^ r = (2 * Kprod) ^ (r - 1) * (2 * Kprod) := by
        nth_rewrite 1 [show r = (r - 1) + 1 by omega]
        rw [pow_succ]
      calc 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
            * (S.card : ℝ) ^ 2
          = (2 * τ₁ / (2 * Kprod) ^ r)
            * (((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
              * (S.card : ℝ) ^ 2) := by rw [hτr1]; ring
        _ ≤ (2 * τ₁ / (2 * Kprod) ^ r) * ((S.card : ℝ) ^ r * (S.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hgood (pow_nonneg hsposR.le 2))
              (div_nonneg (mul_nonneg (by norm_num) hτpos.le) (pow_pos h2Kpos _).le)
        _ = (2 * τ₁ / (2 * Kprod) ^ r) * (S.card : ℝ) ^ (r + 2) := by
            rw [← pow_add]
        _ ≤ ((S.card : ℝ) / (2 * Kprod) ^ r) * (S.card : ℝ) ^ (r + 2) :=
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_right (pow_pos h2Kpos _)).mpr hτhalf2)
              (pow_nonneg hsposR.le _)
        _ = (S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ r := by
            rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]
            ring
        _ ≤ (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1)) := by
            apply div_le_div_of_nonneg_left (pow_nonneg hsposR.le _)
              (mul_pos (by norm_num) (pow_pos h2Kpos _))
            calc 2 * (2 * Kprod) ^ (r - 1) = (2 * Kprod) ^ (r - 1) * 2 := by ring
              _ ≤ (2 * Kprod) ^ (r - 1) * (2 * Kprod) :=
                  mul_le_mul_of_nonneg_left h2Kge2 (pow_nonneg h2Kpos.le _)
              _ = (2 * Kprod) ^ r := hpow2K.symm
    have hLHSle : Sub44Propagation.tau44 τ₁ Kprod r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
            * (S.card : ℝ) ^ 2
        ≤ (S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ (r - 1) := by
      have h := add_le_add hterm1 hterm2
      have heq : (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1))
          + (S.card : ℝ) ^ (r + 3) / (2 * (2 * Kprod) ^ (r - 1))
          = (S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ (r - 1) := by
        field_simp
        ring
      linarith [h, heq.le]
    -- RHS lower bound via hBig
    have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_two_lt_d9
      linarith [h]
    have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr1, Nat.cast_one]
    have hcast2 : ((2 * r + 2 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
    have hcast3 : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
    have hlogineq : ((2 * r + 1 : ℕ) : ℝ) * Real.log 2
        ≤ -(((r : ℝ) + 2) * (C * Λ₁ ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod) := by
      rw [hcast1, hcast2, hcast3, hKlog, hlog16]
      have hterm1' : ((r : ℝ) + 2) * (C * Λ₁ ^ 12) ≤ ((r : ℝ) + 2) * (kf : ℝ) :=
        mul_le_mul_of_nonneg_left hBud1 (by linarith [hr2R])
      have hterm2' : (2 * (r : ℝ) + 2) * (C * (B237 kf) ^ 12)
          ≤ (2 * (r : ℝ) + 2) * (kf : ℝ) :=
        mul_le_mul_of_nonneg_left hBud2 (by linarith [hr2R])
      have h360 : (360 * (r : ℝ) - 367) * 1 ≤ (360 * (r : ℝ) - 367) * (kf : ℝ) :=
        mul_le_mul_of_nonneg_left hkf1R (by linarith [hr2R])
      have hlogterm : (-5 : ℝ) ≤ (2 * (r : ℝ) - 5) * Real.log 2 := by
        have h1 : (0 : ℝ) ≤ 5 * (1 - Real.log 2) + 2 * (r : ℝ) * Real.log 2 :=
          add_nonneg (mul_nonneg (by norm_num) (by linarith [hlog2le]))
            (mul_nonneg (by linarith [hr2R]) hlog2nn)
        have h2 : (0 : ℝ) ≤ 2 * (r : ℝ) * Real.log 2 :=
          mul_nonneg (by linarith [hr2R]) hlog2nn
        linarith [h1, hlog2le, h2]
      linarith [hterm1', hterm2', h360, hlogterm]
    have hLpow : L ^ (2 * r + 2)
        = Real.exp (-(((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))) := by
      rw [hLdef, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2Kpow : (2 * Kprod) ^ (r - 1)
        = Real.exp (((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod)) := by
      rw [Real.exp_nat_mul, Real.exp_log h2Kpos]
    have hprod_ge : (2 : ℝ) ^ (2 * r + 1)
        ≤ Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
          * (2 * Kprod) ^ (r - 1) := by
      have hprodeq : Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
            * (2 * Kprod) ^ (r - 1)
          = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))
              - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
              + ((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod)) := by
        rw [hLpow, h2Kpow, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> push_cast [Nat.cast_sub hr1.le] <;> ring
      calc (2 : ℝ) ^ (2 * r + 1)
          = Real.exp (((2 * r + 1 : ℕ) : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))
              - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
              + ((r - 1 : ℕ) : ℝ) * Real.log (2 * Kprod)) :=
            Real.exp_le_exp.mpr hlogineq
        _ = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
            * (2 * Kprod) ^ (r - 1) := hprodeq.symm
    have hRHSge : (S.card : ℝ) ^ (2 * r + 2) / (2 * Kprod) ^ (r - 1)
        ≤ Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
          * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := by
      have hdivge : (1 : ℝ) / (2 * Kprod) ^ (r - 1)
          ≤ Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
            / (2 : ℝ) ^ (2 * r + 1) := by
        rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _), div_mul_eq_mul_div,
          div_le_iff₀ (pow_pos h2Kpos _)]
        linarith [hprod_ge]
      have hexp2 : Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12)))
            * Real.exp (-(2 * (C * Λ₁ ^ 12)))
          = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hpowS : (S.card : ℝ) ^ (2 * r - 2) * (S.card : ℝ) ^ 4
          = (S.card : ℝ) ^ (2 * r + 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hpowL : L ^ (2 * r - 2) * L ^ 4 = L ^ (2 * r + 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow2 : (2 : ℝ) ^ (2 * r - 2) * 8 = (2 : ℝ) ^ (2 * r + 1) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
        congr 1
        omega
      have heqRHS : Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
            * ((S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8)
          = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
            * (S.card : ℝ) ^ (2 * r + 2) / (2 : ℝ) ^ (2 * r + 1) := by
        calc Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
              * ((S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8)
            = (Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12)))
                * Real.exp (-(2 * (C * Λ₁ ^ 12))))
              * ((S.card : ℝ) ^ (2 * r - 2) * (S.card : ℝ) ^ 4)
              * (L ^ (2 * r - 2) * L ^ 4) / ((2 : ℝ) ^ (2 * r - 2) * 8) := by
              rw [ht0def, div_pow, mul_pow]
              ring
          _ = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
              * (S.card : ℝ) ^ (2 * r + 2) / (2 : ℝ) ^ (2 * r + 1) := by
              rw [hexp2, hpowS, hpowL, hpow2]
              ring
      calc (S.card : ℝ) ^ (2 * r + 2) / (2 * Kprod) ^ (r - 1)
          = (1 / (2 * Kprod) ^ (r - 1)) * (S.card : ℝ) ^ (2 * r + 2) := by ring
        _ ≤ (Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
              / (2 : ℝ) ^ (2 * r + 1)) * (S.card : ℝ) ^ (2 * r + 2) :=
            mul_le_mul_of_nonneg_right hdivge (pow_nonneg hsposR.le _)
        _ = Real.exp (-(((r : ℝ) + 2) * (C * Λ₁ ^ 12))) * L ^ (2 * r + 2)
              * (S.card : ℝ) ^ (2 * r + 2) / (2 : ℝ) ^ (2 * r + 1) := by ring
        _ = Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
              * ((S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8) :=
            heqRHS.symm
        _ ≤ Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
              * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hBig
              (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0pos.le _))
    -- assemble: |S|^{r-1} * LHS ≤ |S|^{2r+2}/(2K)^{r-1} ≤ RHS
    have hpowabs : (S.card : ℝ) ^ (r - 1) * (S.card : ℝ) ^ (r + 3)
        = (S.card : ℝ) ^ (2 * r + 2) := by
      rw [← pow_add]
      congr 1
      omega
    calc (S.card : ℝ) ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ Kprod r
              * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ Kprod (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ Kprod) r).card : ℝ)
                * (S.card : ℝ) ^ 2)
        ≤ (S.card : ℝ) ^ (r - 1)
          * ((S.card : ℝ) ^ (r + 3) / (2 * Kprod) ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left hLHSle (pow_nonneg hsposR.le _)
      _ = (S.card : ℝ) ^ (2 * r + 2) / (2 * Kprod) ^ (r - 1) := by
          rw [← mul_div_assoc, hpowabs]
      _ ≤ Real.exp (-((r : ℝ) * (C * Λ₁ ^ 12))) * t0 ^ (2 * r - 2)
          * (∑ p ∈ P', (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2) := hRHSge

/-- **Produced Scale236** from `exists_kf0_scale237` budgets +
`hBig237` at produced tuples. -/
theorem Scale236_produced_of_big237 {C : ℝ} (hC : 0 < C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hBig : ((X''.image f).card : ℝ) ^ 4
          * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
          * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
        ≤ ∑ p ∈ (((X''.image f) ×ˢ (X''.image f)).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f))).filter
            (fun p => (((X''.image f).card : ℝ)
                * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 (X''.image f) p.1 p.2).card : ℝ)),
            (((Tfin225 (X''.image f) p.1 p.2).card : ℝ)) ^ 2) :
    Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C := by
  classical
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, _hNodd⟩ := hprod
  have hk2 : 2 ≤ kf := (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hkpos : 0 < kf := by omega
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens34]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  exact Scale236_of_big237 hC.le hk2 hSpos hdens34 hkfBig hBig

/-! ## §D. Const-tuple lower bounds for `F_r` -/

/-- `F_r(U) ≥ Σ_{t∈U}|E_t|` for `U ⊆ S`, `r≥1` (constant tuples). -/
theorem Fmass_ge_const237 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r)
    {U : Finset (ZMod N)} (hUS : U ⊆ S) :
    (∑ t ∈ U, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      ≤ Erdos787Analytic.Sub231WeakFibre.Fmass231 S r U := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hsub : U.image (fun t => (fun _ : Fin (s + 1) => t))
      ⊆ (goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1)).filter
          (fun y => ∀ j, y j ∈ U) := by
    intro y hy
    obtain ⟨t, htU, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter]
    exact ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => hUS htU) (fun i j _ => ⟨t, hUS htU, rfl⟩), fun _ => htU⟩
  calc (∑ t ∈ U, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ))
      = ∑ y ∈ U.image (fun t => (fun _ : Fin (s + 1) => t)),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro t _
          rw [extSet38_const223 S s t]
        · intro x _ y _ hxy
          have h0 := congrFun hxy (0 : Fin (s + 1))
          simpa using h0
    _ ≤ ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1)).filter
          (fun y => ∀ j, y j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ = Erdos787Analytic.Sub231WeakFibre.Fmass231 S (s + 1) U := rfl

/-- `Σ_{GT_r}|E|·pair(E) ≥ Σ_{t∈S}|E_t|·pair(E_t)` (`r≥1`, constant tuples). -/
theorem sum_GT_pair_ge_const237 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hsub : S.image (fun t => (fun _ : Fin (s + 1) => t))
      ⊆ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1) := by
    intro y hy
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
    exact Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun _ => htS) (fun i j _ => ⟨t, htS, rfl⟩)
  calc (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      = ∑ y ∈ S.image (fun t => (fun _ : Fin (s + 1) => t)),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ) := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro t _
          rw [extSet38_const223 S s t]
          unfold Sub38ExtensionEnergy.pairEnergy38
          rw [extSet38_const223 S s t]
        · intro x _ y _ hxy
          have h0 := congrFun hxy (0 : Fin (s + 1))
          simpa using h0
    _ ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (s + 1),
          ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S (s + 1) y : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- `Σ_{pairs}F_r(Tfin) ≥ Σ_t|E_t|·pair(E_t)` (`r≥1`):
swap identity + const tuples. -/
theorem sum_pairs_F_ge_const237 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) (hr : 1 ≤ r) :
    (∑ t ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 1 (fun _ => t) : ℕ) : ℝ))
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) := by
  rw [sum_Fmass_pairs_eq236 S r]
  exact sum_GT_pair_ge_const237 S r hr

end Erdos787Analytic.Sub237HFNum

#print axioms Erdos787Analytic.Sub237HFNum.sum_Fmass_pairs_eq236
#print axioms Erdos787Analytic.Sub237HFNum.sum_inter_Efib_eq_pair236
#print axioms Erdos787Analytic.Sub237HFNum.sum_Tfin_pow_le236
#print axioms Erdos787Analytic.Sub237HFNum.midRep_le_sq236
#print axioms Erdos787Analytic.Sub237HFNum.HF235_level_of_HFprime236
#print axioms Erdos787Analytic.Sub237HFNum.HF235_level_of_HFpp236
#print axioms Erdos787Analytic.Sub237HFNum.HFpp236_one236
#print axioms Erdos787Analytic.Sub237HFNum.HF235_one236
#print axioms Erdos787Analytic.Sub237HFNum.HNum235_level_of_scale236
#print axioms Erdos787Analytic.Sub237HFNum.HNum235_of_scale236
#print axioms Erdos787Analytic.Sub237HFNum.avgPairWeak236_produced
#print axioms Erdos787Analytic.Sub237HFNum.exists_kf0_scale237
#print axioms Erdos787Analytic.Sub237HFNum.avgPairWeak_level1_hybrid237
#print axioms Erdos787Analytic.Sub237HFNum.avgPairWeak_level1_produced237
#print axioms Erdos787Analytic.Sub237HFNum.Scale236_of_big237
#print axioms Erdos787Analytic.Sub237HFNum.Scale236_produced_of_big237
#print axioms Erdos787Analytic.Sub237HFNum.Fmass_ge_const237
#print axioms Erdos787Analytic.Sub237HFNum.sum_GT_pair_ge_const237
#print axioms Erdos787Analytic.Sub237HFNum.sum_pairs_F_ge_const237
