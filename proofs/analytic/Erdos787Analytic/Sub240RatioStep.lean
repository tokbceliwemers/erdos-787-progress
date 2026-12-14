import Erdos787Analytic.Sub238HF235
import Erdos787Analytic.Sub237HFNum
import Erdos787Analytic.Sub235CliqueKM
import Erdos787Analytic.Sub231WeakFibre
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub214OffDiag
import Erdos787Analytic.Sub227ProducedScale
import Erdos787Analytic.Sub244KMAudit

/-!
# Sub240: RatioStep239 via CS/Titu chain (levels r>=2 discharged modulo hBig240), HF235 assembly

Scratch only: C:\\Temp\\opencode\\sub240_ratiostep.lean. No edits to proofs/, verify_all.py, README.
No lake build, no sorry/native_decide. Verify: lake env lean C:\\Temp\\opencode\\sub240_ratiostep.lean
from C:\\Users\\skaya\\Desktop\\temp\\proofs\\analytic.
Base copied verbatim from sub239_cumratio.lean (namespace renamed Sub240RatioStep; lemma names keep
239 suffixes): snoc decomposition G_succ_eq239, inner_CS239, sum_Esq_GT_ge239, sum_E_GT_le239,
Titu_GT239, G_sq_le239, RatioStep239 def, cum238_step_of_RatioStep239, avgPairWeak239_produced_of_RatioStep.
Imports Sub238HF235/Sub237HFNum/Sub235CliqueKM/Sub231WeakFibre/Sub230KMHp1/Sub214OffDiag (oleans present).
Numerics: sub240_ratiostep.py (aligned per-level: actual RatioStep margins
interval 3.994, subgroup 1 tight, two-int ~3.6, random60 2.3->3.9, random80
7.4->11.1; inner-CS SP2E/need = 0.16 / 1/|S| / 0.16 / <1 / >1 resp.;
proposed-LB/need ~1e-5..1e-3; reverse-Markov counterexample for #big).

## Verdict (corrected after numerics: the proposed closing chain is refuted)
- RatioStep239 (B:=|S|^2) is NOT proved here. The proposed route
  G_{k+1} >= Sigma pair^2/|E| >= (Sigma pair)^2/Sigma|E| is refuted at
  scaled analogues (sub240_ratiostep.py): the inner-CS step already loses
  ~avg|E_y| (subgroup: exactly |S|, SP2E/need=1/|S|), step 4's derivation
  (subtracting only threshold-small fibres over S^k) does not account for
  pairwise-bad tuples in S^k\GT_k, and step 5's exponent mixes the old
  denominator |S|^{k-1}pair with the CS denominator: the correct ratio for
  the assembled lower bound is (alpha L)^{4k-1}/(4|S|^2) << 1, not
  (alpha L)^{4k-3/2}|S|^2/4. Actual RatioStep margins at analogues are
  >=1 (subgroup tight =1), so RatioStep239 itself remains plausible;
  a proof needs a sharper inner inequality (no CS loss) / Fourier main
  terms, not formalised here. Exact remaining = RatioStep239
  (equivalently cum238 per-step via G_succ_eq239). Valid chain pieces are
  formalised in SS3 (pair>=|E|^2/|S| summed; S^k second-moment upper
  bound; CS denominator bound (Sigma_GT|E|)^2 <= pair(S)|S|^{2k};
  G_k <= |S|^2 Sigma_GT|E|), showing precisely where the losses sit.
- hBig237 (Sub237 form, t0=|S|L/2) is NOT discharged. The proposed
  #big >= Sigma|Tfin|/|S| step is false in general (reverse Markov:
  values [100,49,...,49] with t0=50, max=100 give Sigma/max=50 > #big=1;
  see sub240_ratiostep.py). Subtraction t0^2#pairs kills the
  Q1^2/#P bound (ratio ~1/(4 alpha^2 L) >> 1), and the earlier t0'=|S|L^3/2
  sketch via Q1>=|S|^3L^2 is also invalid (Q1:=Sigma_t pair(E_t) <=
  Sigma_t|E_t|^2, pair(E)<=|E|^2). SS-A/SS-B prove only the budgets
  (exists_kf0_scale240) and log bound (log_two_div_le240) for a future
  threshold-|S|L^3/2 discharge; hBig/Scale236 remains a hypothesis.
- Assembly avgPairWeak239_produced_of_RatioStep (retained): KMInput230 +
  HF235 (from RatioStep239 all-levels form) + Scale236 discharge via
  hBig237 hypothesis (levels>=2) + Sub237 level-1 hybrid (r=1) =>
  AvgPairWeak231 at produced tuples, modulo KMInput230 (Sub229 scope),
  RatioStep239, and hBig237.

## Steering addendum (Sub244 L_hp1): does not rescue the chain
- SS-D wraps Sub244 `pair0_ge_hp1_244`/`sum_sq_pi_ge_hp1_244` (KM-free,
  modulo `TraceAlt242` only, absolute `L_hp1 = 1/(8·exp(363kf))`, no
  `C230`) and proves `HF235_produced_of_TraceAlt_Ratio240`:
  `TraceAlt242 + produced + RatioStep239 (B=|S|^2) => HF235`, `kf≥2`
  absolute (produced gives `2^88≤kf`).
- BUT plugging `L_hp1` into the `Sigma pair^2/|E|` Titu/Jensen chain
  still fails structurally (sub240_ratiostep.py, steering section):
  subgroup exact ratio `Sigma pair^2/|E| / (B·G_k/|S|) = 1/|S|` for
  every `L,kf` (inner-CS loses `avg|E_y|`, tight case `=|S|`); correct
  log-ratio `= -(4k-1)(363kf+log8+log(1/alpha)) - 2log|S| - log4 < 0`
  (the `+log|S|` in the steering estimate has the wrong sign; cf.
  `(alpha L)^{4k-1}/(4|S|^2)` above). `L_hp1` vs `L_KM=exp(-C·B^12)`
  crossover is at `kf ~ 10^60` (C=1) and is irrelevant: the loss is in
  the inner-CS step, not the level-0 constant. FLAG (exact step):
  step 2 (`inner_CS239` summed) loses `~avg|E_y|`; any proof of
  RatioStep239 must avoid it (sharp inner inequality / Fourier).
  `KMInput230` is needed only in the retained AvgPairWeak assembly
  (Sub237 level-1/Scale with `C230`), not in RatioStep=>HF235.
-/


open Erdos787Analytic
open Erdos787Analytic.Sub238HF235
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub235CliqueKM
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub240RatioStep

set_option maxRecDepth 8192

/-! ## §1. Snoc decomposition of `G238` and the inner CS bound -/

/-- Snoc of a GT tuple by an extension is GT. -/
theorem snoc_mem_GT239 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} {y : Fin k → ZMod N} {a : ZMod N}
    (hy : y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
    (ha : a ∈ Sub38ExtensionEnergy.extSet38 S k y) :
    Fin.snoc y a ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1) := by
  classical
  obtain ⟨hyS, hypair⟩ := Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy
  have haS : a ∈ S := Sub38ExtensionEnergy.extSet38_subset S k y ha
  have haE : ∀ j : Fin k, y j + a ∈ Sub38ExtensionEnergy.twoS38 S :=
    (Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS.mp ha).2
  apply Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
  · intro j
    rcases fin_eq_last_or_cast238 j with rfl | ⟨i, rfl⟩
    · rw [Fin.snoc_last]
      exact haS
    · rw [Fin.snoc_castSucc]
      exact hyS i
  · intro i j hij
    rcases fin_eq_last_or_cast238 i with rfl | ⟨i', rfl⟩ <;>
      rcases fin_eq_last_or_cast238 j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl _)
    · rw [Fin.snoc_last, Fin.snoc_castSucc]
      obtain ⟨w, hwS, hw⟩ := (mem_twoS_iff236 S (y j') a).mp (haE j')
      exact ⟨w, hwS, by rw [add_comm a (y j')]; exact hw⟩
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (mem_twoS_iff236 S (y i') a).mp (haE i')
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hypair i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- `init` of a GT tuple is GT, and `last` lies in its extension set. -/
theorem init_mem_GT239 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} {z : Fin (k + 1) → ZMod N}
    (hz : z ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1)) :
    Fin.init z ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k
      ∧ z (Fin.last k) ∈ Sub38ExtensionEnergy.extSet38 S k (Fin.init z) := by
  classical
  obtain ⟨hzS, hypair⟩ := Sub31ZModConfig.mem_goodTuples_midpointGoodPred hz
  have hinit_coords : ∀ i : Fin k, Fin.init z i ∈ S := fun i => hzS (Fin.castSucc i)
  have hpair_cast : ∀ i j : Fin k, i < j →
      ∃ w ∈ S, Fin.init z i + Fin.init z j = w + w := by
    intro i j hij
    exact hypair (Fin.castSucc i) (Fin.castSucc j)
      (Fin.castSucc_lt_castSucc_iff.mpr hij)
  refine ⟨Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall hinit_coords hpair_cast, ?_⟩
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  refine ⟨hzS (Fin.last k), fun i => ?_⟩
  have hlt : (Fin.castSucc i : Fin (k + 1)) < Fin.last k := Fin.castSucc_lt_last i
  obtain ⟨w, hwS, hw⟩ := hypair (Fin.castSucc i) (Fin.last k) hlt
  exact (mem_twoS_iff236 S (z (Fin.castSucc i)) (z (Fin.last k))).mpr ⟨w, hwS, hw⟩

/-- **Snoc decomposition**: `G238 S (k+1)` as a double sum over
`y ∈ GT_k`, `a ∈ E_y`. -/
theorem G_succ_eq239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) :
    G238 S (k + 1)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
            ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ) := by
  classical
  have hGT : G238 S (k + 1)
      = ∑ z ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) z).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) z : ℕ) : ℝ) := rfl
  rw [hGT]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => (⟨Fin.init z, z (Fin.last k)⟩ :
      (Σ y : Fin k → ZMod N, ZMod N))) (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hinit, hlast⟩ := init_mem_GT239 S hz
    rw [Finset.mem_sigma]
    exact ⟨hinit, hlast⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    exact snoc_mem_GT239 S hp1 hp2
  · intro z _
    exact Fin.snoc_init_self z
  · intro p _
    obtain ⟨y, a⟩ := p
    simp only [Fin.init_snoc, Fin.snoc_last]
  · intro z _
    simp only [Fin.snoc_init_self]

/-- `∀y∈GT_k, |E_y| ≥ 1` (`y₀ ∈ E_y`). -/
theorem card_extSet38_pos_of_mem_GT239 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} {y : Fin k → ZMod N}
    (hy : y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k) (hk : 1 ≤ k) :
    0 < (Sub38ExtensionEnergy.extSet38 S k y).card := by
  obtain ⟨hyS, hypair⟩ := Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy
  refine Finset.card_pos.mpr ⟨y ⟨0, by omega⟩, ?_⟩
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  refine ⟨hyS _, fun j => ?_⟩
  by_cases hj : j = ⟨0, by omega⟩
  · rw [hj]
    exact (mem_twoS_iff236 S (y ⟨0, by omega⟩) (y ⟨0, by omega⟩)).mpr
      ⟨y ⟨0, by omega⟩, hyS _, rfl⟩
  · have hlt : (⟨0, by omega⟩ : Fin k) < j := by
      show (0 : ℕ) < j.val
      exact Nat.pos_of_ne_zero (fun hv => hj (Fin.ext hv))
    obtain ⟨w, hwS, hw⟩ := hypair _ j hlt
    exact (mem_twoS_iff236 S (y j) (y ⟨0, by omega⟩)).mpr
      ⟨w, hwS, by rw [add_comm]; exact hw⟩

/-- **Inner CS**: `pair(E_y)² ≤ |E_y|·Σ_{a∈E_y}|E_{snoc y a}|·pair(E_{snoc y a})`. -/
theorem inner_CS239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ)
    (y : Fin k → ZMod N) :
    ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
      ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
        * ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
            ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ) := by
  classical
  have hsumext : (∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
        ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ))
      = ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by
    have h := Sub38ExtensionEnergy.sum_extCount_snoc_cast_eq_pairEnergy38_extSet S k y
    have hterm : ∀ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
        ((midpointExtCount S (k + 1) (Fin.snoc y a) : ℕ) : ℝ)
          = ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) := by
      intro a _
      rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38]
    rwa [Finset.sum_congr rfl hterm] at h
  have hCS : (((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
        * ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
            ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) ^ 2
      ≥ ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2 := by
    have h := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214
      (Sub38ExtensionEnergy.extSet38 S k y)
      (fun a => ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) 1
    rw [hsumext] at h
    simp only [pow_one, show (1 + 1 : ℕ) = 2 from rfl] at h
    exact h
  have hterm : ∀ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
      ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) ^ 2
        ≤ ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ) := by
    intro a _
    have hle : ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ) := by
      exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S (k + 1)
        (Fin.snoc y a)
    calc ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) ^ 2
        = ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
          * ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) := by ring
      _ ≤ ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  exact le_trans hCS (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (Nat.cast_nonneg _))

/-- `G_{k+1} ≥ Σ_{y∈GT_k} pair(E_y)²/|E_y|` (div form of inner CS, summed). -/
theorem G_succ_ge_sum_pair_sq239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) (hk : 1 ≤ k) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
          / ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
      ≤ G238 S (k + 1) := by
  classical
  rw [G_succ_eq239 S k]
  apply Finset.sum_le_sum
  intro y hy
  have hEpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
    exact_mod_cast card_extSet38_pos_of_mem_GT239 S hy hk
  rw [div_le_iff₀ hEpos]
  have h := inner_CS239 S k y
  have heq : ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
      = ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2 := rfl
  calc ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
      ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
        * ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
            ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ) := h
    _ = (∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
            ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
              * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by ring

/-! ## §2. GT moments: `Σ|E|² ≥ G_k/|S|`, `Σ|E| ≤ |S|^{k-1}pair(S)`, Titu -/

/-- `Σ_{y∈GT_k}|E_y|² = Σ_{(a,b)∈S²} N_k(Tfin_{a,b})` (swap identity). -/
theorem sum_Esq_GT_eq239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2)
      = ∑ p ∈ S ×ˢ S,
          (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ) := by
  classical
  have hcard1 : ∀ y : Fin k → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
        = ∑ a ∈ S, (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) := by
    intro y
    have hfilter : S.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S k y)
        = Sub38ExtensionEnergy.extSet38 S k y := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h =>
        ⟨Sub38ExtensionEnergy.extSet38_subset S k y h, h⟩⟩
    calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
        = (((S.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S k y)).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ a ∈ S, (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
  have hinner : ∀ a ∈ S, ∀ b ∈ S,
      (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0)
        = (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ Tfin225 S a b)).card : ℝ) := by
    intro a haS b hbS
    have hset : (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
          (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S k y
            ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y)
        = (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ Tfin225 S a b) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hyGT, haE, hbE⟩
        have hyS : ∀ j, y j ∈ S :=
          (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hyGT).1
        rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at haE hbE
        refine ⟨hyGT, fun j => ?_⟩
        rw [mem_Tfin225]
        exact ⟨hyS j, by rw [add_comm]; exact haE.2 j, by rw [add_comm]; exact hbE.2 j⟩
      · rintro ⟨hyGT, hyT⟩
        have hyS : ∀ j, y j ∈ S :=
          (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hyGT).1
        refine ⟨hyGT, ?_, ?_⟩
        · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          exact ⟨haS, fun j => by
            rw [add_comm]
            exact ((mem_Tfin225 S a b (y j)).mp (hyT j)).2.1⟩
        · rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          exact ⟨hbS, fun j => by
            rw [add_comm]
            exact ((mem_Tfin225 S a b (y j)).mp (hyT j)).2.2⟩
    calc (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0)
        = (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S k y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y)).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          rfl
      _ = (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ Tfin225 S a b)).card : ℝ) := by rw [hset]
  calc (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [pow_two, hcard1 y, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases ha : a ∈ Sub38ExtensionEnergy.extSet38 S k y <;>
          by_cases hb : b ∈ Sub38ExtensionEnergy.extSet38 S k y <;> simp [ha, hb]
    _ = ∑ a ∈ S, ∑ b ∈ S,
          ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S k y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S k y) then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ p ∈ S ×ˢ S,
          (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ) := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hinner a ha b hb

/-- `|S|·Σ_{y∈GT_k}|E_y|² ≥ G_k` (odd `N` not needed). -/
theorem sum_Esq_GT_ge239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) (hk : 1 ≤ k) :
    G238 S k ≤ (S.card : ℝ)
      * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 := by
  classical
  have hNk : ∀ U : Finset (ZMod N),
      Erdos787Analytic.Sub231WeakFibre.Fmass231 S k U
        ≤ (S.card : ℝ)
          * (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ U)).card : ℝ) := by
    intro U
    unfold Erdos787Analytic.Sub231WeakFibre.Fmass231
    calc (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
            ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
        ≤ ∑ _y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U), (S.card : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S k y)
      _ = (S.card : ℝ)
            * (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                (fun y => ∀ j, y j ∈ U)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hswap := sum_Fmass_pairs_eq236 S k
  have hG : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Erdos787Analytic.Sub231WeakFibre.Fmass231 S k (Tfin225 S p.1 p.2))
      ≤ (S.card : ℝ)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => hNk _)
  have hsub : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
          (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ))
      ≤ ∑ p ∈ S ×ˢ S,
          (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  have hGeq : G238 S k
      = ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S k (Tfin225 S p.1 p.2) := by
    rw [sum_Fmass_pairs_eq236 S k]
    rfl
  rw [hGeq]
  calc (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S k (Tfin225 S p.1 p.2))
      ≤ (S.card : ℝ)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ) := hG
    _ ≤ (S.card : ℝ)
        * ∑ p ∈ S ×ˢ S,
            (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
              (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = (S.card : ℝ)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 := by
        rw [sum_Esq_GT_eq239 S k]

/-- `Σ_{y∈GT_k}|E_y| ≤ |S|^{k−1}·pair(S)` (odd `N`, `k≥1`). -/
theorem sum_E_GT_le239 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
      ≤ (S.card : ℝ) ^ (k - 1)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
  classical
  have hsub : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => S),
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy
      rw [Fintype.mem_piFinset]
      exact (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
    · intro _ _ _
      exact Nat.cast_nonneg _
  have hident : (∑ y ∈ Fintype.piFinset (fun _ : Fin k => S),
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
      = ∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ k := by
    rw [sum_card_pi_T235 S S k]
    apply Finset.sum_congr rfl
    intro a _
    have hfilt : S.filter (fun x => x + a ∈ Sub38ExtensionEnergy.twoS38 S)
        = Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a) := by
      rw [Efib223_eq_filter]
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h; rw [add_comm]; exact h
      · intro h; rw [add_comm]; exact h
    rw [hfilt]
  have hterm : ∀ a ∈ S,
      ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ k
        ≤ (S.card : ℝ) ^ (k - 1)
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) := by
    intro a _
    have hle : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)
        ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S 1 _)
    calc ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ k
        = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ (k - 1)
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) := by
          nth_rewrite 1 [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
      _ ≤ (S.card : ℝ) ^ (k - 1)
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hle (k - 1)) (Nat.cast_nonneg _)
  have htotal : (∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ))
      = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [pair_eq_midRep237 hNodd S]
    exact sum_card_Efib_eq_midRep223 hNodd S
  calc (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
      ≤ ∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) ^ k := by
        rw [← hident]; exact hsub
    _ ≤ ∑ a ∈ S, (S.card : ℝ) ^ (k - 1)
          * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) ^ (k - 1)
          * ∑ a ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = (S.card : ℝ) ^ (k - 1)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
        rw [htotal]

/-- **Titu multiplied**: `(Σ_{GT}pair)² ≤ (Σ_{GT}|E|)(Σ_{GT}pair²/|E|)`. -/
theorem Titu_GT239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) (hk : 1 ≤ k) :
    ((∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ))) ^ 2
      ≤ (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
              / ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
  classical
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    (goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
    (fun y => Real.sqrt ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
    (fun y => ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
      / Real.sqrt ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
  have h1eq : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        Real.sqrt ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
          * (((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
            / Real.sqrt ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)))
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro y hy
    have hEpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
      exact_mod_cast card_extSet38_pos_of_mem_GT239 S hy hk
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hEpos).ne']
  have h2eq : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        (Real.sqrt ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)) ^ 2)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro y _
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have h3eq : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        (((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
          / Real.sqrt ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)) ^ 2)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
            / ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rwa [h1eq, h2eq, h3eq] at hCS

/-- **Assembled square bound**: `G_k² ≤ pair(S)·|S|^{k+1}·G_{k+1}` (odd `N`). -/
theorem G_sq_le239 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) (hSpos : 0 < S.card)
    (k : ℕ) (hk : 1 ≤ k) :
    (G238 S k) ^ 2
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ (k + 3) * G238 S (k + 1) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hGnn : (0 : ℝ) ≤ G238 S k := by
    unfold G238
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hpairnn : (0 : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hEsq := sum_Esq_GT_ge239 S k hk
  have hpairge : (S.card : ℝ)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
      ≥ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    have hle : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by
      exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S k y
    have hleS : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S k y)
    calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2
        = ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
          * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by ring
      _ ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hleS (Nat.cast_nonneg _)
      _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hle hsposR.le
      _ = (S.card : ℝ) * ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by ring
  have hGpair : G238 S k
      ≤ (S.card : ℝ) ^ 2
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by
    calc G238 S k
        ≤ (S.card : ℝ)
          * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
              ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 := hEsq
      _ ≤ (S.card : ℝ) * ((S.card : ℝ)
          * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
              ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpairge hsposR.le
      _ = (S.card : ℝ) ^ 2
          * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
              ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by ring
  have hTitu := Titu_GT239 S k hk
  have hEle := sum_E_GT_le239 hNodd S k hk
  have hGsucc := G_succ_ge_sum_pair_sq239 S k hk
  have hGsq : (G238 S k) ^ 2
      ≤ ((S.card : ℝ) ^ 2
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hGnn hGpair 2
  have heq : ((S.card : ℝ) ^ 2
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)) ^ 2
      = (S.card : ℝ) ^ 4
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  calc (G238 S k) ^ 2
      ≤ (S.card : ℝ) ^ 4
        * (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)) ^ 2 :=
        le_trans hGsq (le_of_eq heq)
    _ ≤ (S.card : ℝ) ^ 4
        * ((∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
          * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
              ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) ^ 2
                / ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hTitu (by positivity)
    _ ≤ (S.card : ℝ) ^ 4
        * (((S.card : ℝ) ^ (k - 1)
            * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ))
          * G238 S (k + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hEle hGsucc
            (Finset.sum_nonneg (fun _ _ => by positivity))
            (le_trans (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hEle))
          (by positivity)
    _ = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ (k + 3) * G238 S (k + 1) := by
        have hpowabs : (S.card : ℝ) ^ 4 * (S.card : ℝ) ^ (k - 1)
            = (S.card : ℝ) ^ (k + 3) := by
          have hexp : (4 : ℕ) + (k - 1) = k + 3 := by omega
          rw [← pow_add, hexp]
        rw [← hpowabs]
        ring

/-! ## §3. RatioStep239 (exact remaining), cum238 reductions, assembly -/

/-- **RatioStep239** (exact remaining per-step inequality):
`B·G_k ≤ |S|·Σ_{y∈GT_k}Σ_{a∈E_y}|E_{snoc y a}|·pair(E_{snoc y a})`.
Via `G_succ_eq239` this is `B·G_k ≤ |S|·G_{k+1}` (cum238
per-step, Sub238 form). True in all numerics (subgroup tight). -/
def RatioStep239 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (B : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < kf →
    B * G238 S k
      ≤ (S.card : ℝ)
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
              ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
                * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ)

-- (HF235 from RatioStep239 at levels <kf alone is insufficient for
-- Sub238 HF235_of_ratio238, whose per-step hypothesis quantifies over
-- all k≥1; the all-levels form is HF235_of_RatioStep_all239 below.)

/-- **HF235 from RatioStep239 at all levels** (the form consumed
by Sub238 `HF235_of_ratio238`, which needs every `k ≥ 1`). -/
theorem HF235_of_RatioStep_all239 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {B : ℝ} (hBnn : 0 ≤ B)
    (hB : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ B)
    (hRatio : ∀ k : ℕ, 1 ≤ k →
      B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1)) :
    HF235 (kf := kf) S :=
  HF235_of_ratio238 hNodd S hBnn hB hRatio

/-- **cum238 per-step from RatioStep239** (all levels form). -/
theorem cum238_step_of_RatioStep239 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) {B : ℝ}
    (hRatio : ∀ k : ℕ, 1 ≤ k →
      B * G238 S k
        ≤ (S.card : ℝ)
          * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
              ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
                ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
                  * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y a) : ℕ) : ℝ))
    (k : ℕ) (hk : 1 ≤ k) :
    B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1) := by
  rw [G_succ_eq239 S k]
  exact hRatio k hk

/-- **cum238 per-step from a `G_k` lower bound** (sufficient,
via `G_sq_le239`; hypothesis `B·pair·|S|^{k+2} ≤ G_k` is FALSE
on interval models — Titu loss documented in header). -/
theorem cum238_step_of_Glower239 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (hSpos : 0 < S.card) {B : ℝ}
    (hG : ∀ k : ℕ, 1 ≤ k →
      B * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * (S.card : ℝ) ^ (k + 2) ≤ G238 S k)
    (k : ℕ) (hk : 1 ≤ k) :
    B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hpairpos : (0 : ℝ)
      < ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    rw [pair_eq_midRep237 hNodd S]
    have hmid := midRep_eq223 hNodd hSpos
    have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
      Sub57FinalAssembly.tau1Canon_pos hSpos
    rw [hmid]
    positivity
  have hGnn : (0 : ℝ) ≤ G238 S k := by
    unfold G238
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsq := G_sq_le239 hNodd S hSpos k hk
  have hmul : B * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ (k + 2) * G238 S k
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ (k + 3) * G238 S (k + 1) := by
    calc B * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * (S.card : ℝ) ^ (k + 2) * G238 S k
        ≤ G238 S k * G238 S k :=
          mul_le_mul_of_nonneg_right (hG k hk) hGnn
      _ = (G238 S k) ^ 2 := by ring
      _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * (S.card : ℝ) ^ (k + 3) * G238 S (k + 1) := hsq
  have hcancel : B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1) := by
    have hc : (0 : ℝ) < ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ (k + 1) :=
      mul_pos hpairpos (pow_pos hsposR _)
    have key : B * (S.card : ℝ) * G238 S k ≤ G238 S (k + 1) * (S.card : ℝ) ^ 2 := by
      have e1 : B * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
            * (S.card : ℝ) ^ (k + 2) * G238 S k
          = (B * (S.card : ℝ) * G238 S k)
            * (((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
              * (S.card : ℝ) ^ (k + 1)) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
        ring
      have e2 : ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
            * (S.card : ℝ) ^ (k + 3) * G238 S (k + 1)
          = (G238 S (k + 1) * (S.card : ℝ) ^ 2)
            * (((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
              * (S.card : ℝ) ^ (k + 1)) := by
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
        ring
      rw [e1, e2] at hmul
      exact le_of_mul_le_mul_right hmul hc
    have hle1 : (B * G238 S k) * (S.card : ℝ)
        ≤ ((S.card : ℝ) * G238 S (k + 1)) * (S.card : ℝ) := by
      calc (B * G238 S k) * (S.card : ℝ) = B * (S.card : ℝ) * G238 S k := by ring
        _ ≤ G238 S (k + 1) * (S.card : ℝ) ^ 2 := key
        _ = ((S.card : ℝ) * G238 S (k + 1)) * (S.card : ℝ) := by
            rw [pow_two]
            ring
    exact le_of_mul_le_mul_right hle1 hsposR
  exact hcancel

/-- **Produced assembly**: `KMInput230 C` + `HF235` (from
RatioStep239 at all levels future) + Sub237 Scale236 discharge
(`hBig237`) + Sub237 level-1 hybrid ⇒ `AvgPairWeak231`. -/
theorem avgPairWeak239_produced_of_RatioStep {C : ℝ} (hC : 0 < C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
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
            (((Tfin225 (X''.image f) p.1 p.2).card : ℝ)) ^ 2)
    (hRatio : ∀ k : ℕ, 1 ≤ k →
      ((X''.image f).card : ℝ) ^ 2 * G238 (X''.image f) k
        ≤ ((X''.image f).card : ℝ)
          * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred (X''.image f)) k,
              ∑ a ∈ Sub38ExtensionEnergy.extSet38 (X''.image f) k y,
                ((Sub38ExtensionEnergy.extSet38 (X''.image f) (k + 1)
                    (Fin.snoc y a)).card : ℝ)
                  * ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) (k + 1)
                      (Fin.snoc y a) : ℕ) : ℝ)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hB : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)
        ≤ ((X''.image f).card : ℝ) ^ 2 := by
    intro p _
    refine le_trans (midRep_le_sq236 hNodd _) ?_
    have hle : ((Tfin225 (X''.image f) p.1 p.2).card : ℝ) ≤ ((X''.image f).card : ℝ) := by
      have hsub : Tfin225 (X''.image f) p.1 p.2 ⊆ X''.image f :=
        fun x hx => ((mem_Tfin225 (X''.image f) p.1 p.2 x).mp hx).1
      exact_mod_cast Finset.card_le_card hsub
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  have hF : HF235 (kf := kf) (X''.image f) :=
    HF235_of_RatioStep_all239 hNodd (X''.image f) (by positivity) hB
      (cum238_step_of_RatioStep239 (X''.image f) hRatio)
  have hScale : Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C :=
    Scale236_produced_of_big237 hC hkfBig hprod hBig
  intro r hr1 hrkf
  by_cases hr1eq : r = 1
  · subst hr1eq
    exact avgPairWeak_level1_produced237 hC hKM hkfBig hprod
  · have hr2 : 2 ≤ r := by omega
    exact avgPairWeak_level_of_HF_HNum235 hKM hSpos hτpos hKpos r hr1
      (hF r hr1 hrkf)
      (HNum235_of_scale236 hC.le hSpos hScale r hr2 hrkf)

/-! ## §A. Eventual budget for `Λ' = B + 3C·B¹² + 2` -/

/-- **Eventual budgets (Λ′ form)**: for every `C > 0` there is
`kf0` such that for all `kf ≥ kf0`:
`C·(B + 3C·B¹² + 2)¹² ≤ kf` and `C·B¹² ≤ kf` (`B = B237 kf`).
Proof: `(log x)¹⁴⁴/x → 0`, adapting Sub237
`exists_kf0_scale237` with `B + 3C·B¹² + 2 ≤ (3C+2)(2000·log x)¹²`
for `log x ≥ 3`. -/
theorem exists_kf0_scale240 {C : ℝ} (hC : 0 < C) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      C * (B237 kf + 3 * C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ)
      ∧ C * (B237 kf) ^ 12 ≤ (kf : ℝ) := by
  classical
  set K0 : ℝ := C * (3 * C + 2) ^ 12 * (2000 : ℝ) ^ 144 with hK0def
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
  set Λ₁ : ℝ := B237 kf + 3 * C * (B237 kf) ^ 12 + 2 with hΛdef
  have hΛnn : 0 ≤ Λ₁ := by
    rw [hΛdef]
    have hnn : (0 : ℝ) ≤ (3 * C) * (B237 kf) ^ 12 :=
      mul_nonneg (by linarith [hC]) (pow_nonneg hBnn 12)
    linarith [hBnn, hnn]
  have h2000ge1 : (1 : ℝ) ≤ 2000 * Real.log (kf : ℝ) := by linarith [hlog3]
  have hbase12 : (2000 : ℝ) * Real.log (kf : ℝ) ≤ (2000 * Real.log (kf : ℝ)) ^ 12 := by
    calc (2000 : ℝ) * Real.log (kf : ℝ) = (2000 * Real.log (kf : ℝ)) ^ 1 := by rw [pow_one]
      _ ≤ (2000 * Real.log (kf : ℝ)) ^ 12 :=
          pow_le_pow_right₀ h2000ge1 (by norm_num)
  have h2le12 : (2 : ℝ) ≤ (2000 * Real.log (kf : ℝ)) ^ 12 :=
    le_trans (by linarith [hlog3]) hbase12
  have hCB : (3 * C) * (B237 kf) ^ 12 ≤ (3 * C) * (2000 * Real.log (kf : ℝ)) ^ 12 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBle 12) (by linarith [hC])
  have hΛle : Λ₁ ≤ (3 * C + 2) * (2000 * Real.log (kf : ℝ)) ^ 12 := by
    rw [hΛdef]
    have hterm1 : B237 kf ≤ (2000 * Real.log (kf : ℝ)) ^ 12 :=
      le_trans hBle hbase12
    have h3CB : 3 * C * (B237 kf) ^ 12 = (3 * C) * (B237 kf) ^ 12 := by ring
    rw [h3CB]
    linarith [hterm1, hCB, h2le12]
  have hΛpow : Λ₁ ^ 12 ≤ (3 * C + 2) ^ 12 * (2000 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 144 := by
    calc Λ₁ ^ 12 ≤ ((3 * C + 2) * (2000 * Real.log (kf : ℝ)) ^ 12) ^ 12 :=
          pow_le_pow_left₀ hΛnn hΛle 12
      _ = (3 * C + 2) ^ 12 * (2000 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 144 := by ring
  have hLlt : (Real.log (kf : ℝ)) ^ 144 < ε * (kf : ℝ) :=
    (div_lt_iff₀ hkposR).mp hratio
  have hmain : C * Λ₁ ^ 12 < (kf : ℝ) := by
    calc C * Λ₁ ^ 12 ≤ K0 * (Real.log (kf : ℝ)) ^ 144 := by
          rw [hK0def]
          calc C * Λ₁ ^ 12
              ≤ C * ((3 * C + 2) ^ 12 * (2000 : ℝ) ^ 144 * (Real.log (kf : ℝ)) ^ 144) :=
                mul_le_mul_of_nonneg_left hΛpow hC.le
            _ = (C * (3 * C + 2) ^ 12 * (2000 : ℝ) ^ 144) * (Real.log (kf : ℝ)) ^ 144 := by ring
      _ < K0 * (ε * (kf : ℝ)) := mul_lt_mul_of_pos_left hLlt hK0pos
      _ = (kf : ℝ) := by
          rw [hεdef]
          have hK0ne : K0 ≠ 0 := hK0pos.ne'
          field_simp
  have hBΛ : B237 kf ≤ Λ₁ := by
    rw [hΛdef]
    have hnn : (0 : ℝ) ≤ (3 * C) * (B237 kf) ^ 12 :=
      mul_nonneg (by linarith [hC]) (pow_nonneg hBnn 12)
    linarith [hnn]
  refine ⟨hmain.le, ?_⟩
  calc C * (B237 kf) ^ 12 ≤ C * Λ₁ ^ 12 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBΛ 12) hC.le
    _ ≤ (kf : ℝ) := hmain.le

/-! ## §B. Log bound at threshold `t0' = |S|L³/2` -/

/-- `log(2N/x) ≤ B + 3C·B¹² + 2` for `x ≥ |S|·exp(−C·B¹²)³/2`
(density floor; cf. Sub237 `log_two_div_le237` at `L¹`). -/
theorem log_two_div_le240 {C : ℝ} (hCnn : 0 ≤ C)
    {kf N : ℕ} [NeZero N] (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    {x : ℝ} (hxpos : 0 < x)
    (hxge : (S.card : ℝ) * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3 / 2 ≤ x) :
    Real.log (2 * (N : ℝ) / x) ≤ B237 kf + 3 * C * (B237 kf) ^ 12 + 2 := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hLpos : (0 : ℝ) < Real.exp (-(C * (B237 kf) ^ 12)) := Real.exp_pos _
  have hhalfpos : (0 : ℝ) < (S.card : ℝ) * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3 / 2 :=
    div_pos (mul_pos hsposR (pow_pos hLpos 3)) (by norm_num)
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hle1 : 2 * (N : ℝ) / x
      ≤ 2 * (N : ℝ) / ((S.card : ℝ) * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3 / 2) :=
    div_le_div_of_nonneg_left (by linarith [hNposR]) hhalfpos hxge
  have heq1 : 2 * (N : ℝ) / ((S.card : ℝ) * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3 / 2)
      = (4 * (N : ℝ) / (S.card : ℝ)) / (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3 := by
    field_simp
    ring
  have hlogle : Real.log (2 * (N : ℝ) / x)
      ≤ Real.log ((4 * (N : ℝ) / (S.card : ℝ)) / (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3) :=
    Real.log_le_log (div_pos (by linarith [hNposR]) hxpos) (le_trans hle1 (le_of_eq heq1))
  have hlogsplit : Real.log ((4 * (N : ℝ) / (S.card : ℝ))
        / (Real.exp (-(C * (B237 kf) ^ 12))) ^ 3)
      = Real.log (4 * (N : ℝ) / (S.card : ℝ)) + 3 * C * (B237 kf) ^ 12 := by
    rw [Real.log_div (div_pos (by linarith [hNposR]) hsposR).ne'
        (pow_pos (Real.exp_pos _) 3).ne', Real.log_pow, Real.log_exp]
    push_cast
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

/-! ## §C. Valid chain pieces for the proposed route (and where it loses) -/

/-- `Σ_{GT_k} pair ≥ (Σ_{GT_k}|E|²)/|S|` (termwise `pair ≥ |E| ≥ |E|²/|S|`). -/
theorem sum_pair_GT_ge_Esq_div240 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (k : ℕ) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2) / (S.card : ℝ)
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y _
  have hleS : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S k y)
  have hlepair : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := by
    exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S k y
  calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 / (S.card : ℝ)
      ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
        rw [div_le_iff₀ hsposR]
        calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2
            = ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
              * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by ring
          _ ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_left hleS (Nat.cast_nonneg _)
    _ ≤ ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ) := hlepair

/-- `Σ_{y∈S^k}|E_y|² ≤ pair(S)·|S|^k` (odd `N`, `k≥1`):
`|I|^k ≤ |S|^{k-1}|I|`, `Σ_{s,t}|I| = Σ_u|E_u|² ≤ |S|·pair(S)`. -/
theorem sum_sq_pi_le240 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (k : ℕ) (hk : 1 ≤ k) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => S),
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ k := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hterm : ∀ s ∈ S, ∀ t ∈ S,
      (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
        ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ k
        ≤ (S.card : ℝ) ^ (k - 1)
          * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
    intro s _ t _
    have hsub : (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
        ∩ (Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)) ⊆ S :=
      Finset.inter_subset_left.trans (Sub38ExtensionEnergy.extSet38_subset S 1 _)
    have hle : (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
        ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ)
        ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    calc (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
          ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ k
        = (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ (k - 1)
          * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) := by
          nth_rewrite 1 [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
      _ ≤ (S.card : ℝ) ^ (k - 1)
          * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hle (k - 1)) (Nat.cast_nonneg _)
  have hsumE2 : (∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2)
      ≤ (S.card : ℝ)
        * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
    have htot : (∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ))
        = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
      rw [pair_eq_midRep237 hNodd S]
      exact sum_card_Efib_eq_midRep223 hNodd S
    calc (∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2)
        ≤ ∑ u ∈ S, (S.card : ℝ)
            * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro u _
          have hle : ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ)
              ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S 1 _)
          calc ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2
              = ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ)
                * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) := by ring
            _ ≤ ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ)
                * (S.card : ℝ) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
            _ = (S.card : ℝ)
                * ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) := by ring
      _ = (S.card : ℝ) * ∑ u ∈ S,
            ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) := by
          rw [Finset.mul_sum]
      _ = (S.card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) := by
          rw [htot]
  calc (∑ y ∈ Fintype.piFinset (fun _ : Fin k => S),
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2)
      = ∑ s ∈ S, ∑ t ∈ S,
          (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) ^ k :=
        Erdos787Analytic.Sub227ProducedScale.sum_sq_pi227 S k
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, (S.card : ℝ) ^ (k - 1)
          * (((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => s))
            ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => t)).card : ℝ) :=
        Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun t ht => hterm s hs t ht))
    _ = (S.card : ℝ) ^ (k - 1)
          * ∑ u ∈ S, ((Sub38ExtensionEnergy.extSet38 S 1 (fun _ => u)).card : ℝ) ^ 2 := by
          rw [← Erdos787Analytic.Sub227ProducedScale.sum_inter227 S, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
    _ ≤ (S.card : ℝ) ^ (k - 1)
          * ((S.card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumE2 (pow_nonneg hsposR.le _)
    _ = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * (S.card : ℝ) ^ k := by
          have hpow : (S.card : ℝ) ^ k = (S.card : ℝ) ^ (k - 1) * (S.card : ℝ) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega]
            rw [pow_succ]
          rw [hpow]
          ring

/-- **CS denominator bound**: `(Σ_{GT_k}|E|)² ≤ pair(S)·|S|^{2k}`
(odd `N`, `k≥1`; CS over `GT_k`, `#GT_k ≤ |S|^k`, previous lemma). -/
theorem sum_E_GT_sq_le240 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (k : ℕ) (hk : 1 ≤ k) :
    ((∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))) ^ 2
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ (2 * k) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    (goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
    (fun _ => (1 : ℝ))
    (fun y => ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
  have h1eq : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k, (1 : ℝ) ^ 2)
      = ((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).card : ℝ) := by
    simp
  have hsub : goodTuples (Sub31ZModConfig.midpointGoodPred S) k
      ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
  have hcardGT : ((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).card : ℝ)
      ≤ (S.card : ℝ) ^ k := by
    have h1 : (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).card
        ≤ (Fintype.piFinset (fun _ : Fin k => S)).card :=
      Finset.card_le_card hsub
    have h2 : (Fintype.piFinset (fun _ : Fin k => S)).card = S.card ^ k := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : (((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).card : ℕ) : ℝ)
        ≤ ((S.card ^ k : ℕ) : ℝ) := by exact_mod_cast (le_trans h1 (le_of_eq h2))
    push_cast at h3
    exact h3
  have hEsqGT : (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2)
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
        * (S.card : ℝ) ^ k :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)) (sum_sq_pi_le240 hNodd S hSpos k hk)
  have hmain : ((∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))) ^ 2
      ≤ (S.card : ℝ) ^ k
        * (((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * (S.card : ℝ) ^ k) := by
    have hmul := hCS
    simp only [one_mul] at hmul
    rw [h1eq] at hmul
    exact le_trans hmul (mul_le_mul hcardGT hEsqGT
      (Finset.sum_nonneg (fun _ _ => by positivity))
      (pow_nonneg hsposR.le _))
  calc ((∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))) ^ 2
      ≤ (S.card : ℝ) ^ k
          * (((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
            * (S.card : ℝ) ^ k) := hmain
    _ = ((Sub38ExtensionEnergy.pairEnergy38 S 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * (S.card : ℝ) ^ (2 * k) := by
          rw [show 2 * k = k + k by omega, pow_add]
          ring

/-- `G_k ≤ |S|²·Σ_{GT_k}|E|` (termwise `pair(E) ≤ |E|² ≤ |S|·|E|`). -/
theorem G238_le240 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) :
    G238 S k
      ≤ (S.card : ℝ) ^ 2
        * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
            ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
  classical
  unfold G238
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hleS : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S k y)
  have hpairle : ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
      ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 := by
    have h := Sub38ExtensionEnergy.pairEnergy38_le_sq S k y
    have h' : ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
        ≤ (((Sub38ExtensionEnergy.extSet38 S k y).card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have h2 : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2
      ≤ (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hleS (Nat.cast_nonneg _)
  calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
        * ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
      ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
          * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hpairle (Nat.cast_nonneg _)
    _ ≤ ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
          * ((S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ (S.card : ℝ) ^ 2 * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by
        have h3 : (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2
            ≤ (S.card : ℝ)
              * ((S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
              * ((S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ))
            = (S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ^ 2 := by ring
          _ ≤ (S.card : ℝ)
              * ((S.card : ℝ) * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)) := h3
          _ = (S.card : ℝ) ^ 2 * ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := by ring

/-! ## §D. KM-free level-0 bound via Sub244 (`L_hp1`, modulo `TraceAlt242`) -/

/-- **Produced pair bound modulo `TraceAlt242` only** (wrapper of
Sub244 `pair0_ge_hp1_244`): `|S|²/(8·exp(363kf)) ≤ pair(S)`, i.e.
`L_hp1 = 1/(8·exp(363kf))` replaces `L_KM = exp(-C230·B^12)`.
No `KMInput230`, no `C230`; `kf` absolute (produced gives `2^88≤kf`). -/
theorem pair0_ge_hp1_240
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 0 (0 : Fin 0 → ZMod N) : ℕ) : ℝ) :=
  Erdos787Analytic.Sub244KMAudit.pair0_ge_hp1_244 hTrace hprod

/-- **Produced Jensen sum with `L_hp1`** (wrapper of Sub244
`sum_sq_pi_ge_hp1_244`): `|S|^{r+2}·L_hp1^{2r} ≤ Σ_{S^r}|E|²`, `r≥1`,
modulo `TraceAlt242` only. This is the level-0 input the steering
proposes for the Titu/Jensen chain; the chain still loses in the
inner-CS step (header addendum, subgroup exact `1/|S|`). -/
theorem sum_sq_pi_ge_hp1_240
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (r : ℕ) (hr : 1 ≤ r) :
    ((X''.image f).card : ℝ) ^ (r + 2)
        * (1 / (8 * Real.exp (363 * (kf : ℝ)))) ^ (2 * r)
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin r => (X''.image f)),
          ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ) ^ 2 :=
  Erdos787Analytic.Sub244KMAudit.sum_sq_pi_ge_hp1_244 hTrace hprod r hr

/-- **HF235 at produced tuples from RatioStep239, modulo
`TraceAlt242` only** (`B=|S|²`, all levels `k≥1`; no `KMInput230`,
no `C230`, `kf≥2` absolute from the produced tuple). The
`TraceAlt242` hypothesis supplies the KM-free `L_hp1` level-0 bound
above; the RatioStep⇒HF235 reduction itself (Sub238) needs no
level-0 bound. RatioStep239 at produced `S` is **not** proved here:
the `Σ pair²/|E|` Titu/Jensen chain with `L_hp1` loses `~avg|E_y|`
in the inner-CS step (subgroup exact ratio `1/|S|`), flagged in the
header addendum. -/
theorem HF235_produced_of_TraceAlt_Ratio240
    (hTrace : Erdos787Analytic.Sub242InitFirst.TraceAlt242)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hRatio : ∀ k : ℕ, 1 ≤ k →
      ((X''.image f).card : ℝ) ^ 2 * G238 (X''.image f) k
        ≤ ((X''.image f).card : ℝ) * G238 (X''.image f) (k + 1)) :
    HF235 (kf := kf) (X''.image f) := by
  classical
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hB : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
      Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2)
        ≤ ((X''.image f).card : ℝ) ^ 2 := by
    intro p _
    refine le_trans (midRep_le_sq236 hNodd _) ?_
    have hle : ((Tfin225 (X''.image f) p.1 p.2).card : ℝ) ≤ ((X''.image f).card : ℝ) := by
      have hsub : Tfin225 (X''.image f) p.1 p.2 ⊆ X''.image f :=
        fun x hx => ((mem_Tfin225 (X''.image f) p.1 p.2 x).mp hx).1
      exact_mod_cast Finset.card_le_card hsub
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  have _hpair := pair0_ge_hp1_240 hTrace hprod
  exact HF235_of_RatioStep_all239 hNodd (X''.image f) (by positivity) hB hRatio

end Erdos787Analytic.Sub240RatioStep

#print axioms Erdos787Analytic.Sub240RatioStep.snoc_mem_GT239
#print axioms Erdos787Analytic.Sub240RatioStep.G_succ_eq239
#print axioms Erdos787Analytic.Sub240RatioStep.inner_CS239
#print axioms Erdos787Analytic.Sub240RatioStep.G_succ_ge_sum_pair_sq239
#print axioms Erdos787Analytic.Sub240RatioStep.sum_Esq_GT_eq239
#print axioms Erdos787Analytic.Sub240RatioStep.sum_Esq_GT_ge239
#print axioms Erdos787Analytic.Sub240RatioStep.sum_E_GT_le239
#print axioms Erdos787Analytic.Sub240RatioStep.Titu_GT239
#print axioms Erdos787Analytic.Sub240RatioStep.G_sq_le239
#print axioms Erdos787Analytic.Sub240RatioStep.cum238_step_of_RatioStep239
#print axioms Erdos787Analytic.Sub240RatioStep.cum238_step_of_Glower239
#print axioms Erdos787Analytic.Sub240RatioStep.avgPairWeak239_produced_of_RatioStep
#print axioms Erdos787Analytic.Sub240RatioStep.exists_kf0_scale240
#print axioms Erdos787Analytic.Sub240RatioStep.log_two_div_le240
#print axioms Erdos787Analytic.Sub240RatioStep.sum_pair_GT_ge_Esq_div240
#print axioms Erdos787Analytic.Sub240RatioStep.sum_sq_pi_le240
#print axioms Erdos787Analytic.Sub240RatioStep.sum_E_GT_sq_le240
#print axioms Erdos787Analytic.Sub240RatioStep.G238_le240
#print axioms Erdos787Analytic.Sub240RatioStep.pair0_ge_hp1_240
#print axioms Erdos787Analytic.Sub240RatioStep.sum_sq_pi_ge_hp1_240
#print axioms Erdos787Analytic.Sub240RatioStep.HF235_produced_of_TraceAlt_Ratio240