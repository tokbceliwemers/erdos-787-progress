import Erdos787Analytic.Sub238HF235
import Erdos787Analytic.Sub237HFNum
import Erdos787Analytic.Sub235CliqueKM
import Erdos787Analytic.Sub231WeakFibre
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub239: cum238 per-step ratio — snoc decomposition, CS/Titu chain, exact remaining RatioStep

Scratch only: `C:\Temp\opencode\sub239_cumratio.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub239_cumratio.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub238HF235 (G238/cum238/HF235_of_ratio238 verbatim),
Sub237HFNum, Sub235CliqueKM, Sub231WeakFibre, Sub230KMHp1,
Sub214OffDiag (oleans present). Numerics: `sub239_numeric.py`.

## Verdict

**cum238 is not proved unconditionally; it is reduced to the
exact remaining per-step inequality `RatioStep239`** (§3), with
the full snoc/CS/Titu chain formalised in §1–§2 and a
sufficient-but-false `G_k` lower-bound form documented
(`cum238_of_Glower239`, §3 — its hypothesis is false on
interval models: Titu loses `~|S|·2^k`). The sharp step is
`Σ_{y∈GT_k}pair(E_y)²/|E_y| ≥ B·G_k/|S|` (equivalently, via the
snoc equality of §1, the inner-sum bound `RatioStep239`):
numerics (`sub239_numeric.py`, exact mask-DP):
cum238 margins interval `3.994` (const), subgroup `1` (tight),
two-intervals `3.6`, random60 `2.55→4.41`, random80 `7.6→12.3`;
CS loss `G_{k+1}/Σ_{GT}pair²/|E| ≤ 1.69→1.04`, Titu loss
`G_{k+1}/Titu ≤ 1.75→1.06` — both near-tight, so a proof must
keep the `pair²/|E|` sum sharp (Fourier main term), not Titu.

Proved here:
* §1 (`G_succ_eq239`): `G238 S (k+1) = Σ_{y∈GT_k}Σ_{a∈E_y}
  |E_{snoc y a}|·pair(E_{snoc y a})` (snoc bijection
  `GT_{k+1} ≃ Σ_{y∈GT_k}E_y`; no bad-extension term needed —
  every snoc of a GT tuple by `a∈E_y` is again GT).
* §1 (`inner_CS239`): `pair(E_y)² ≤ |E_y|·Σ_{a∈E_y}
  |E_{snoc y a}|·pair(E_{snoc y a})` (CS via Sub214
  `pow_sum_le_card_pow_mul_sum_pow214` at `m=1`, diagonal
  `pair≥|E|`, and `Σ_{a∈E_y}|E_{snoc y a}| = pair(E_y)` via
  `sum_extCount_snoc_cast_eq_pairEnergy38_extSet`).
* §2 (`sum_Esq_GT_ge239`, `sum_E_GT_le239`, Titu):
  `|S|·Σ_{GT_k}|E|² ≥ G_k` (swap identity
  `Σ_{GT}|E|² = Σ_{(a,b)∈S²}N_k(Tfin_{a,b}) ≥ Σ_{pairs}N_k
  ≥ (1/|S|)Σ_{pairs}F_k = G_k/|S|`);
  `Σ_{GT_k}|E| ≤ |S|^{k−1}·pair(S)` (odd `N`, via Sub235
  `sum_card_pi_T235`); Titu `(Σ_{GT}pair)² ≤
  (Σ_{GT}|E|)(Σ_{GT}pair²/|E|)` (sqrt-CS). Assembled:
  `G_k² ≤ pair(S)·|S|^{k+1}·G_{k+1}` (`G_sq_le239`).
* §3: `RatioStep239` def + `cum238_of_RatioStep239` ⇒ per-step
  cum238 ⇒ `HF235` (Sub238 `HF235_of_ratio238`, imported);
  `cum238_of_Glower239` (sufficient `G_k` lower bound form,
  flagged false on interval models — Titu loss documented);
  produced assembly `avgPairWeak239_produced_of_RatioStep`
  (KM + HF235-from-RatioStep + Sub237 Scale236 discharge via
  `Scale236_produced_of_big237` modulo `hBig237` + Sub237
  level-1 hybrid for `r=1`) ⇒ `AvgPairWeak231` at produced
  tuples, levels `1≤r<kf`, modulo `KMInput230` (verbatim,
  Sub229 scope), `RatioStep239`, and `hBig237`.
  Budgets/existence of `kf0(C230)`: Sub237
  `exists_kf0_scale237` (imported).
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

namespace Erdos787Analytic.Sub239CumRatio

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

end Erdos787Analytic.Sub239CumRatio

#print axioms Erdos787Analytic.Sub239CumRatio.snoc_mem_GT239
#print axioms Erdos787Analytic.Sub239CumRatio.G_succ_eq239
#print axioms Erdos787Analytic.Sub239CumRatio.inner_CS239
#print axioms Erdos787Analytic.Sub239CumRatio.G_succ_ge_sum_pair_sq239
#print axioms Erdos787Analytic.Sub239CumRatio.sum_Esq_GT_eq239
#print axioms Erdos787Analytic.Sub239CumRatio.sum_Esq_GT_ge239
#print axioms Erdos787Analytic.Sub239CumRatio.sum_E_GT_le239
#print axioms Erdos787Analytic.Sub239CumRatio.Titu_GT239
#print axioms Erdos787Analytic.Sub239CumRatio.G_sq_le239
#print axioms Erdos787Analytic.Sub239CumRatio.cum238_step_of_RatioStep239
#print axioms Erdos787Analytic.Sub239CumRatio.cum238_step_of_Glower239
#print axioms Erdos787Analytic.Sub239CumRatio.avgPairWeak239_produced_of_RatioStep