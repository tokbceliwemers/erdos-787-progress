import Erdos787Analytic.Sub486Fibre
import Erdos787Analytic.Sub247Pairstep
import Erdos787Analytic.Sub416WeightedCheck
import Erdos787Analytic.Sub412KMFinal

/-!
# Sub483: WeightedAt via the old HF235 route — audit, `le265` port of the
level lemma, conditional chain modulo `GapFibre247`/`FirstMoment247`/`HNum1`,
disc-on-fibres from KM, and the `G_sq_le239` budget obstruction

Scratch only: `C:\Temp\opencode\sub483_weighted.lean` (+ `.md` report).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub483_weighted.lean` (retry once on olean
errors). No `sorry` / `native_decide`. Namespace
`Erdos787Analytic.Sub490Weighted`.

## Headline verdicts (details in the `.md`)

1. **KM audit:** the literal `KMInput230 C` consumed by Sub235/Sub237/Sub247
   is *false for every `C`* (`Sub302KmAssembly.not_kmInput230265`, §0). The
   unconditional input is `KMInput230le265` (Sub412). Every KM use in the old
   route goes through the per-set bound at representatives `M = N`, so the
   route ports to `le265` by replacing `midRep_ge_KM235` with Sub479's
   `km_midRep476` (§1, `midRep_ge_KM483`). The assemblies that quote
   `KMInput230` as a hypothesis are therefore vacuous as stated, not wrong
   in content.
2. **HF235 status:** proved at `r = 1` (`hf235_level_one483`, §2); proved
   under `B ≤ |S|` / `max_p midRep(T_p) ≤ |S|` (`HF235_of_M_le_card238`,
   `RatioStep_of_B_le_card241b`); proved modulo `RatioStep239` (all levels,
   Sub238/Sub239) and modulo `PairStep241b` (Sub241b). `PairStep241b` is
   *false in general* (Sub247 tiny counterexamples + random-like
   asymptotics `R_diag ≈ α^{k-2}`); at produced tuples it is neither proved
   nor disproved in-tree — the exact remaining form is `GapFibre247` (only
   pairs with `midRep(T_p) > |S|`), §5. `RatioStep239` with `B = |S|²` is
   not proved; the CS/Titu route to it via `G_sq_le239` is refuted
   (Sub240) and §4 formalises *why* no budget at level 0 can repair it.
3. **Conditional chain (§3):** `GapFibre247 + FirstMoment247 + HNum1_483`
   at produced tuples, plus `KMInput230le265 C` (Sub412, unconditional) and
   the eventual budget `exists_kf0_scale237`, imply `WeightedAt kf`
   (`weightedAt483_of_package`, `exists_C_kf0_weightedAt483`). `HNum235`
   for `r ≥ 2` comes from `Scale236` via `hBig237_of_firstMoment483`
   (the `le265` port of Sub247 §3); level `r = 1` is the named `HNum1_483`
   (dischargeable by the Sub237 hybrid once its two KM uses are ported the
   same way — see `.md`).
4. **Disc on fibres (§4 of this file = §6 below):** KM gives
   `pairSet(E_y) ≥ |E_y|²·exp(-CKM·ℓ_{E_y}¹²)` and the disc form
   `disc ≥ exp(-CKM·ℓ_E¹²)/γ` (`disc_ge_of_km482`). Uniform
   `|E_y|² ≤ K·pairSet(E_y)` holds *iff* the budget at `E_y`; `tau44`
   cannot supply it at `r ≥ 1` (`ell_good_obstruction482`, repackaged as
   `good_fibre_budget_obstruction483`). The gap condition
   `|T|² > |S|` only gives `2ℓ_T ≤ ℓ_S + log(2N)` (`two_mul_ell_gap483`),
   i.e. `ℓ_T ≲ (log|S|)/2` — still `≫ kf^{1/12}`. And KM precision is
   `o(α^M)` for every fixed `M` (`km_exp_lt483`), while PairStep needs
   `α^{O(1)}` precision (Sub247 §4).
5. **Level-0 KM does not close the `G_sq` induction (§4):** from
   `G_sq_le239`, the per-step bound `B·G_k ≤ |S|·G_{k+1}` with `B = |S|²`
   (the Sub239 assembly choice) would need
   `B·pair(S)·|S|^{k+2} ≤ G_k` (`cum238_step_of_Glower239`). But
   `G_k ≤ |S|^{k+3}` trivially (`G238_le_483`, new), KM level 0 gives
   `pair(S) ≥ |S|²·exp(-CKM·ℓ_S¹²)` — a *lower* bound on `pair`, which
   makes the required inequality *stronger* — and at produced tuples
   eventually `CKM·ℓ_S¹² < 3·log|S|` (from `log|S| ≥ kf^13/2048`, Sub227,
   vs `ℓ_S ≤ 1000·log kf + 3000`, Sub486). Hence the required Glower
   bound is eventually *false* at every produced tuple
   (`glower_Bsq_false_eventually483`). The Titu/CS loss per step is
   exactly the factor `|S|³·exp(-CKM·ℓ_S¹²) ≫ 1`; no improvement of the
   level-0 constant can absorb it, because `log|S| ≫ ℓ_S¹²` at produced
   scale. The induction must instead come from PairStep/GapFibre
   (sharp inner inequality), not from `G_sq_le239`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub230KMHp1
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub38ExtensionEnergy
open Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub241cPairstep
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub238HF235
open Erdos787Analytic.Sub239CumRatio
open Erdos787Analytic.Sub241bRatioKM
open Erdos787Analytic.Sub247Pairstep
open Erdos787Analytic.Sub479KM
open Erdos787Analytic.Sub486Fibre
open Erdos787Analytic.Sub209Hp1Prod
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub490Weighted

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Audit specifications: exact statements, and the false literal KM -/

/-- **The literal `KMInput230 C` is false for every `C`** (Sub302
`not_kmInput230265`): at `M = |T| = 2` the left side is `4` while
`midRepInt {0,1} = 2`. Every Sub235/Sub237/Sub247 assembly quoting
`KMInput230 C` as a hypothesis is vacuous as stated; §1 ports the needed
per-set consequence to the corrected `KMInput230le265` (Sub412,
unconditional). -/
theorem not_kmInput230_483 (C : ℝ) :
    ¬ Erdos787Analytic.Sub230KMHp1.KMInput230 C :=
  Sub302KmAssembly.not_kmInput230265 C

/-- `KMInput230le265` quoted (Sub302KmAssembly:83-88). -/
theorem kmInput230le265_spec483 (C : ℝ) :
    KMInput230le265 C ↔
      ∀ (M : ℕ) (T : Finset ℤ), T ⊆ Finset.Icc (0 : ℤ) (M : ℤ) → 0 < T.card →
        T.card ≤ M →
        (T.card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (M : ℝ) / (T.card : ℝ))) ^ 12))
          ≤ midRepInt T :=
  Iff.rfl

/-- `HF235` quoted (Sub235CliqueKM:497-505). -/
theorem hf235_spec483 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Erdos787Analytic.Sub235CliqueKM.HF235 (kf := kf) S ↔
      ∀ r : ℕ, 1 ≤ r → r < kf →
        (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
            Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
          ≤ (S.card : ℝ) ^ (r - 1)
            * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
                Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) :=
  Iff.rfl

/-- `HNum235` quoted (Sub235CliqueKM:510-522). -/
theorem hNum235_spec483 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K C : ℝ) :
    Erdos787Analytic.Sub235CliqueKM.HNum235 (kf := kf) S τ₁ K C ↔
      ∀ r : ℕ, 1 ≤ r → r < kf →
        Sub44Propagation.tau44 τ₁ K r
              * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                * (S.card : ℝ) ^ 2
          ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
                * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                    / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
            / (S.card : ℝ) ^ (r - 1) :=
  Iff.rfl

/-- `RatioStep239` quoted (Sub239CumRatio:646-653): the global-`B`
per-step form `B·G_k ≤ |S|·G_{k+1}` in snoc form. -/
theorem ratioStep239_spec483 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (B : ℝ) :
    RatioStep239 (kf := kf) S B ↔
      ∀ k : ℕ, 1 ≤ k → k < kf →
        B * G238 S k
          ≤ (S.card : ℝ)
            * ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
                ∑ a ∈ Sub38ExtensionEnergy.extSet38 S k y,
                  ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ)
                    * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1)
                        (Fin.snoc y a) : ℕ) : ℝ) :=
  Iff.rfl

/-- `PairStep241b` quoted (Sub241bRatioKM:393-399): per-pair
`midRep(T_p)·F_k(T_p) ≤ |S|·F_{k+1}(T_p)`. False in general (Sub247 header
numerics: `S = {0,1,2,4} ⊆ ZMod 7`, `p = (0,0)`, `k = 4`, `R₄ = 0.809`);
at produced tuples neither proved nor disproved in-tree. -/
theorem pairStep241b_spec483 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    PairStep241b (kf := kf) S ↔
      ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
        ∀ k : ℕ, 1 ≤ k → k < kf →
          Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
              * Erdos787Analytic.Sub231WeakFibre.Fmass231 S k (Tfin225 S p.1 p.2)
            ≤ (S.card : ℝ)
              * Erdos787Analytic.Sub231WeakFibre.Fmass231 S (k + 1)
                  (Tfin225 S p.1 p.2) :=
  Iff.rfl

/-- `GapFibre247` quoted (Sub247Pairstep:341-351): the `D2` fibre-pair
input, needed only where `midRep(T_p) > |S|`. This is the exact remaining
PairStep input at produced tuples (§3). -/
theorem gapFibre247_spec483 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    GapFibre247 (kf := kf) S ↔
      ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
        ∀ k : ℕ, 1 ≤ k → k < kf →
          (S.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) →
          Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
              * Erdos787Analytic.Sub231WeakFibre.Fmass231 S k (Tfin225 S p.1 p.2)
            ≤ (S.card : ℝ)
              * ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                  (fun y => ∀ j, y j ∈ Tfin225 S p.1 p.2),
                  pairSet241c S
                    (Sub38ExtensionEnergy.extSet38 S k y ∩ Tfin225 S p.1 p.2) :=
  Iff.rfl

/-- `ThresholdData.hno` extracted (TuranConflict:11830-11840, field 6):
every `kf`-subset `K ⊆ X` contains distinct `a ≠ b` with `a + b ∈ Y`.
There is no `Mr` field in `ThresholdData` (`Mr` is the host-max bound of
Sub184/Sub200, `|S| ≤ Mr`, not part of the produced package); at produced
tuples `hno` reaches `S = X''.image f` only through the integer set `X`,
and no in-tree theorem turns `hno` into `GapFibre247` (Sub253's greedy
use of `hno` stops at the same `YTransfer253` gap as Sub402 §4). -/
theorem hno_of_threshold483 {kf : ℕ} {X Y : Finset ℤ} {d : ℕ}
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d) :
    ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y := by
  obtain ⟨_hkpos, _hXY, _h0Y, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
    _hraw, _hkbig⟩ := hdata
  exact hno

/-! ## §1. The `le265` port: per-set KM and the level lemma -/

/-- **Per-set KM from `KMInput230le265`** (the `le265` port of Sub235
`midRep_ge_KM235`, whose `KMInput230` hypothesis is false by §0): for
every `U ⊆ ZMod N`, `|U|²·exp(-(CKM·ℓ_U¹²)) ≤ midRepSum44 U`. Proof is
Sub479 `km_midRep476` (representatives at `M = N`, `|U| ≤ N`). -/
theorem midRep_ge_KM483 {CKM : ℝ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (U : Finset (ZMod N)) :
    (U.card : ℝ) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12))
      ≤ Sub44Propagation.midRepSum44 U := by
  classical
  by_cases hU : U.card = 0
  · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU
    subst hUempty
    simp [Sub44Propagation.midRepSum44]
  · exact Sub479KM.km_midRep476 hKM U (Nat.pos_of_ne_zero hU)

/-- **Level lemma, `le265` port** of Sub235
`avgPairWeak_level_of_HF_HNum235` (verbatim except `hKM` and the per-pair
KM lemma): `HF235` level + `HNum235` level + `KMInput230le265 C` imply
the `AvgPairWeak231` level inequality. -/
theorem avgPairWeak_level_of_HF_HNum483 {C : ℝ}
    (hKM : KMInput230le265 C)
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hF : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44
          (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
              (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2))
    (hNum : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hperKM : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r
        ≤ Sub44Propagation.midRepSum44
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) ^ r := by
    intro p _
    refine pow_le_pow_left₀ ?_
      (midRep_ge_KM483 hKM (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2)) r
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsumKM := Finset.sum_le_sum hperKM
  have hdivle : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) := by
    rw [div_le_iff₀ (pow_pos hsposR _)]
    have h := le_trans hsumKM hF
    have heq : (S.card : ℝ) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
                (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2)
        = (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
                (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2))
          * (S.card : ℝ) ^ (r - 1) := by ring
    rw [heq] at h
    exact h
  have hMass : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r
            (Erdos787Analytic.Sub225Q1Clique.Tfin225 S p.1 p.2) :=
    le_trans hNum hdivle
  exact Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Fmass231 hSpos
    hτ₁pos hKpos r hr hMass

/-! ## §2. Proved cases of the old route (audit anchors) -/

/-- **HF235 at level `r = 1`, proved** (Sub235 `Fmass_one_ge235` summed;
no KM, no PairStep): the level-1 inequality
`Σ_p midRep(T_p) ≤ Σ_p F_1(T_p)`. -/
theorem hf235_level_one483 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ 1)
      ≤ (S.card : ℝ) ^ (1 - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S 1 (Tfin225 S p.1 p.2) := by
  classical
  rw [show (1 : ℕ) - 1 = 0 from rfl, pow_zero, one_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [pow_one]
  exact Erdos787Analytic.Sub235CliqueKM.Fmass_one_ge235 hNodd
    (fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1)

/-- **RatioStep239 when `B ≤ |S|`** (Sub241b `RatioStep_of_B_le_card241b`,
repackaged): `G238` monotonicity. Covers the random-like models tested in
Sub238/Sub241b (`B ≤ |S|` there); the produced assembly needs `B = |S|²`. -/
theorem ratioStep_of_B_le_card483 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {B : ℝ} (hBle : B ≤ (S.card : ℝ)) (k : ℕ) (hk : 1 ≤ k) :
    B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1) :=
  Sub241bRatioKM.RatioStep_of_B_le_card241b S hBle k hk

/-- **PairStep at `U` when `midRep(U) ≤ |S|`** (Sub241b
`PairStep_of_midRep_le_card241b`, repackaged): `F` monotonicity. This is
the non-gap half of `PairStep241b_of_gap247`. -/
theorem pairStep_of_midRep_le_card483 {N : ℕ} [NeZero N] (S U : Finset (ZMod N))
    (hU : Sub44Propagation.midRepSum44 U ≤ (S.card : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    Sub44Propagation.midRepSum44 U
        * Erdos787Analytic.Sub231WeakFibre.Fmass231 S k U
      ≤ (S.card : ℝ)
        * Erdos787Analytic.Sub231WeakFibre.Fmass231 S (k + 1) U :=
  Sub241bRatioKM.PairStep_of_midRep_le_card241b S U hU hk

/-- **HF235 when `max_p midRep(T_p) ≤ |S|`** (Sub238
`HF235_of_M_le_card238`, repackaged). -/
theorem hf235_of_M_le_card483 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N))
    (hM : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ (S.card : ℝ)) :
    Erdos787Analytic.Sub235CliqueKM.HF235 (kf := kf) S :=
  Sub238HF235.HF235_of_M_le_card238 hNodd S hM

/-! ## §3. `hBig237`/`Scale236` ported to `le265`, and the conditional chain -/

/-- `#good ≥ |S|²·exp(−C·(B237 kf)^12)` from `KMInput230le265 C`
(the `le265` port of Sub247 `card_good_ge247`; KM enters only through
`midRep_ge_KM483` at `S`). -/
theorem card_good_ge483 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)}
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ)) :
    (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
  classical
  obtain ⟨hℓnn, hℓle⟩ :=
    Erdos787Analytic.Sub230KMHp1.log_two_mul_div_le230 hkf2 hdens
  have hlogB : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ B237 kf := hℓle
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hexp : Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Real.exp (-(C * (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12)) := by
    apply Real.exp_le_exp.mpr
    have hpowle : (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ^ 12 ≤ (B237 kf) ^ 12 :=
      pow_le_pow_left₀ hℓnn hlogB 12
    have hmul := mul_le_mul_of_nonneg_left hpowle hCnn
    linarith [hmul]
  have h1 : (S.card : ℝ) ^ 2 * Real.exp (-(C * (B237 kf) ^ 12))
      ≤ Sub44Propagation.midRepSum44 S :=
    le_trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg _)) (midRep_ge_KM483 hKM S)
  have h2 := Sub241bRatioKM.midRep_le_pairSet241b hNodd (S := S) (V := S)
    (Finset.Subset.refl S)
  exact le_trans h1 h2

/-- **`hBig237` modulo `FirstMoment247` + `KMInput230le265`** (the `le265`
port of Sub247 `hBig237_of_firstMoment247`: Engel over the big-pair
filter, Sub247 `sum_Tfin_sq_ge247` reused verbatim, `#good` from
`card_good_ge483`). -/
theorem hBig237_of_firstMoment483 {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) (hkf2 : 2 ≤ kf) {S : Finset (ZMod N)}
    (hdens : (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ))
    (hFirst : FirstMoment247 (C := C) (kf := kf) S) :
    (S.card : ℝ) ^ 4 * (Real.exp (-(C * (B237 kf) ^ 12))) ^ 4
        * Real.exp (-(2 * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))) / 8
      ≤ ∑ p ∈ ((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).filter
            (fun p => ((S.card : ℝ) * Real.exp (-(C * (B237 kf) ^ 12)) / 2)
              ≤ ((Tfin225 S p.1 p.2).card : ℝ)),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ 2 := by
  classical
  set L := Real.exp (-(C * (B237 kf) ^ 12)) with hLdef
  set Λ₁ := B237 kf + C * (B237 kf) ^ 12 + 2 with hΛdef
  set t0 := (S.card : ℝ) * L / 2 with ht0def
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hCBnn : (0 : ℝ) ≤ C * (B237 kf) ^ 12 :=
    mul_nonneg hCnn (pow_nonneg hBnn 12)
  have hLpos : (0 : ℝ) < L := by rw [hLdef]; exact Real.exp_pos _
  have ht0nn : (0 : ℝ) ≤ t0 := by
    rw [ht0def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hLpos.le) (by norm_num)
  have hLle1 : L ≤ 1 := by
    rw [hLdef]
    have h := Real.exp_le_exp.mpr (show (-(C * (B237 kf) ^ 12) : ℝ) ≤ 0 by linarith [hCBnn])
    simpa using h
  have hΛnn : (0 : ℝ) ≤ Λ₁ := by rw [hΛdef]; linarith [hBnn, hCBnn]
  have hEle1 : Real.exp (-(2 * (C * Λ₁ ^ 12))) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ 2 * (C * Λ₁ ^ 12) :=
      mul_nonneg (by norm_num) (mul_nonneg hCnn (pow_nonneg hΛnn 12))
    have h := Real.exp_le_exp.mpr (show (-(2 * (C * Λ₁ ^ 12)) : ℝ) ≤ 0 by linarith [hnn])
    simpa using h
  have hLE2 : L * Real.exp (-(2 * (C * Λ₁ ^ 12))) ≤ 2 := by
    have h := mul_le_mul hLle1 hEle1 (Real.exp_pos _).le (by norm_num)
    simp at h
    linarith [h]
  have hA := Sub247Pairstep.sum_Tfin_sq_ge247 hFirst
  rw [← hLdef, ← ht0def] at hA
  have hB := card_good_ge483 hCnn hKM hNodd hkf2 hdens
  rw [← hLdef] at hB
  have hsnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hstep2 : (S.card : ℝ) ^ 4 * L ^ 3 / 4
      ≤ t0 ^ 2 * (((S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
    have h1 : t0 ^ 2 * ((S.card : ℝ) ^ 2 * L)
        ≤ t0 ^ 2 * (((S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hB (pow_nonneg ht0nn 2)
    have heq : t0 ^ 2 * ((S.card : ℝ) ^ 2 * L) = (S.card : ℝ) ^ 4 * L ^ 3 / 4 := by
      rw [ht0def]
      ring
    linarith [h1, heq]
  have hs4L3nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 4 * L ^ 3 :=
    mul_nonneg (pow_nonneg hsnn 4) (pow_nonneg hLpos.le 3)
  have hstep3 : (S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12))) / 8
      ≤ (S.card : ℝ) ^ 4 * L ^ 3 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hLE2 hs4L3nn
    have e1 : (S.card : ℝ) ^ 4 * L ^ 4 * Real.exp (-(2 * (C * Λ₁ ^ 12)))
        = ((S.card : ℝ) ^ 4 * L ^ 3) * (L * Real.exp (-(2 * (C * Λ₁ ^ 12)))) := by ring
    rw [e1]
    linarith [hmul]
  exact le_trans hstep3 (le_trans hstep2 hA)

/-- **`Scale236` at produced tuples modulo `FirstMoment247` +
`KMInput230le265`** (the `le265` port of Sub247 `Scale236_produced_of_247`). -/
theorem scale236_produced483 {C : ℝ} (hC : 0 < C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hKM : KMInput230le265 C)
    (hFirst : FirstMoment247 (C := C) (kf := kf) (X''.image f)) :
    Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  have hk2 : 2 ≤ kf :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hBig := hBig237_of_firstMoment483 hC.le hKM hNodd hk2 hdens34 hFirst
  exact Scale236_produced_of_big237 hC hkfBig hprod0 hBig

/-- **Level-1 numeric hypothesis (`HNum1_483`)**: `HNum235` at `r = 1`,
`τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`, verbatim. Dischargeable by the
Sub237 level-1 hybrid (`avgPairWeak_level1_produced237`) once its two KM
uses (`tau1Canon_ge237`, `pair_div_ge237`) are ported via
`midRep_ge_KM483` exactly as in §1 — see `.md`; kept named here so the
chain below is complete modulo exactly this inequality at `r = 1`. -/
def HNum1_483 {kf N : ℕ} [NeZero N] (C : ℝ) (S : Finset (ZMod N)) : Prop :=
  Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ))) 1
      * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ)) ^ 1)
    + 2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ))) (1 + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44
            (Sub57FinalAssembly.tau1Canon S)
            (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
        * (S.card : ℝ) ^ 2
  ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ twoS38 S),
      (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ)
            / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ 1)
    / (S.card : ℝ) ^ (1 - 1)

/-- **Remaining package at scale `kf`**: at every produced tuple,
`GapFibre247` (the PairStep gap input, Sub247) and `FirstMoment247`
(Sub247) and `HNum1_483`. KM is *not* in the package: it is Sub412
unconditional (`KMInput230le265`). -/
def GapScaleHNum1_483 (C : ℝ) (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    GapFibre247 (kf := kf) (X''.image f)
      ∧ FirstMoment247 (C := C) (kf := kf) (X''.image f)
      ∧ HNum1_483 (kf := kf) C (X''.image f)

/-- **AvgPairWeak at a produced tuple modulo the package**: `GapFibre247`
gives `HF235` (Sub247), `FirstMoment247` + KM + budget gives `Scale236`
hence `HNum235` at `r ≥ 2` (Sub237), `HNum1_483` at `r = 1`; the
`le265` level lemma (§1) assembles. This is the Sub239
`avgPairWeak239_produced_of_RatioStep` assembly with RatioStep replaced
by the PairStep gap form and KM ported to `le265`. -/
theorem avgPairWeak_produced483 {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hGap : GapFibre247 (kf := kf) (X''.image f))
    (hFirst : FirstMoment247 (C := C) (kf := kf) (X''.image f))
    (hNum1 : HNum1_483 (kf := kf) C (X''.image f)) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hprod0 := hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  have hX''pos : 0 < X''.card := by
    have hXppos : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (X''.image f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp hX''pos) f)
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hF : Erdos787Analytic.Sub235CliqueKM.HF235 (kf := kf) (X''.image f) :=
    Sub247Pairstep.HF235_produced_of_gap247 hprod0 hGap
  have hScale : Scale236 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) C :=
    scale236_produced483 hC hkfBig hprod0 hKM hFirst
  intro r hr1 hrkf
  by_cases hr1eq : r = 1
  · subst hr1eq
    exact avgPairWeak_level_of_HF_HNum483 hKM hSpos hτpos hKpos 1 le_rfl
      (hF 1 le_rfl hrkf) hNum1
  · have hr2 : 2 ≤ r := by omega
    exact avgPairWeak_level_of_HF_HNum483 hKM hSpos hτpos hKpos r hr1
      (hF r hr1 hrkf)
      (HNum235_of_scale236 hC.le hSpos hScale r hr2 hrkf)

/-- **`WeightedAt kf` modulo the package** (`GapFibre247` + `FirstMoment247`
+ `HNum1_483` at produced tuples) and the eventual budget, with KM taken
from the hypothesis `KMInput230le265 C` (unconditional by Sub412). Via
Sub416 `weightedAt_iff_avgPairWeak416`. -/
theorem weightedAt483_of_package {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C) {kf : ℕ}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hPack : GapScaleHNum1_483 C kf) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  refine Sub416WeightedCheck.weightedAt_iff_avgPairWeak416.mpr ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨hGap, hFirst, hNum1⟩ := hPack hprod
  exact avgPairWeak_produced483 hC hKM hkfBig hprod hGap hFirst hNum1

/-- **Eventual form with unconditional KM**: there exist `C > 0` with
`KMInput230le265 C` (Sub412) and `kf0` (Sub237 `exists_kf0_scale237`
budget) such that for every `kf ≥ kf0`, the package at `kf` implies
`WeightedAt kf`. The package is the *only* remaining input on this route:
`GapFibre247` at gap pairs, `FirstMoment247`, `HNum1_483`. -/
theorem exists_C_kf0_weightedAt483 :
    ∃ C : ℝ, ∃ kf0 : ℕ, 0 < C ∧ KMInput230le265 C ∧
      ∀ kf : ℕ, kf0 ≤ kf → GapScaleHNum1_483 C kf →
        Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨C, hC, hKM⟩ := Sub412KMFinal.exists_KMInput412
  obtain ⟨kf0, hk0⟩ := Sub237HFNum.exists_kf0_scale237 hC
  refine ⟨C, kf0, hC, hKM, fun kf hkf hPack => ?_⟩
  exact weightedAt483_of_package hC hKM (hk0 kf hkf).1 hPack

/-! ## §4. Disc/pairSet on good fibres from KM: what KM gives, and the two
distinct obstructions (tau44 budget; gap size; precision) -/

/-- **Uniform pair bound on `E` from KM + budget at `E`**:
`|E|² ≤ K482 kf · pairSet S E` whenever `exp(CKM·ℓ_E¹²) ≤ K482 kf`.
This is hypothetical for good fibres `E = E_y` (`r ≥ 1`): the budget at
`E_y` is exactly what `tau44` cannot supply (next theorems). At `E = S`
it *is* eventual at produced tuples (Sub486 `budget_at_S482`). -/
theorem fibre_sq_le_of_budget483 {CKM : ℝ} {kf : ℕ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S E : Finset (ZMod N)}
    (hES : E ⊆ S) (hE : 0 < E.card)
    (hbudget : Real.exp (CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12)
      ≤ K482 kf) :
    (E.card : ℝ) ^ 2 ≤ K482 kf * pairSet241c S E :=
  le_trans (Sub479KM.km_fibre_loss476 hKM hNodd hES hE)
    (mul_le_mul_of_nonneg_right hbudget (Sub479KM.pairSet241c_nonneg476 S E))

/-- **Uniform disc lower bound on `E` from KM + budget at `E`**:
`(K482 kf)⁻¹/γ ≤ discNorm442 univ (2S) E E`, `γ = |2S|/N`. KM alone
gives `exp(-CKM·ℓ_E¹²)/γ` (Sub486 `disc_ge_of_km482`); the budget
converts it to the uniform `1/(Kγ)`. -/
theorem disc_ge_of_KM_budget483 {CKM : ℝ} {kf : ℕ} (hKM : KMInput230le265 CKM)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S E : Finset (ZMod N)}
    (hS : S.Nonempty) (hES : E ⊆ S) (hE : 0 < E.card)
    (hbudget : Real.exp (CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12)
      ≤ K482 kf) :
    (K482 kf)⁻¹ / (((twoS38 S).card : ℝ) / (N : ℝ))
      ≤ Sub446Cor.discNorm442 Finset.univ (twoS38 S) E E := by
  have hγ : 0 < ((twoS38 S).card : ℝ) / (N : ℝ) :=
    Sub486Fibre.gammaTwoS_pos482 hS
  have hexpn : (K482 kf)⁻¹
      ≤ Real.exp (-(CKM * (Real.log (2 * (N : ℝ) / (E.card : ℝ))) ^ 12)) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos _) hbudget
    simpa [one_div, Real.exp_neg] using h
  refine le_trans ?_ (Sub486Fibre.disc_ge_of_km482 hKM hNodd hS hES hE)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hexpn (inv_nonneg.mpr hγ.le)

/-- **Good-fibre pair bound modulo the budget at `E_y`** (`r ≥ 1`):
`|E_y|² ≤ K482 kf · pairSet S E_y`. Nonemptiness of `E_y` is from
`goodPrefixes` (`|E_y| ≥ τ_r > 0`). -/
theorem pairSet_good_fibre483 {CKM : ℝ} {kf N : ℕ} [NeZero N]
    (hKM : KMInput230le265 CKM) (hNodd : Odd N) {S : Finset (ZMod N)}
    (hSpos : 0 < S.card) {r : ℕ} (hr : 1 ≤ r) {y : Fin r → ZMod N}
    (hy : y ∈ goodPrefixes S
      (tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf)) r)
    (hbudget : Real.exp
        (CKM * (Real.log (2 * (N : ℝ)
          / ((extSet38 S r y).card : ℝ))) ^ 12)
      ≤ K482 kf) :
    ((extSet38 S r y).card : ℝ) ^ 2 ≤ K482 kf * pairSet241c S (extSet38 S r y) := by
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hτle : tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf) r
      ≤ ((extSet38 S r y).card : ℝ) :=
    Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
  have hτpos' : 0 < tau44 (Sub57FinalAssembly.tau1Canon S) (K482 kf) r :=
    Sub44Propagation.tau44_pos hτpos (K482_pos kf) r
  have hEpos : 0 < (extSet38 S r y).card := by
    have h : (0 : ℝ) < ((extSet38 S r y).card : ℝ) := lt_of_lt_of_le hτpos' hτle
    exact_mod_cast h
  exact fibre_sq_le_of_budget483 hKM hNodd (extSet38_subset S r y) hEpos hbudget

/-- **The `tau44` budget obstruction at `r ≥ 1`** (Sub486
`ell_good_obstruction482`, repackaged): eventually at produced tuples,
for every good fibre the *only* ℓ-bound `goodPrefixes` + KM@`S` provides,
`ℓ_{E_y} ≤ ℓ_S + r·log(2K)`, is itself over budget:
`exp(CKM·(ℓ_S + r·log(2K))¹²) > K`. So pairSet on good fibres with the
uniform loss `exp(-363kf)/const` does **not** follow from KM +
`tau44` + produced size bounds; it needs `ℓ_{E_y} ≲ kf^{1/12}`, i.e.
`|E_y| ≥ 2N·exp(-O(kf^{1/12}))`, vastly stronger than `|E_y| ≥ τ_r`. -/
theorem good_fibre_budget_obstruction483 {CKM : ℝ} (hC : 0 < CKM)
    (hKM : KMInput230le265 CKM) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        ∀ {r : ℕ} (hr : 1 ≤ r) {y : Fin r → ZMod N},
          y ∈ goodPrefixes (X''.image f)
              (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f)) (K482 kf)) r →
          Real.log (2 * (N : ℝ) / ((extSet38 (X''.image f) r y).card : ℝ))
            ≤ Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
              + (r : ℝ) * Real.log (2 * K482 kf)
          ∧ K482 kf < Real.exp
              (CKM * (Real.log (2 * (N : ℝ) / ((X''.image f).card : ℝ))
                + (r : ℝ) * Real.log (2 * K482 kf)) ^ 12) :=
  Sub486Fibre.ell_good_obstruction482 hC hKM

/-- **Gap size does not give a small `ℓ_T`**: if `s ≤ t²` (the gap form
`|S| ≤ |T_p|²`, Sub247 `card_sq_gt_of_midRep_gt247`), then only
`2·log(2N/t) ≤ log(2N/s) + log(2N)`, i.e. `ℓ_T ≤ ℓ_S + (log|S|)/2` up to
constants. At produced scale `log|S| ≥ kf^13/2048 ≫ kf`, so the gap
condition is useless for the KM budget `ℓ_T¹² ≲ kf/CKM`. -/
theorem two_mul_ell_gap483 {N s t : ℝ} (hN : 0 < N) (hs : 0 < s) (ht : 0 < t)
    (hgap : s ≤ t ^ 2) :
    2 * Real.log (2 * N / t) ≤ Real.log (2 * N / s) + Real.log (2 * N) := by
  have hsq : (2 * N / t) ^ 2 ≤ (2 * N) * (2 * N / s) := by
    have hle : (2 * N) ^ 2 / t ^ 2 ≤ (2 * N) ^ 2 / s :=
      div_le_div_of_nonneg_left (by positivity) hs hgap
    have e2 : (2 * N) ^ 2 / s = (2 * N) * (2 * N / s) := by
      field_simp [hs.ne']
    rw [div_pow]
    exact le_trans hle (le_of_eq e2)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 * N / t) ^ 2) hsq
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hsplit : Real.log ((2 * N) * (2 * N / s))
      = Real.log (2 * N) + Real.log (2 * N / s) :=
    Real.log_mul (by positivity : (0 : ℝ) < 2 * N).ne'
      (div_pos (by positivity) hs).ne'
  linarith [hlog, hsplit.le]

/-- **KM precision is `o(α^M)` for every fixed `M`** (abstract form of
Sub247 §4): eventually in `L`, `exp(-CKM·L¹²) < exp(-M·L)`. PairStep at
gap pairs needs the KM factor to be `≥ α^{O(1)} = exp(-O(L)·)`-precision
(`hnum247`: `exp(-C·Λ_t¹²) ≥ 2(midRep/pairSet)/θ_U`, RHS `≳ 1` in all
models), which no `L`-range with `L = log(2N/|U|) ≥ log(2/α)` supplies.
KM therefore cannot prove `GapFibre247`/`PairStep241b` at any scale; the
gap input is genuinely equidistribution, not a size consequence. -/
theorem km_exp_lt483 {CKM M : ℝ} (hC : 0 < CKM) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → 1 ≤ L →
      Real.exp (-(CKM * L ^ 12)) < Real.exp (-(M * L)) := by
  refine ⟨max 1 ((M + 1) / CKM), fun L hL hL1 => ?_⟩
  have hLpos : (0 : ℝ) < L := by linarith [hL1]
  have hCKM : M < CKM * L := by
    have hle : (M + 1) / CKM ≤ L := le_trans (le_max_right _ _) hL
    have h := (div_le_iff₀ hC).mp hle
    linarith [h]
  have hmain : M * L < CKM * L ^ 12 := by
    calc M * L < (CKM * L) * L := mul_lt_mul_of_pos_right hCKM hLpos
      _ = CKM * (L ^ 2) := by rw [pow_two]; ring
      _ ≤ CKM * L ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) hC.le
  exact Real.exp_lt_exp.mpr (by linarith [hmain])

/-! ## §5. The `G_sq_le239` route dissected: KM level 0 cannot close it -/

/-- **Trivial upper bound `G_k ≤ |S|^{k+3}`** (new): `#GT_k ≤ |S|^k`,
`|E_y| ≤ |S|`, `pair(E_y) ≤ |E_y|² ≤ |S|²`. This cap is what the
Glower hypothesis of `cum238_step_of_Glower239` collides with. -/
theorem G238_le_483 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (k : ℕ) :
    G238 S k ≤ (S.card : ℝ) ^ (k + 3) := by
  classical
  have hterm : ∀ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
      ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
        ≤ (S.card : ℝ) ^ 3 := by
    intro y _
    have hEsub : Sub38ExtensionEnergy.extSet38 S k y ⊆ S :=
      Sub38ExtensionEnergy.extSet38_subset S k y
    have hE : ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hEsub
    have hpairN : Sub38ExtensionEnergy.pairEnergy38 S k y ≤ S.card ^ 2 := by
      have hle := Finset.card_le_card (Finset.filter_subset
        (fun p => ∃ z ∈ S, p.1 + p.2 = z + z)
        ((Sub38ExtensionEnergy.extSet38 S k y)
          ×ˢ (Sub38ExtensionEnergy.extSet38 S k y)))
      rw [Finset.card_product] at hle
      have hE2 : (Sub38ExtensionEnergy.extSet38 S k y).card ≤ S.card :=
        Finset.card_le_card hEsub
      have hmul : (Sub38ExtensionEnergy.extSet38 S k y).card
            * (Sub38ExtensionEnergy.extSet38 S k y).card ≤ S.card ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hE2 hE2
      exact le_trans hle hmul
    have hpair : ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
        ≤ (S.card : ℝ) ^ 2 := by
      have h : ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
          ≤ ((S.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpairN
      push_cast at h
      exact h
    calc ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ)
        ≤ (S.card : ℝ) * (S.card : ℝ) ^ 2 :=
          mul_le_mul hE hpair (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (S.card : ℝ) ^ 3 := by ring
  have hGT : ((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).card : ℝ)
      ≤ (S.card : ℝ) ^ k := by
    have hsub : goodTuples (Sub31ZModConfig.midpointGoodPred S) k
        ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
      intro y hy
      rw [Fintype.mem_piFinset]
      exact (Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy).1
    have hle := Finset.card_le_card hsub
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hle
    exact_mod_cast hle
  unfold G238
  calc (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
        ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ)
          * ((Sub38ExtensionEnergy.pairEnergy38 S k y : ℕ) : ℝ))
      ≤ ∑ _y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          (S.card : ℝ) ^ 3 :=
        Finset.sum_le_sum hterm
    _ = ((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).card : ℝ)
          * (S.card : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card : ℝ) ^ k * (S.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hGT (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (S.card : ℝ) ^ (k + 3) := by rw [← pow_add]

/-- **Abstract Glower obstruction**: with `B = s²`, the sufficient
hypothesis of `cum238_step_of_Glower239`, `s²·pair·s^{k+2} ≤ G`, is
incompatible with `G ≤ s^{k+3}` (the trivial cap, `G238_le_483`) as soon
as `pair ≥ s²·exp(-u)` (KM level 0) and `u < 3·log s`. The loss factor
per step is exactly `s³·exp(-u) > 1`. -/
theorem not_glower_Bsq483 {s pair G CKM ℓ : ℝ} {k : ℕ}
    (hs : 1 < s)
    (hpair_ge : s ^ 2 * Real.exp (-(CKM * ℓ ^ 12)) ≤ pair)
    (hG_le : G ≤ s ^ (k + 3))
    (hlt : CKM * ℓ ^ 12 < 3 * Real.log s) :
    ¬ (s ^ 2 * pair * s ^ (k + 2) ≤ G) := by
  intro hle
  set u := CKM * ℓ ^ 12 with hudef
  have hspos : (0 : ℝ) < s := by linarith [hs]
  have hlower : s ^ 2 * (s ^ 2 * Real.exp (-u)) * s ^ (k + 2)
      ≤ s ^ 2 * pair * s ^ (k + 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpair_ge (sq_nonneg s)) (pow_nonneg hspos.le _)
  have hpow : s ^ 2 * s ^ 2 * s ^ (k + 2) = s ^ (k + 3) * s ^ 3 := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have heq : s ^ 2 * (s ^ 2 * Real.exp (-u)) * s ^ (k + 2)
      = s ^ (k + 3) * (s ^ 3 * Real.exp (-u)) := by
    calc s ^ 2 * (s ^ 2 * Real.exp (-u)) * s ^ (k + 2)
        = (s ^ 2 * s ^ 2 * s ^ (k + 2)) * Real.exp (-u) := by ring
      _ = (s ^ (k + 3) * s ^ 3) * Real.exp (-u) := by rw [hpow]
      _ = s ^ (k + 3) * (s ^ 3 * Real.exp (-u)) := by ring
  have h1lt : (1 : ℝ) < s ^ 3 * Real.exp (-u) := by
    have he : s ^ 3 * Real.exp (-u) = Real.exp (3 * Real.log s - u) := by
      rw [← Real.exp_log (pow_pos hspos 3), ← Real.exp_add]
      congr 1
      rw [Real.log_pow]
      push_cast
      ring
    rw [he]
    exact Real.one_lt_exp_iff.mpr (by linarith [hlt])
  have hgt : s ^ (k + 3) < s ^ (k + 3) * (s ^ 3 * Real.exp (-u)) := by
    have h := mul_lt_mul_of_pos_left h1lt (pow_pos hspos (k + 3))
    simpa using h
  linarith [hle, hlower, heq.le, hgt, hG_le]

/-- **The Glower hypothesis for `B = |S|²` is eventually false at produced
tuples** (for every `CKM > 0`, with KM level 0 — Sub412, any `C` — as the
*only* pair input): eventually in `kf`, at every produced tuple and every
`k`, `¬(|S|²·pair(S)·|S|^{k+2} ≤ G_k)`. Exponent arithmetic: KM level 0
gives `pair(S) ≥ |S|²·exp(-CKM·ℓ_S¹²)` with `ℓ_S ≤ 1000·log kf + 3000`
(Sub486 `ell_S_bound482`), so `CKM·ℓ_S¹² ≤ 363·kf` eventually (Sub230
`exists_kf0_km230`); but `log|S| ≥ kf^13/2048` (Sub227) and produced
`kf ≥ 2^88` give `3·log|S| ≥ 363·kf`. Hence `CKM·ℓ_S¹² < 3·log|S|`,
`not_glower_Bsq483` applies against the cap `G238_le_483`. In words: the
`G_sq_le239` (Titu/CS) route loses `|S|³·exp(-CKM·ℓ_S¹²) ≫ 1` per step
(cf. Sub240: inner-CS loses `avg|E_y|`, tight `= |S|` on subgroups), and
improving the level-0 KM constant cannot help — the needed inequality
`3·log|S| ≤ CKM·ℓ_S¹²` is *backwards* at produced scale. RatioStep239
with `B = |S|²` remains numerically true in models (Sub239/Sub240), but
the `G_sq` proof of it is closed: the sufficient Glower condition is
false, so `cum238_step_of_Glower239` can never be applied at `B = |S|²`
at produced scale. -/
theorem glower_Bsq_false_eventually483 {CKM : ℝ} (hC : 0 < CKM)
    (hKM : KMInput230le265 CKM) :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        ∀ k : ℕ, ¬ (((X''.image f).card : ℝ) ^ 2
          * ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) 0
              (0 : Fin 0 → ZMod N) : ℕ) : ℝ)
          * ((X''.image f).card : ℝ) ^ (k + 2)
            ≤ G238 (X''.image f) k) := by
  obtain ⟨k0, hk0⟩ := Sub230KMHp1.exists_kf0_km230 hC
  refine ⟨max k0 2, fun kf hkf {_N _inst _X _Y _Y0 _Xp _X'' _d _f} hprod k => ?_⟩
  have hkf2 : 2 ≤ kf := le_trans (le_max_right k0 2) hkf
  have hk0kf : k0 ≤ kf := le_trans (le_max_left k0 2) hkf
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ := hprod
  have hX''pos : 0 < _X''.card := by
    have hXppos : (0 : ℝ) < (_Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (_X''.card : ℝ) := by linarith [hhalf, hXppos]
    exact_mod_cast hpos
  have hSpos : 0 < (_X''.image _f).card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp hX''pos) _f)
  have hsposR : (0 : ℝ) < ((_X''.image _f).card : ℝ) := by exact_mod_cast hSpos
  obtain ⟨hℓ0, hℓ1⟩ := Sub486Fibre.ell_S_bound482 hkf2 hprod0
  have hlogS := Sub227ProducedScale.log_card_ge_produced227 hprod0
  have hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ) :=
    (Sub215FourierPair.hk88_of_threshold215 hdata).1
  have hkfposR : (0 : ℝ) < (kf : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ 88 := by positivity
    linarith [hk88, h2]
  have hbud := hk0 kf hk0kf
  have hℓ12 : CKM * (Real.log (2 * ((_N : ℕ) : ℝ)
        / ((_X''.image _f).card : ℝ))) ^ 12 ≤ 363 * (kf : ℝ) - 3 := by
    have hpow : (Real.log (2 * ((_N : ℕ) : ℝ) / ((_X''.image _f).card : ℝ))) ^ 12
        ≤ (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
      pow_le_pow_left₀ hℓ0 hℓ1 12
    have h1 : CKM * (Real.log (2 * ((_N : ℕ) : ℝ)
          / ((_X''.image _f).card : ℝ))) ^ 12
        ≤ CKM * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 :=
      mul_le_mul_of_nonneg_left hpow hC.le
    linarith [h1, hbud]
  have hk12 : (247808 : ℝ) ≤ (kf : ℝ) ^ 12 := by
    have hpow88 : ((2 : ℝ) ^ 88) ^ 12 ≤ (kf : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hk88 12
    have heq : ((2 : ℝ) ^ 88) ^ 12 = (2 : ℝ) ^ 1056 := by rw [← pow_mul]
    have hbig : (247808 : ℝ) ≤ (2 : ℝ) ^ 1056 := by
      calc (247808 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
        _ ≤ (2 : ℝ) ^ 1056 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [hpow88, heq.le, hbig]
  have h363 : 363 * (kf : ℝ) ≤ 3 * ((kf : ℝ) ^ 13 / 2048) := by
    have h13 : (kf : ℝ) ^ 13 = (kf : ℝ) ^ 12 * (kf : ℝ) := by
      rw [show (13 : ℕ) = 12 + 1 from rfl, pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hk12 hkfposR.le
    linarith [hmul, h13.le]
  have hnum : CKM * (Real.log (2 * ((_N : ℕ) : ℝ)
        / ((_X''.image _f).card : ℝ))) ^ 12
      < 3 * Real.log (((_X''.image _f).card : ℝ)) := by
    linarith [hℓ12, h363, hlogS]
  have hs1 : (1 : ℝ) < ((_X''.image _f).card : ℝ) := by
    by_contra hle
    push_neg at hle
    have hlognn : Real.log (((_X''.image _f).card : ℝ)) ≤ 0 :=
      Real.log_nonpos hsposR.le hle
    have hpos13 : (0 : ℝ) < (kf : ℝ) ^ 13 / 2048 := by positivity
    linarith [hlogS, hlognn, hpos13]
  have hpair_ge : ((_X''.image _f).card : ℝ) ^ 2
        * Real.exp (-(CKM * (Real.log (2 * ((_N : ℕ) : ℝ)
            / ((_X''.image _f).card : ℝ))) ^ 12))
      ≤ ((Sub38ExtensionEnergy.pairEnergy38 (_X''.image _f) 0
            (0 : Fin 0 → ZMod _N) : ℕ) : ℝ) := by
    rw [pair_eq_midRep237 hNodd]
    exact Sub479KM.km_midRep476 hKM _ hSpos
  exact not_glower_Bsq483 hs1 hpair_ge (G238_le_483 _ k) hnum

end Erdos787Analytic.Sub490Weighted

#print axioms Erdos787Analytic.Sub490Weighted.not_kmInput230_483
#print axioms Erdos787Analytic.Sub490Weighted.midRep_ge_KM483
#print axioms Erdos787Analytic.Sub490Weighted.avgPairWeak_level_of_HF_HNum483
#print axioms Erdos787Analytic.Sub490Weighted.hf235_level_one483
#print axioms Erdos787Analytic.Sub490Weighted.hBig237_of_firstMoment483
#print axioms Erdos787Analytic.Sub490Weighted.scale236_produced483
#print axioms Erdos787Analytic.Sub490Weighted.avgPairWeak_produced483
#print axioms Erdos787Analytic.Sub490Weighted.weightedAt483_of_package
#print axioms Erdos787Analytic.Sub490Weighted.exists_C_kf0_weightedAt483
#print axioms Erdos787Analytic.Sub490Weighted.disc_ge_of_KM_budget483
#print axioms Erdos787Analytic.Sub490Weighted.pairSet_good_fibre483
#print axioms Erdos787Analytic.Sub490Weighted.good_fibre_budget_obstruction483
#print axioms Erdos787Analytic.Sub490Weighted.two_mul_ell_gap483
#print axioms Erdos787Analytic.Sub490Weighted.km_exp_lt483
#print axioms Erdos787Analytic.Sub490Weighted.G238_le_483
#print axioms Erdos787Analytic.Sub490Weighted.not_glower_Bsq483
#print axioms Erdos787Analytic.Sub490Weighted.glower_Bsq_false_eventually483
