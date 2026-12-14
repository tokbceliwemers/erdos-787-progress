import Erdos787Analytic.Sub241bRatioKM
import Erdos787Analytic.Sub230KMHp1
import Erdos787Analytic.Sub235CliqueKM
import Erdos787Analytic.Sub237HFNum
import Erdos787Analytic.Sub214OffDiag

/-!
# Sub241c: the diagonal-only chain attempted for PairStep241b — valid steps,
# conditional PairStep, and a univ counterexample to the chain

Scratch only: `C:\Temp\opencode\sub241c_pairstep.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub241c_pairstep.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).
Imports Sub241bRatioKM/Sub230KMHp1/Sub235CliqueKM/Sub237HFNum/Sub214OffDiag
(oleans in tree). Numerics: exact mask-DP (`sub241c_numeric.py` during
development; key outputs reproduced below).

## Definitions (verbatim)

`Fmass231 S r U = Σ_{y∈(goodTuples (midpointGoodPred S) r).filter(∀j, y j∈U)} |E_y|`
(Sub231:505; `GT_r` = *pairwise* tuples, no threshold).
`PairStep241b` (Sub241b:393): `∀p∈(S×ˢS).filter(a+b∈2S), ∀1≤k<kf,
midRep(Tfin_p)·F_k(Tfin_p) ≤ |S|·F_{k+1}(Tfin_p)`, `Tfin_p=Tfin225 S a b=E_a∩E_b`.
Sub241b already proves: snoc expansion `Fmass_succ_eq241b`, monotonicity
`Fmass_le_succ241b`, fibre bound `Σ_{a∈E_y∩U}|E_{snoc y a}| ≥ midRep(E_y∩U)`
(`sum_ext_snoc_ge_midRep241b`, via `midRep(V) ≤ pairSet(V) := #{(a,d)∈V²:a+d∈2S}`),
`PairStep_of_midRep_le_card241b` (when `midRep(U)≤|S|`), and
`HF235_of_PairStep241b`. This file attempts the *diagonal-only* chain
(no per-fibre KM, no full snoc sum) and audits it.

## Verdict: the diagonal-only chain does NOT prove PairStep241b

Step 1 (`F_{k+1}(U) ≥ Σ_{y∈GT_k∩U^k}|E_y∩U|`, §1 below) is valid but loses
the average fibre size: it replaces `|E_{snoc y a}|` by `1` (diagonal pairs
only, via `pairSet(V) ≥ |V|`). Steps 2–3 (all-tuples identity §2, Jensen,
`F_k(U) ≤ |S||U|^k`, τ-bad bound) are also valid (τ-bad bound: finite
numerics satisfy `bad ≤ 2τ₁|U|^k` with max ratio `0.19`; proof route is
`bad_GT ⊆ bad_GP` for `goodPrefixes τ44` since `GP⊆GT`, then first-bad-prefix
`Σᵢτ(i)|U|^k ≤ 2τ₁|U|^k` — not formalized here, and unnecessary, see §4).
Even granting all of them *tightly*, the chain fails in the univ/subgroup
tight case where PairStep is an equality: for `S=U=univ ⊆ ZMod p`
(everything tight except step 1: Jensen, crude `F_k` bound, and step-1
input `Σ_{GT}|E∩U| = p^{k+1}` are exact), step 1 gives `F_{k+1} ≥ p^{k+1}`
while PairStep needs `F_{k+1} ≥ midRep(U)·|U|^k = p^{k+2}` and the true
`F_{k+1} = p^{k+2}` (§4, proved in Lean). The loss is exactly the factor
`p = |S|` coming from discarding `|E_{snoc y a}|` in favour of `1`.
Equivalently the chain's numeric closure
`pair(U)^k ≥ |U|^{2k-1}(midRep(U)+2τ₁)` is *false* for univ
(`p^{2k} < p^{2k-1}(p²+p)`), and KM/Jensen cannot rescue it:
`L_KM(U)^k·|U| ≥ midRep(U)+2τ₁` would need `≤ p ≥ p²+p`.

Finite exact numerics (all good pairs, `k≤5`; `R=|S|F_{k+1}/(midRep·F_k)`
PairStep ratio, `D` = same with `F_{k+1}` replaced by the diagonal bound
`Σ_{GT}|E∩U|`, `LB` = chain lower bound `pair^k/|U|^{k-1}-2τ₁|U|^k` over
needed `midRep|U|^k`):

* subgroup105: `Rmin=1` (tight, diag pair, `|U|=105`), `Dmin=0.009524=1/105`,
  `LBmin=0`, actual bad `=0` (bound saturates the main term).
* interval50: `Rmin=3.994` (diag), `Dmin=0.1597`, `LBmin=0`, bad `=0`.
* two-intervals: `Rmin≈3.6`, `Dmin=0.1597`, `LBmin=-0.015`, bad ratio `≤0.17`.
* random60 (N=301): `Rmin=3.22→4.20`, `Dmin=0.527→1.113`, `LBmin=-5.15`
  (small pair `|U|=2`), bad ratio `≤0.156`; small `|U|≤4` pairs have
  `Rmin≥16` (not worst — worst is diagonal large pair).
* random80 (N=1009): `Rmin=8.3→11.6`, `Dmin≥1.91`, `LBmin=-2.56`, bad `≤0.19`.

So PairStep holds in all finite models tested, worst at diagonal pairs,
small `Tfin` not worst; but the diagonal chain's lower bound is `≤0` at
worst pairs in *every* family and its step-1 ratio is `<1` in all
structured families. Scaled caution (Sub241b `scaled` model formulas):
for a pure random-like model in the main-term regime
(`k·log(1/α) ≪ log|S|`, which *does* hold at produced scale),
PairStep at diagonal pairs scales like `α^{k-2}` — `<1` for `k≥3` —
while finite random models are outside that regime
(`k·log(1/α) ≳ log|S|`). PairStep at produced random-like `S` is thus
genuinely doubtful without produced Freiman structure entering; the
diagonal chain in any case cannot reach it.

## What is proved here

* §1 (`sum_card_inter_le_Fmass_succ241c`): diagonal step 1,
  `Σ_{y∈GT_k∩U^k}|E_y∩U| ≤ F_{k+1}(U)` (via Sub241b snoc expansion +
  `pairSet_le_sum_ext_snoc241b` + diagonal `|V| ≤ pairSet(V)`).
* §2: all-tuples identity `Σ_{y∈U^k}|E_y∩U| = Σ_{a∈U}|U∩E_a|^k`,
  `Σ_{a∈U}|U∩E_a| = pairSet(U)`, Jensen
  `pairSet(U)^k ≤ |U|^{k-1}Σ_{a∈U}|U∩E_a|^k`, and crude
  `F_k(U) ≤ |S|·|U|^k`.
* §3: combined `pairSet(U)^k ≤ |U|^{k-1}(F_{k+1}(U)+Bad_k(U))` with the
  exact bad mass `Bad241c` defined, and conditional PairStep
  (`PairStep_of_diag_numeric241c`, with KM variant
  `PairStep_of_diag_KM241c` using Sub235 `midRep_ge_KM235` +
  Sub241b `midRep_le_pairSet241b`) under the explicit numeric hypothesis
  `|U|^{k-1}(midRep(U)|U|^k + Bnd) ≤ pairSet(U)^k`, `Bad ≤ Bnd`.
  §4 shows this hypothesis is false in the univ tight case (with
  `Bnd = 2τ₁|U|^k` *and* with `Bnd` = actual bad `=0` after step 1:
  the diagonal input itself is short by `p`).
* §4: univ counterexample, all computed in Lean: `F_k(univ)=p^{k+1}`,
  diagonal sum `=p^{k+1}`, `midRep(univ)=p²`, `pairSet(univ)=p²`,
  `tau1Canon(univ)=p/2`, PairStep equality `p^{k+3}=p^{k+3}`, yet
  diagonal bound `< midRep·|U|^k` and chain numeric closure false.

Exact remaining: PairStep241b itself (full snoc sum, Sub241b §3 route
already insufficient numerically: fibre-midRep ratio `0.77` at random60
`k=1`), plus `hBig237` downstream (unchanged). No per-fibre KM is used
anywhere here.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub239CumRatio
open Erdos787Analytic.Sub238HF235
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub235CliqueKM
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub241cPairstep

set_option maxRecDepth 8192

/-- Pair-set count `pairSet(U) = #{(a,b)∈U² : a+b∈2S}` (real cast;
Sub241b `midRep_le_pairSet241b`/`pairSet_le_sum_ext_snoc241b` form). -/
noncomputable def pairSet241c {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) : ℝ :=
  ((((U ×ˢ U).filter
    (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))

/-- Exact bad mass in the all-tuples-vs-GT split:
`Σ_{y∈U^k∖GT_k}|E_y∩U|`. -/
noncomputable def Bad241c {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) : ℝ :=
  ∑ y ∈ (Fintype.piFinset (fun _ : Fin k => U)).filter
      (fun y => ¬ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k),
    ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ)

/-! ## §1. Diagonal step 1: `Σ_{GT_k∩U^k}|E_y∩U| ≤ F_{k+1}(U)` -/

/-- Diagonal pair bound: `|V| ≤ pairSet(V)` for `V⊆S` (pairs `(a,a)`,
`a+a∈2S`). -/
theorem card_le_pairSet241c {N : ℕ} [NeZero N] {S V : Finset (ZMod N)} (hVS : V ⊆ S) :
    (V.card : ℝ) ≤ pairSet241c S V := by
  classical
  unfold pairSet241c
  have hcard : V.card ≤ (((V ×ˢ V).filter
      (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card) := by
    apply Finset.card_le_card_of_injOn (f := fun a : ZMod N => (a, a))
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha, ha⟩, ?_⟩
      show a + a ∈ Sub38ExtensionEnergy.twoS38 S
      unfold Sub38ExtensionEnergy.twoS38
      exact Finset.mem_image.mpr ⟨a, hVS ha, rfl⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  exact_mod_cast hcard

/-- **Diagonal step 1**: `Σ_{y∈GT_k∩U^k}|E_y∩U| ≤ F_{k+1}(U)`.
Via Sub241b snoc expansion + pair-set bound + diagonal `|V|≤pairSet(V)`.
(Valid but lossy by the average fibre size — §4.) -/
theorem sum_card_inter_le_Fmass_succ241c {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U),
        ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
      ≤ Fmass231 S (k + 1) U := by
  classical
  rw [Erdos787Analytic.Sub241bRatioKM.Fmass_succ_eq241b S U k]
  apply Finset.sum_le_sum
  intro y _
  have hVS : (Sub38ExtensionEnergy.extSet38 S k y ∩ U) ⊆ S :=
    Finset.Subset.trans Finset.inter_subset_left
      (Sub38ExtensionEnergy.extSet38_subset S k y)
  exact le_trans (card_le_pairSet241c hVS)
    (Erdos787Analytic.Sub241bRatioKM.pairSet_le_sum_ext_snoc241b S U y)

/-! ## §2. All-tuples identity, Jensen, crude `F_k` bound -/

/-- **All-tuples identity**: `Σ_{y∈U^k}|E_y∩U| = Σ_{a∈U}|U∩E_a|^k`
(`U⊆S`; `E_a` = level-1 fibre). Double count over `a∈E_y∩U`. -/
theorem sum_card_inter_all_eq241c {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) (k : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
        ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
      = ∑ a ∈ U, (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) ^ k := by
  classical
  have hcard1 : ∀ y : Fin k → ZMod N,
      ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ)
        = ∑ a ∈ U, (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) := by
    intro y
    have hfilter : U.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S k y)
        = Sub38ExtensionEnergy.extSet38 S k y ∩ U := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    calc ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ)
        = (((U.filter (fun a => a ∈ Sub38ExtensionEnergy.extSet38 S k y)).card : ℕ) : ℝ) := by
          rw [hfilter]
      _ = ∑ a ∈ U, (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) := by
          rw [Finset.card_filter]
          push_cast
          rfl
  calc (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
          ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
      = ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U), ∑ a ∈ U,
          (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hcard1 y)
    _ = ∑ a ∈ U, ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
          (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ U, (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) ^ k := by
        apply Finset.sum_congr rfl
        intro a haU
        have hfiltereq : (Fintype.piFinset (fun _ : Fin k => U)).filter
              (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S k y)
            = Fintype.piFinset
              (fun _ : Fin k => U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)) := by
          ext y
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_inter,
            Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
          constructor
          · rintro ⟨hyU, -, hstep⟩
            intro j
            refine ⟨hyU j, hUS (hyU j), fun t => ?_⟩
            have h := hstep j
            rw [add_comm (y j) a] at h
            exact h
          · intro hy
            refine ⟨fun j => (hy j).1, hUS haU, fun j => ?_⟩
            have h := (hy j).2.2 0
            rw [add_comm a (y j)] at h
            exact h
        calc (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
              (if a ∈ Sub38ExtensionEnergy.extSet38 S k y then (1 : ℝ) else 0))
            = ((((Fintype.piFinset (fun _ : Fin k => U)).filter
                (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S k y)).card : ℕ) : ℝ) := by
              rw [Finset.card_filter]
              push_cast
              rfl
          _ = (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) ^ k := by
              rw [hfiltereq, Fintype.card_piFinset]
              push_cast
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `Σ_{a∈U}|U∩E_a| = pairSet(U)` (`U⊆S`; double count). -/
theorem sum_inter_Ecard_eq_pairSet241c {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) :
    (∑ a ∈ U, (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)))
      = pairSet241c S U := by
  classical
  have h1 : ∀ a ∈ U, U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)
      = U.filter (fun b => a + b ∈ Sub38ExtensionEnergy.twoS38 S) := by
    intro a _
    ext b
    simp only [Finset.mem_inter, Finset.mem_filter,
      Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
    constructor
    · rintro ⟨hbU, -, hb⟩
      exact ⟨hbU, hb 0⟩
    · rintro ⟨hbU, hb⟩
      exact ⟨hbU, hUS hbU, fun _ => hb⟩
  unfold pairSet241c
  rw [Finset.sum_congr rfl (fun a ha => by rw [h1 a ha])]
  have hcount : (∑ a ∈ U, (((U.filter
          (fun b => a + b ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)))
      = ((((U ×ˢ U).filter
          (fun q => q.1 + q.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.card_filter]
    push_cast
    rfl
  exact hcount

/-- **Jensen**: `pairSet(U)^k ≤ |U|^{k-1}·Σ_{a∈U}|U∩E_a|^k` (`k≥1`). -/
theorem pow_pairSet_le241c {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) {k : ℕ} (hk : 1 ≤ k) :
    (pairSet241c S U) ^ k
      ≤ (U.card : ℝ) ^ (k - 1)
        * ∑ a ∈ U, (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) ^ k := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hJ := Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214 U
    (fun a => (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)))
    (fun _ _ => Nat.cast_nonneg _) m
  rw [sum_inter_Ecard_eq_pairSet241c hUS] at hJ
  simpa using hJ

/-- Crude bound `F_k(U) ≤ |S|·|U|^k` (all tuples, `|E_y|≤|S|`). -/
theorem Fmass_le_card_pow241c {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) :
    Fmass231 S k U ≤ (S.card : ℝ) * (U.card : ℝ) ^ k := by
  classical
  have hsub : (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U)
      ⊆ Fintype.piFinset (fun _ : Fin k => U) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact (Finset.mem_filter.mp hy).2
  calc Fmass231 S k U
      = ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) := rfl
    _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
          ((Sub38ExtensionEnergy.extSet38 S k y).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ _y ∈ Fintype.piFinset (fun _ : Fin k => U), (S.card : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S k y)
    _ = (S.card : ℝ) * (U.card : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        push_cast
        ring

/-! ## §3. Combined diagonal chain and conditional PairStep -/

set_option maxHeartbeats 1600000 in
/-- All-tuples sum splits as GT part + exact bad mass `Bad241c`. -/
theorem sum_all_eq_GT_add_bad241c {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
        ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
      = (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
        + Bad241c S U k := by
  classical
  have hset : (Fintype.piFinset (fun _ : Fin k => U)).filter
        (fun y => y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
      = (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
          (fun y => ∀ j, y j ∈ U) := by
    ext y
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not
    (Fintype.piFinset (fun _ : Fin k => U))
    (fun y => y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k)
    (fun y => ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
  rw [hset] at h
  unfold Bad241c
  exact h.symm

set_option maxHeartbeats 1600000 in
/-- **Combined diagonal-chain inequality**:
`pairSet(U)^k ≤ |U|^{k-1}·(F_{k+1}(U) + Bad_k(U))` (`U⊆S`, `k≥1`).
Jensen + all-tuples identity + §1 diagonal step. -/
theorem pairSet_pow_le241c {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) {k : ℕ} (hk : 1 ≤ k) :
    (pairSet241c S U) ^ k
      ≤ (U.card : ℝ) ^ (k - 1) * (Fmass231 S (k + 1) U + Bad241c S U k) := by
  classical
  calc (pairSet241c S U) ^ k
      ≤ (U.card : ℝ) ^ (k - 1)
          * ∑ a ∈ U, (((U ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) ^ k :=
        pow_pairSet_le241c hUS hk
    _ = (U.card : ℝ) ^ (k - 1)
          * ∑ y ∈ Fintype.piFinset (fun _ : Fin k => U),
              ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ) := by
        rw [sum_card_inter_all_eq241c hUS k]
    _ = (U.card : ℝ) ^ (k - 1)
          * ((∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
                (fun y => ∀ j, y j ∈ U),
              ((Sub38ExtensionEnergy.extSet38 S k y ∩ U).card : ℝ))
            + Bad241c S U k) := by
        rw [sum_all_eq_GT_add_bad241c S U k]
    _ ≤ (U.card : ℝ) ^ (k - 1) * (Fmass231 S (k + 1) U + Bad241c S U k) := by
        have hstep := sum_card_inter_le_Fmass_succ241c S U k
        have hnn : (0 : ℝ) ≤ (U.card : ℝ) ^ (k - 1) :=
          pow_nonneg (Nat.cast_nonneg _) _
        have hmul := mul_le_mul_of_nonneg_left
          (add_le_add_right hstep (Bad241c S U k)) hnn
        linarith [hmul]

/-- **Conditional PairStep at `U` from the diagonal chain**: under the
exact bad bound `Bad_k(U) ≤ Bnd` and the numeric closure
`|U|^{k-1}·(midRep(U)·|U|^k + Bnd) ≤ pairSet(U)^k`, PairStep at `U` holds
(`k≥1`, `U⊆S`). §4 shows the numeric closure is false in the univ tight
case even with `Bnd` = actual bad mass, because step 1 loses `|S|`. -/
theorem PairStep_of_diag_numeric241c {N : ℕ} [NeZero N] {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) (hSpos : 0 < S.card) {k : ℕ} (hk : 1 ≤ k) {Bnd : ℝ}
    (hBad : Bad241c S U k ≤ Bnd)
    (hnum : (U.card : ℝ) ^ (k - 1)
        * (Sub44Propagation.midRepSum44 U * (U.card : ℝ) ^ k + Bnd)
      ≤ (pairSet241c S U) ^ k) :
    Sub44Propagation.midRepSum44 U * Fmass231 S k U
      ≤ (S.card : ℝ) * Fmass231 S (k + 1) U := by
  classical
  by_cases hU0 : U.card = 0
  · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
    have hF0 : Fmass231 S k U = 0 := by
      unfold Fmass231
      have hempty : (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U) = ∅ := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨-, hy⟩
          have h0 := hy ⟨0, by omega⟩
          rw [hUempty] at h0
          simp at h0
        · intro hy
          simp at hy
      rw [hempty]
      simp
    rw [hF0, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Erdos787Analytic.Sub241bRatioKM.Fmass231_nonneg241b S U (k + 1))
  · have hUpos : (0 : ℝ) < (U.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hU0
    have h1 := pairSet_pow_le241c hUS hk
    have hBadle : (U.card : ℝ) ^ (k - 1) * (Fmass231 S (k + 1) U + Bad241c S U k)
        ≤ (U.card : ℝ) ^ (k - 1) * (Fmass231 S (k + 1) U + Bnd) :=
      mul_le_mul_of_nonneg_left (by linarith [hBad])
        (pow_nonneg hUpos.le _)
    have hle : (U.card : ℝ) ^ (k - 1)
          * (Sub44Propagation.midRepSum44 U * (U.card : ℝ) ^ k + Bnd)
        ≤ (U.card : ℝ) ^ (k - 1) * (Fmass231 S (k + 1) U + Bnd) :=
      le_trans hnum (le_trans h1 hBadle)
    rw [mul_add, mul_add] at hle
    have hmid_le : Sub44Propagation.midRepSum44 U * (U.card : ℝ) ^ k
        ≤ Fmass231 S (k + 1) U :=
      le_of_mul_le_mul_left (le_of_add_le_add_right hle) (pow_pos hUpos _)
    calc Sub44Propagation.midRepSum44 U * Fmass231 S k U
        ≤ Sub44Propagation.midRepSum44 U * ((S.card : ℝ) * (U.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (Fmass_le_card_pow241c S U k)
            (Sub235CliqueKM.midRepSum44_nonneg235 U)
      _ = (S.card : ℝ)
            * (Sub44Propagation.midRepSum44 U * (U.card : ℝ) ^ k) := by ring
      _ ≤ (S.card : ℝ) * Fmass231 S (k + 1) U :=
          mul_le_mul_of_nonneg_left hmid_le (Nat.cast_nonneg _)

/-- **KM form of the conditional PairStep**: with `KMInput230 C` supplying
`pairSet(U) ≥ midRep(U) ≥ |U|²·exp(-C(log(2N/|U|))¹²)`
(Sub241b `midRep_le_pairSet241b` + Sub235 `midRep_ge_KM235`), the numeric
hypothesis may be stated directly in terms of the KM loss. -/
theorem PairStep_of_diag_KM241c {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {N : ℕ} [NeZero N] (hNodd : Odd N) {S U : Finset (ZMod N)}
    (hUS : U ⊆ S) (hSpos : 0 < S.card) {k : ℕ} (hk : 1 ≤ k) {Bnd : ℝ}
    (hBad : Bad241c S U k ≤ Bnd)
    (hnum : (U.card : ℝ) ^ (k - 1)
        * (Sub44Propagation.midRepSum44 U * (U.card : ℝ) ^ k + Bnd)
      ≤ ((U.card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12))) ^ k) :
    Sub44Propagation.midRepSum44 U * Fmass231 S k U
      ≤ (S.card : ℝ) * Fmass231 S (k + 1) U := by
  classical
  have hKMmid := Sub235CliqueKM.midRep_ge_KM235 hKM U
  have hmidle := Erdos787Analytic.Sub241bRatioKM.midRep_le_pairSet241b hNodd hUS
  have hpow : ((U.card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12))) ^ k
      ≤ (pairSet241c S U) ^ k := by
    have hnn1 : (0 : ℝ) ≤ (U.card : ℝ) ^ 2
        * Real.exp (-(C * (Real.log (2 * (N : ℝ) / (U.card : ℝ))) ^ 12)) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hnn2 : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 U :=
      Sub235CliqueKM.midRepSum44_nonneg235 U
    exact le_trans (pow_le_pow_left₀ hnn1 hKMmid k)
      (pow_le_pow_left₀ hnn2 hmidle k)
  exact PairStep_of_diag_numeric241c hUS hSpos hk hBad (le_trans hnum hpow)

/-! ## §4. Univ counterexample: the diagonal chain cannot close

`S = U = univ ⊆ ZMod p`, `p` prime `≠2`. Every step of the chain except
step 1 is tight here (Jensen equality, crude `F_k` bound equality, actual
bad mass `=0`); step 1 loses exactly the factor `p`. -/

/-- Doubling is surjective on `ZMod p` (`p` prime `≠2`, via injectivity). -/
theorem exists_add_self_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (t : ZMod p) :
    ∃ z : ZMod p, z + z = t := by
  have hpprime : p.Prime := Fact.out
  have hpodd : Odd p := hpprime.odd_of_ne_two hp2
  have hinj : Function.Injective (fun z : ZMod p => z + z) :=
    fun a b h => injective_add_self_of_odd hpodd h
  exact (Finite.surjective_of_injective hinj) t

/-- `twoS38 univ = univ` in `ZMod p`. -/
theorem twoS38_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Sub38ExtensionEnergy.twoS38 (Finset.univ : Finset (ZMod p)) = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true]
  unfold Sub38ExtensionEnergy.twoS38
  obtain ⟨z, hz⟩ := exists_add_self_univ241c hp2 t
  exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩

/-- `extSet38 univ k y = univ` for every `y`. -/
theorem extSet38_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (y : Fin k → ZMod p) :
    Sub38ExtensionEnergy.extSet38 (Finset.univ : Finset (ZMod p)) k y = Finset.univ := by
  ext a
  simp only [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS, Finset.mem_univ,
    true_and, iff_true]
  intro _
  rw [twoS38_univ241c hp2]
  exact Finset.mem_univ _

/-- For `S=U=univ`, the GT filter is all tuples: `GT_k∩univ^k = univ^k`. -/
theorem GT_filter_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    (goodTuples (Sub31ZModConfig.midpointGoodPred (Finset.univ : Finset (ZMod p))) k).filter
        (fun y => ∀ j : Fin k, y j ∈ (Finset.univ : Finset (ZMod p)))
      = Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (ZMod p))) := by
  ext y
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, hyU⟩
    exact hyU
  · intro hyU
    refine ⟨?_, hyU⟩
    apply Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
      (fun i => Finset.mem_univ _)
    intro i j _
    obtain ⟨z, hz⟩ := exists_add_self_univ241c hp2 (y i + y j)
    exact ⟨z, Finset.mem_univ z, hz.symm⟩

/-- `F_k(univ) = p^{k+1}` for `S=U=univ`. -/
theorem Fmass_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    Fmass231 (Finset.univ : Finset (ZMod p)) k (Finset.univ : Finset (ZMod p))
      = (p : ℝ) ^ (k + 1) := by
  classical
  unfold Fmass231
  rw [GT_filter_univ241c hp2 k]
  have hterm : ∀ y ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (ZMod p))),
      ((Sub38ExtensionEnergy.extSet38 (Finset.univ : Finset (ZMod p)) k y).card : ℝ)
        = (p : ℝ) := by
    intro y _
    rw [extSet38_univ241c hp2 k y, Finset.card_univ, ZMod.card p]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, ZMod.card p,
    Fintype.card_fin]
  push_cast
  rw [pow_succ', mul_comm]

/-- Diagonal sum at univ: `Σ_{y∈GT_k}|E_y∩univ| = p^{k+1}` (same as `F_k`). -/
theorem diagSum_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred (Finset.univ : Finset (ZMod p))) k).filter
        (fun y => ∀ j : Fin k, y j ∈ (Finset.univ : Finset (ZMod p))),
        ((Sub38ExtensionEnergy.extSet38 (Finset.univ : Finset (ZMod p)) k y
          ∩ (Finset.univ : Finset (ZMod p))).card : ℝ))
      = (p : ℝ) ^ (k + 1) := by
  classical
  rw [GT_filter_univ241c hp2 k]
  have hterm : ∀ y ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (ZMod p))),
      ((Sub38ExtensionEnergy.extSet38 (Finset.univ : Finset (ZMod p)) k y
        ∩ (Finset.univ : Finset (ZMod p))).card : ℝ) = (p : ℝ) := by
    intro y _
    rw [extSet38_univ241c hp2 k y, Finset.inter_univ, Finset.card_univ, ZMod.card p]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, ZMod.card p,
    Fintype.card_fin]
  push_cast
  rw [pow_succ', mul_comm]

/-- `midRepSum44 univ = p²` in `ZMod p`. -/
theorem midRep_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Sub44Propagation.midRepSum44 (Finset.univ : Finset (ZMod p)) = (p : ℝ) ^ 2 := by
  classical
  have hpprime : p.Prime := Fact.out
  have hpodd : Odd p := hpprime.odd_of_ne_two hp2
  have hfilter : ((Finset.univ ×ˢ Finset.univ).filter
        (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ (Finset.univ : Finset (ZMod p))))
      = Finset.univ ×ˢ Finset.univ :=
    Finset.filter_true_of_mem (fun q _ => Finset.mem_univ _)
  rw [Sub56PairEnergyDirect.midRepSum44_eq_pairEnergy38_zero hpodd
      (y := (0 : Fin 0 → ZMod p)),
    Erdos787Analytic.Sub237HFNum.pairEnergy38_eq_card236,
    Sub38ExtensionEnergy.extSet38_zero, twoS38_univ241c hp2,
    hfilter, Finset.card_product, Finset.card_univ, ZMod.card p]
  push_cast
  ring

/-- `pairSet(univ) = p²` in `ZMod p`. -/
theorem pairSet_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    pairSet241c (Finset.univ : Finset (ZMod p)) (Finset.univ : Finset (ZMod p))
      = (p : ℝ) ^ 2 := by
  classical
  have hfilter : ((Finset.univ ×ˢ Finset.univ).filter
        (fun q : ZMod p × ZMod p => q.1 + q.2 ∈ (Finset.univ : Finset (ZMod p))))
      = Finset.univ ×ˢ Finset.univ :=
    Finset.filter_true_of_mem (fun q _ => Finset.mem_univ _)
  unfold pairSet241c
  rw [twoS38_univ241c hp2, hfilter,
    Finset.card_product, Finset.card_univ, ZMod.card p]
  push_cast
  ring

/-- `tau1Canon(univ) = p/2` in `ZMod p`. -/
theorem tau1Canon_univ241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Sub57FinalAssembly.tau1Canon (Finset.univ : Finset (ZMod p)) = (p : ℝ) / 2 := by
  classical
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hdef : Sub57FinalAssembly.tau1Canon (Finset.univ : Finset (ZMod p))
      = Sub44Propagation.midRepSum44 (Finset.univ : Finset (ZMod p))
        / (2 * ((Finset.univ : Finset (ZMod p)).card : ℝ)) := rfl
  rw [hdef, midRep_univ241c hp2, Finset.card_univ, ZMod.card p]
  push_cast
  field_simp

/-- PairStep at univ is an equality: `p²·p^{k+1} = p·p^{k+2}`. -/
theorem univ_PairStep_eq241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    Sub44Propagation.midRepSum44 (Finset.univ : Finset (ZMod p))
        * Fmass231 (Finset.univ : Finset (ZMod p)) k (Finset.univ : Finset (ZMod p))
      = ((Finset.univ : Finset (ZMod p)).card : ℝ)
        * Fmass231 (Finset.univ : Finset (ZMod p)) (k + 1) (Finset.univ : Finset (ZMod p)) := by
  rw [midRep_univ241c hp2, Fmass_univ241c hp2 k, Fmass_univ241c hp2 (k + 1),
    Finset.card_univ, ZMod.card p]
  push_cast
  have e1 : (p : ℝ) ^ 2 * (p : ℝ) ^ (k + 1) = (p : ℝ) ^ (k + 3) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (p : ℝ) * (p : ℝ) ^ (k + 1 + 1) = (p : ℝ) ^ (k + 3) := by
    have hexp : (k + 1 + 1) + 1 = k + 3 := by omega
    rw [← pow_succ', hexp]
  rw [e1, e2]

/-- **Diagonal insufficiency at univ**: the diagonal sum `p^{k+1}` is
strictly below the `midRep(U)·|U|^k = p^{k+2}` required by PairStep via
the crude `F_k` bound (`k≥1`). Step 1 of the chain loses exactly `p`. -/
theorem univ_diag_insufficient241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred (Finset.univ : Finset (ZMod p))) k).filter
        (fun y => ∀ j : Fin k, y j ∈ (Finset.univ : Finset (ZMod p))),
        ((Sub38ExtensionEnergy.extSet38 (Finset.univ : Finset (ZMod p)) k y
          ∩ (Finset.univ : Finset (ZMod p))).card : ℝ))
      < Sub44Propagation.midRepSum44 (Finset.univ : Finset (ZMod p))
          * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ k := by
  have hpprime : p.Prime := Fact.out
  have hp1R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.one_lt
  rw [diagSum_univ241c hp2 k, midRep_univ241c hp2, Finset.card_univ, ZMod.card p]
  push_cast
  have e : (p : ℝ) ^ 2 * (p : ℝ) ^ k = (p : ℝ) ^ (k + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e]
  exact pow_lt_pow_right₀ hp1R (by omega)

/-- **Chain numeric closure is false at univ**: with
`Bnd = 2τ₁|U|^k` (the prompt's τ-bad bound value),
`|U|^{k-1}(midRep·|U|^k + Bnd) = p^{2k+1}+p^{2k} > p^{2k} = pairSet^k`. -/
theorem univ_chain_numeric_false241c {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ (((Finset.univ : Finset (ZMod p)).card : ℝ) ^ (k - 1)
        * (Sub44Propagation.midRepSum44 (Finset.univ : Finset (ZMod p))
            * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ k
          + 2 * Sub57FinalAssembly.tau1Canon (Finset.univ : Finset (ZMod p))
            * ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ k)
      ≤ (pairSet241c (Finset.univ : Finset (ZMod p))
          (Finset.univ : Finset (ZMod p))) ^ k) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  rw [midRep_univ241c hp2, tau1Canon_univ241c hp2, pairSet_univ241c hp2,
    Finset.card_univ, ZMod.card p]
  push_cast
  have e1 : (p : ℝ) ^ (k - 1) * ((p : ℝ) ^ 2 * (p : ℝ) ^ k) = (p : ℝ) ^ (2 * k + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have e2 : (p : ℝ) ^ (k - 1) * (2 * ((p : ℝ) / 2) * (p : ℝ) ^ k) = (p : ℝ) ^ (2 * k) := by
    have h2p : (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) := by ring
    have hrw : (2 : ℝ) * ((p : ℝ) / 2) * (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ k := by
      rw [h2p]
    rw [hrw, ← pow_succ', ← pow_add]
    congr 1
    omega
  have e3 : ((p : ℝ) ^ 2) ^ k = (p : ℝ) ^ (2 * k) := by
    rw [← pow_mul]
  rw [mul_add, e1, e2, e3]
  intro hle
  have hpos1 : (0 : ℝ) < (p : ℝ) ^ (2 * k + 1) := pow_pos hpposR _
  linarith [hle, hpos1]

end Erdos787Analytic.Sub241cPairstep

#print axioms Erdos787Analytic.Sub241cPairstep.card_le_pairSet241c
#print axioms Erdos787Analytic.Sub241cPairstep.sum_card_inter_le_Fmass_succ241c
#print axioms Erdos787Analytic.Sub241cPairstep.sum_card_inter_all_eq241c
#print axioms Erdos787Analytic.Sub241cPairstep.sum_inter_Ecard_eq_pairSet241c
#print axioms Erdos787Analytic.Sub241cPairstep.pow_pairSet_le241c
#print axioms Erdos787Analytic.Sub241cPairstep.Fmass_le_card_pow241c
#print axioms Erdos787Analytic.Sub241cPairstep.sum_all_eq_GT_add_bad241c
#print axioms Erdos787Analytic.Sub241cPairstep.pairSet_pow_le241c
#print axioms Erdos787Analytic.Sub241cPairstep.PairStep_of_diag_numeric241c
#print axioms Erdos787Analytic.Sub241cPairstep.PairStep_of_diag_KM241c
#print axioms Erdos787Analytic.Sub241cPairstep.exists_add_self_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.twoS38_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.extSet38_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.GT_filter_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.Fmass_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.diagSum_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.midRep_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.pairSet_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.tau1Canon_univ241c
#print axioms Erdos787Analytic.Sub241cPairstep.univ_PairStep_eq241c
#print axioms Erdos787Analytic.Sub241cPairstep.univ_diag_insufficient241c
#print axioms Erdos787Analytic.Sub241cPairstep.univ_chain_numeric_false241c
