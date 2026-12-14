import Erdos787Analytic.Sub490Weighted
import Erdos787Analytic.Sub253UniformHno
import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.Sub250GapFibre
import Erdos787Analytic.Sub412KMFinal

/-!
# Sub484 (gap): `GapFibre247` at produced tuples — what `ThresholdData.hno` +
KM level-0 give, a formalised `lam = 1` counterexample (general `S`), and the
corrected loss form `GapFibre250loss ((Dd kf)^C0)`, `C0 ≤ 200`, closing the
Sub490 chain (exponent checked via `hlogJ`).

Scratch only: `C:\Temp\opencode\sub484_gap.lean` (+ `.md` report).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub484_gap.lean` (retry once). No `sorry`.
Namespace `Erdos787Analytic.Sub496Gap`.

## Exact `GapFibre247` (Sub247Pairstep:341-351, quoted in §0)

`GapFibre247 S`: ∀ good pairs `p ∈ (S×ˢS).filter (p.1+p.2 ∈ twoS38 S)`,
∀ `1 ≤ k < kf`, `(S.card:ℝ) < midRepSum44 (Tfin225 S p.1 p.2)` →
`midRepSum44 (T_p) * Fmass231 S k (T_p) ≤
  (S.card:ℝ) * Σ_{y ∈ GT_k, ∀j, y j ∈ T_p} pairSet241c S (E_y ∩ T_p)`
where `T_p = Tfin225 S p.1 p.2 = E_{p.1} ∩ E_{p.2}` (level-1 fibres),
`2S = twoS38 S = {z+z : z ∈ S}` (diagonal doubles), `E_y = extSet38 S k y`.

## Verdicts (details in the `.md`)

1. **What `hno` gives (§1, proved by citation of Sub253/Sub252):**
   at a produced tuple, for `A ⊆ X''`, `|A|²/(2kf) − |A| ≤ yPairCount A Y`
   (distinct `Y`-pairs), but those `Y`-pairs are **disjoint** from the
   `2X''`-pairs counted by `intPairCount X'' A = pairSet241c S V`
   (`V` the `f`-image of `A`, Sub252 Freiman transfer), because
   `∀a ∈ Xp, a+a ∉ Y` (`yPair_filter_disjoint_intPair253`).  Hence `hno`
   gives *no* lower bound on any `pairSet(E_y ∩ T_p)` term in `GapFibre247`;
   the missing input is exactly a `Y`-to-`2X''` transfer / uniform
   fibre-pair equidistribution.  KM level-0 (`KMInput230le265`, Sub412
   unconditional) supplies only `exp(−C·ℓ¹²)`-precision pair bounds
   (Sub490 §4: `o(α^M)` for every fixed `M`), far below the `α^{O(1)}`
   precision `lam = 1` needs.
2. **Formalised counterexample to bare `GapFibre247` (§5):**
   `S7 = {0,1,2,4} ⊆ ZMod 7`, `kf = 5`, gap pair `p = (0,0)`, `k = 1`:
   `midRep = 10`, `F_1 = 10`, `Σ pairSet = 22`, so `100 ≤ 88` is false
   (`D2₁ = 22/25`).  And `S7` is **not** a Freiman-2 image of any
   `X'' ⊆ ℤ` (the relations `0+2=1+1`, `0+4=2+2`, `4+4=0+1` in `ZMod 7`
   force equal lifts), so bare `GapFibre247` cannot be proved from
   ZMod-side data alone; liftability/produced structure is essential.
   Python search (report): exhaustive `A ⊆ [0,8]`, `N = 19` (Freiman cast):
   min `D2_k (k ≤ 3)` over gap pairs `= 235/184 > 1`; random integer sets:
   min `D2 ≈ 1.8–2.7`; `ℓ = 512, β = 0.5`: min `D2 ≈ 2.01` (`k ≤ 7`).
   No small liftable (produced-type) counterexample exists; whether
   `lam = 1` holds for all liftable `S` is open in-tree.
3. **Corrected weaker sufficient form (§2–§4, proved):**
   `GapFibre250loss lam` with `lam = (Dd kf)^C0`, `C0 ≤ 200`, plus
   `FirstMoment247` + `HNum1_483` (Sub490 package names) + `KMInput230le265`
   (Sub412) + budgets closes the Sub490 chain to `WeightedAt kf`
   (`weightedAt484_of_package`, `exists_C_kf0_weightedAt484`): levels
   `r ≥ 2` via Sub250 loss telescope + margin (`ScaleMargin250`/
   `HNumMargin250`, KM-free given `hBig237` from Sub490 `le265` port) with
   the level lemma ported to `le265` (§2); level `r = 1` via Sub490's
   `le265` level lemma + `HNum1_483` + exact `HF235` level 1.
   Exponent check (§3): `hlogJ` for `lam` follows from
   `Real.log lam ≤ 300·kf` (proved), and for `lam = (Dd kf)^C0`, `C0 ≤ 200`:
   `log lam ≤ 50000·log kf + 140000 ≤ 300·kf` eventually
   (`log Dd ≤ 250·log kf + 700`, Sub252), `kf ≥ kf0` explicit in the proof.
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
open Erdos787Analytic.Sub247Pairstep
open Erdos787Analytic.Sub209Hp1Prod
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub496Gap

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Exact statements quoted -/

/-- **`GapFibre247` quoted** (Sub247Pairstep:341-351): the `D2` fibre-pair
input, needed only at gap pairs `midRep(T_p) > |S|`. -/
theorem gapFibre247_spec484 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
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

/-- **`ThresholdData` fields** (`Sub39FinalAssembly.ThresholdData`, field
names used below: `hno` = field 6, `hnear`, `hdiff`, `hdle`, `hraw`,
`hkbig`). -/
theorem thresholdData_fields484 {kf : ℕ} {X Y : Finset ℤ} {d : ℕ}
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d) :
    0 < kf ∧ X ⊆ Y ∧ (0 : ℤ) ∉ Y ∧ 3 * kf ≤ X.card ∧ 0 < Y.card ∧
      (∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
      ((Y.card : ℝ) ≤ (1 + 1 / (kf : ℝ) ^ 29) * (X.card : ℝ)) ∧
      (Y \ X).card ≤ d ∧
      ((d : ℝ) ≤ (Y.card : ℝ) - (X.card : ℝ)) ∧
      (((3 * (kf : ℝ)) + (d : ℝ))
          * (400 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 28 * 144 ≤ (X.card : ℝ)) ∧
      ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (kf : ℝ)) :=
  hdata

/-- `ThresholdData.hno` extracted: every `kf`-subset `K ⊆ X` contains
distinct `a ≠ b` with `a + b ∈ Y`. -/
theorem hno_of_threshold484 {kf : ℕ} {X Y : Finset ℤ} {d : ℕ}
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d) :
    ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y := by
  obtain ⟨_hkpos, _hXY, _h0Y, _hV, _hYpos, hno, _hnear, _hdiff, _hdle,
    _hraw, _hkbig⟩ := hdata
  exact hno

/-- `GapFibre250loss 1` is exactly `GapFibre247` (Sub250 loss form at
`lam = 1`): the corrected form below is a genuine weakening for `lam > 1`. -/
theorem gapFibre250loss_one_iff484 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    Erdos787Analytic.Sub250GapFibre.GapFibre250loss (kf := kf) 1 S ↔
      GapFibre247 (kf := kf) S := by
  simp only [Erdos787Analytic.Sub250GapFibre.GapFibre250loss, GapFibre247, one_mul]

/-! ## §1. What `hno` gives at produced tuples — and what it does not -/

/-- **Step 1 at produced tuples** (Sub253 `yPair_lower_produced253`):
`hno` gives a lower bound on distinct `Y`-pairs in every `A ⊆ X''`. -/
theorem yPair_lower_produced484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {A : Finset ℤ} (hA : A ⊆ X'') :
    (A.card : ℝ) ^ 2 / (2 * (kf : ℝ)) - (A.card : ℝ)
      ≤ Erdos787Analytic.Sub253UniformHno.yPairCount253 A Y :=
  Erdos787Analytic.Sub253UniformHno.yPair_lower_produced253 hprod hA

/-- **Large-`A` form**: `4kf ≤ |A|` gives `|A|²/(4kf) ≤ yPairCount A Y`. -/
theorem yPair_lower_large_produced484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {A : Finset ℤ} (hA : A ⊆ X'')
    (hlarge : 4 * (kf : ℝ) ≤ (A.card : ℝ)) :
    (A.card : ℝ) ^ 2 / (4 * (kf : ℝ))
      ≤ Erdos787Analytic.Sub253UniformHno.yPairCount253 A Y := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, _hXpdiag, _hXpne,
    _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  obtain ⟨hkpos, _hXY, _h0Y, _h3k, _hYpos, hno, _hnear, _hdiff, _hdle,
    _hraw, _hkbig⟩ := hdata
  have hAX : A ⊆ X :=
    (hA.trans hXsub).trans (hXpsub.trans Finset.inter_subset_right)
  exact Erdos787Analytic.Sub253UniformHno.yPair_lower_large253 hkpos hAX hno hlarge

/-- **Disjointness (the obstruction):** at a produced tuple the distinct
`Y`-pairs counted above are disjoint from the `2X''`-pairs counted by
`intPairCount`, because `∀a ∈ Xp, a+a ∉ Y`
(Sub253 `yPair_filter_disjoint_intPair253`). -/
theorem yPair_disjoint_intPair_produced484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {A : Finset ℤ} (hA : A ⊆ X'') :
    Disjoint ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y))
      ((A ×ˢ A).filter
        (fun p => p.1 + p.2 ∈ X''.image (fun z => z + z))) := by
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, hXpdiag, _hXpne,
    _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, _hNodd⟩ := hprod
  exact Erdos787Analytic.Sub253UniformHno.yPair_filter_disjoint_intPair253
    (hA.trans hXsub) hXsub hXpdiag

/-- **Freiman transfer of the `2X''`-pairs** (Sub252
`pairSet_eq_intPairCount_preimage252` at a produced tuple): for
`V ⊆ S = X''.image f`, `pairSet241c S V = intPairCount X'' A` for the
preimage `A`.  Hence every term in the `GapFibre247` right-hand side
counts `2X''`-pairs — exactly the pairs disjoint from the `hno` pairs. -/
theorem pairSet_eq_intPairCount_produced484 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {V : Finset (ZMod N)} (hVS : V ⊆ X''.image f) :
    pairSet241c (X''.image f) V
        = Erdos787Analytic.Sub252MainTerm.intPairCount X''
            (X''.filter (fun a => f a ∈ V))
      ∧ (V.card : ℝ)
        = (((X''.filter (fun a => f a ∈ V)).card : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _, _⟩ := hprod
  exact Erdos787Analytic.Sub252MainTerm.pairSet_eq_intPairCount_preimage252 hf hVS

/-! ## §2. Level lemma with loss, ported to `KMInput230le265` -/

/-- **Level bound at `r ≥ 2` from HF-loss + HNum-margin + KM** (`le265`
port of Sub250 `avgPairWeak_level250`: the only KM use is the per-pair
bound, replaced by Sub490 `midRep_ge_KM483`). -/
theorem avgPairWeak_level_loss484 {C lam : ℝ}
    (hKM : KMInput230le265 C) (hlam : 1 ≤ lam)
    {kf N : ℕ} [NeZero N] (hNodd : Odd N) {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hGap : Erdos787Analytic.Sub250GapFibre.GapFibre250loss lam (kf := kf) S)
    (r : ℕ) (hr2 : 2 ≤ r) (hrkf : r < kf)
    (hHNumJ : lam ^ (r - 1)
          * (Sub44Propagation.tau44 τ₁ K r
              * (∑ p ∈ (S ×ˢ S).filter
                  (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
                  (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
            + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
                * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
                * (S.card : ℝ) ^ 2)
        ≤ (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
              * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                  / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
          / (S.card : ℝ) ^ (r - 1)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hperKM : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r
        ≤ Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r := by
    intro p _
    refine pow_le_pow_left₀ ?_
      (Erdos787Analytic.Sub490Weighted.midRep_ge_KM483 hKM (Tfin225 S p.1 p.2)) r
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsumKM := Finset.sum_le_sum hperKM
  have hFloss := Erdos787Analytic.Sub250GapFibre.HF235loss250_of_gapLoss250
    hNodd hlam S hGap r (by omega) hrkf
  have hdivle : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)
      ≤ lam ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Fmass231 S r (Tfin225 S p.1 p.2) := by
    rw [div_le_iff₀ (pow_pos hsposR _)]
    have heq : (lam ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Fmass231 S r (Tfin225 S p.1 p.2))
        * (S.card : ℝ) ^ (r - 1)
      = (lam * (S.card : ℝ)) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Fmass231 S r (Tfin225 S p.1 p.2) := by
      rw [mul_pow]
      ring
    rw [heq]
    exact le_trans hsumKM hFloss
  have hMass : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Fmass231 S r (Tfin225 S p.1 p.2) :=
    le_of_mul_le_mul_left (le_trans hHNumJ hdivle)
      (pow_pos (lt_of_lt_of_le one_pos hlam) _)
  exact Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Fmass231 hSpos
    hτ₁pos hKpos r (by omega) hMass

/-! ## §3. Exponent check: `hlogJ` for `lam = (Dd kf)^C0`, `C0 ≤ 200` -/

/-- `log ((Dd kf)^C0) ≤ 50000·log kf + 140000` for `C0 ≤ 200`, `2 ≤ kf`
(Sub252 `log_Dd_le252`: `log (Dd kf) ≤ 250·log kf + 700`). -/
theorem log_Dd_pow_le484 {kf : ℕ} (hk2 : 2 ≤ kf) {C0 : ℕ} (hC0 : C0 ≤ 200) :
    Real.log ((Sub69MdblBound.Dd kf) ^ C0)
      ≤ 50000 * Real.log (kf : ℝ) + 140000 := by
  have hk1 : 1 ≤ kf := by omega
  have hDd := Erdos787Analytic.Sub252MainTerm.log_Dd_le252 hk2
  have hDdnn : (0 : ℝ) ≤ Real.log (Sub69MdblBound.Dd kf) :=
    Real.log_nonneg (Sub69MdblBound.one_le_Dd hk1)
  have hC0R : (C0 : ℝ) ≤ 200 := by exact_mod_cast hC0
  rw [Real.log_pow]
  calc (C0 : ℝ) * Real.log (Sub69MdblBound.Dd kf)
      ≤ 200 * (250 * Real.log (kf : ℝ) + 700) :=
        mul_le_mul hC0R hDd hDdnn (by norm_num)
    _ = 50000 * Real.log (kf : ℝ) + 140000 := by ring

/-- `Real.log x ≤ 2·√x` for `x ≥ 0` (`Real.log_le_rpow_div` at `ε = 1/2`). -/
theorem log_le_two_sqrt484 {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div (x := x) (ε := (1 / 2 : ℝ)) hx (by norm_num)
  rw [← Real.sqrt_eq_rpow x] at h
  linarith [h]

/-- Eventual bound: `50000·log kf + 140000 ≤ 300·kf` for `kf ≥ 10^6`
(using `log kf ≤ 2√kf ≤ kf/500`). -/
theorem exists_kf0_loglam484 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      50000 * Real.log (kf : ℝ) + 140000 ≤ 300 * (kf : ℝ) := by
  refine ⟨1000000, fun kf hkf => ?_⟩
  have hkfR : (1000000 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hkf
  have hkpos : (0 : ℝ) < (kf : ℝ) := by linarith
  have hsqrt1000 : (1000 : ℝ) ≤ Real.sqrt (kf : ℝ) := by
    have h1 : Real.sqrt (1000000 : ℝ) ≤ Real.sqrt (kf : ℝ) :=
      Real.sqrt_le_sqrt hkfR
    have h2 : Real.sqrt (1000000 : ℝ) = 1000 := by
      rw [show (1000000 : ℝ) = (1000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith [h1, h2.le]
  have hsqrtle : Real.sqrt (kf : ℝ) ≤ (kf : ℝ) / 1000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    calc Real.sqrt (kf : ℝ) * 1000
        ≤ Real.sqrt (kf : ℝ) * Real.sqrt (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt1000 (Real.sqrt_nonneg _)
      _ = (kf : ℝ) := Real.mul_self_sqrt hkpos.le
  have hlog := log_le_two_sqrt484 hkpos.le
  linarith [hlog, hsqrtle, hkfR]

/-- **`hlogJ` from `log lam ≤ 300·kf`** (Sub250 `ScaleMargin250` budget,
verbatim form).  Arithmetic: budgets `C·Λ₁^12 ≤ kf`, `C·B^12 ≤ kf` give
RHS `≥ kf·(360r−367) + (r−1)·log 16`; LHS `≤ (2r+1) + (r−1)·300kf`;
difference `≥ kf·(60r−67) − (2r+1) ≥ 0` for `2 ≤ r ≤ kf`. -/
theorem hlogJ_of_loglam484 {C lam : ℝ} (hCnn : 0 ≤ C)
    {kf : ℕ} (hkf : 1 ≤ kf)
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hloglam : Real.log lam ≤ 300 * (kf : ℝ)) :
    ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2 + ((r - 1 : ℕ) : ℝ) * Real.log lam
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ)))) := by
  intro r hr2 hrkf
  have hkR : (0 : ℝ) < (kf : ℝ) := by exact_mod_cast (by omega : 0 < kf)
  have hrR2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hrlekf : (r : ℝ) ≤ (kf : ℝ) := by exact_mod_cast (le_of_lt hrkf)
  set B : ℝ := B237 kf with hBdef
  set Λ₁ : ℝ := B + C * B ^ 12 + 2 with hΛdef
  have hBnn : (0 : ℝ) ≤ B := B237_nonneg237 hkf
  have hCBnn : (0 : ℝ) ≤ C * B ^ 12 := mul_nonneg hCnn (pow_nonneg hBnn 12)
  have hBΛ : B ≤ Λ₁ := by rw [hΛdef]; linarith [hCBnn]
  have hkfBig' : C * Λ₁ ^ 12 ≤ (kf : ℝ) := hkfBig
  have hCB12 : C * B ^ 12 ≤ (kf : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBnn hBΛ 12) hCnn) hkfBig'
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith [h]
  have hlog16nn : (0 : ℝ) ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hlogK : Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))
      = 363 * (kf : ℝ) + Real.log 16 := by
    have heq : (2 : ℝ) * (8 * Real.exp (363 * (kf : ℝ)))
        = 16 * Real.exp (363 * (kf : ℝ)) := by ring
    rw [heq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hcast1 : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
  have hcast3 : ((2 * r + 2 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
  have hr1nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have htermLam : ((r : ℝ) - 1) * Real.log lam
      ≤ ((r : ℝ) - 1) * (300 * (kf : ℝ)) :=
    mul_le_mul_of_nonneg_left hloglam hr1nn
  have hterm1 : -(((r : ℝ) + 2) * (kf : ℝ))
      ≤ -(((r : ℝ) + 2) * (C * Λ₁ ^ 12)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hkfBig' (by linarith))
  have hterm2 : -((2 * (r : ℝ) + 2) * (kf : ℝ))
      ≤ -((2 * (r : ℝ) + 2) * (C * B ^ 12)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hCB12 (by linarith))
  have hprod : (60 * (r : ℝ) - 67) * (r : ℝ) ≤ (60 * (r : ℝ) - 67) * (kf : ℝ) :=
    mul_le_mul_of_nonneg_left hrlekf (by linarith)
  have hlog16term : (0 : ℝ) ≤ ((r : ℝ) - 1) * Real.log 16 :=
    mul_nonneg hr1nn hlog16nn
  have h2r : 2 * (r : ℝ) ≤ (r : ℝ) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right hrR2 (by linarith)
  rw [hcast1, hcast2, hcast3, hlogK]
  have htermLog2 : (2 * (r : ℝ) + 1) * Real.log 2 ≤ (2 * (r : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hlog2
      (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by linarith)
    simpa using h
  have hLHSle : (2 * (r : ℝ) + 1) * Real.log 2 + ((r : ℝ) - 1) * Real.log lam
      ≤ (2 * (r : ℝ) + 1) + ((r : ℝ) - 1) * (300 * (kf : ℝ)) :=
    add_le_add htermLog2 htermLam
  refine le_trans hLHSle ?_
  have hmid : (2 * (r : ℝ) + 1) + ((r : ℝ) - 1) * (300 * (kf : ℝ))
      ≤ -(((r : ℝ) + 2) * (kf : ℝ)) - ((2 * (r : ℝ) + 2) * (kf : ℝ))
        + ((r : ℝ) - 1) * (363 * (kf : ℝ)) := by
    nlinarith [hprod, h2r, hrR2, hrlekf]
  have hfin : -(((r : ℝ) + 2) * (kf : ℝ)) - ((2 * (r : ℝ) + 2) * (kf : ℝ))
        + ((r : ℝ) - 1) * (363 * (kf : ℝ))
      ≤ -(((r : ℝ) + 2) * (C * Λ₁ ^ 12)) - ((2 * (r : ℝ) + 2) * (C * B ^ 12))
        + ((r : ℝ) - 1) * (363 * (kf : ℝ) + Real.log 16) := by
    linarith [hterm1, hterm2, hlog16term]
  exact le_trans hmid hfin

/-! ## §4. Corrected package: loss form closes the Sub490 chain -/

/-- **AvgPairWeak at a produced tuple modulo the loss package**:
`GapFibre250loss lam` (corrected gap input, `lam ≥ 1`) + `FirstMoment247` +
`HNum1_483` + `KMInput230le265 C` (Sub412 unconditional) + budget `hkfBig` +
`hlogJ(lam)` ⇒ `AvgPairWeak231`.  Levels `r ≥ 2`: Sub250 loss telescope
(`HF235loss250_of_gapLoss250`) + margin (`ScaleMargin250`/`HNumMargin250`
from `hBig237` via Sub490 `le265` port) + §2 level lemma; level `r = 1`:
Sub490 `le265` level lemma with exact HF level 1 + `HNum1_483`. -/
theorem avgPairWeak_produced_loss484 {C lam : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C) (hlam : 1 ≤ lam)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hGap : Erdos787Analytic.Sub250GapFibre.GapFibre250loss lam (kf := kf)
      (X''.image f))
    (hFirst : FirstMoment247 (C := C) (kf := kf) (X''.image f))
    (hNum1 : Erdos787Analytic.Sub490Weighted.HNum1_483 (kf := kf) C (X''.image f))
    (hlogJ : ∀ r : ℕ, 2 ≤ r → r < kf →
      ((2 * r + 1 : ℕ) : ℝ) * Real.log 2 + ((r - 1 : ℕ) : ℝ) * Real.log lam
        ≤ -(((r : ℝ) + 2) * (C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12))
          - (((2 * r + 2 : ℕ) : ℝ) * (C * (B237 kf) ^ 12))
          + ((r - 1 : ℕ) : ℝ) * Real.log (2 * (8 * Real.exp (363 * (kf : ℝ))))) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) := by
  classical
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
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
  have hk2 : 2 ≤ kf :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne hhalf hf hNbound
  have hBig := Erdos787Analytic.Sub490Weighted.hBig237_of_firstMoment483
    hC.le hKM hNodd hk2 hdens34 hFirst
  have hlampos : (0 : ℝ) < lam := lt_of_lt_of_le one_pos hlam
  have hScaleM := Erdos787Analytic.Sub250GapFibre.ScaleMargin250 hC.le hlampos
    hk2 hSpos hdens34 hkfBig hBig hlogJ
  have hHNumJall := Erdos787Analytic.Sub250GapFibre.HNumMargin250 hC.le hSpos hScaleM
  intro r hr1 hrkf
  by_cases hr1eq : r = 1
  · subst hr1eq
    exact Erdos787Analytic.Sub490Weighted.avgPairWeak_level_of_HF_HNum483
      hKM hSpos hτpos hKpos 1 le_rfl
      (Erdos787Analytic.Sub490Weighted.hf235_level_one483 hNodd _) hNum1
  · have hr2 : 2 ≤ r := by omega
    exact avgPairWeak_level_loss484 hKM hlam hNodd hSpos hτpos hKpos hGap r hr2 hrkf
      (hHNumJall r hr2 hrkf)

/-- **Remaining package at scale `kf` with loss `(Dd kf)^C0`** (corrected
replacement for Sub490 `GapScaleHNum1_483`: `GapFibre247` (`lam = 1`)
replaced by `GapFibre250loss ((Dd kf)^C0)`): -/
def GapLossPackage484 (C : ℝ) (C0 : ℕ) (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    Erdos787Analytic.Sub250GapFibre.GapFibre250loss (kf := kf)
        ((Sub69MdblBound.Dd kf) ^ C0) (X''.image f)
      ∧ FirstMoment247 (C := C) (kf := kf) (X''.image f)
      ∧ Erdos787Analytic.Sub490Weighted.HNum1_483 (kf := kf) C (X''.image f)

/-- **`WeightedAt kf` modulo the loss package** (`GapFibre250loss
((Dd kf)^C0)` + `FirstMoment247` + `HNum1_483` at produced tuples) and the
budgets `hkfBig`, `log lam ≤ 300·kf` (from §3 for `C0 ≤ 200`, `kf` large),
with KM from Sub412 (`KMInput230le265 C`). -/
theorem weightedAt484_of_package {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C) {kf : ℕ} (hkf : 1 ≤ kf)
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    {C0 : ℕ}
    (hloglam : Real.log ((Sub69MdblBound.Dd kf) ^ C0) ≤ 300 * (kf : ℝ))
    (hPack : GapLossPackage484 C C0 kf) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  refine Erdos787Analytic.Sub416WeightedCheck.weightedAt_iff_avgPairWeak416.mpr ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨hGap, hFirst, hNum1⟩ := hPack hprod
  have hk1 : 1 ≤ kf := hkf
  have hlam1 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ C0 :=
    one_le_pow₀ (Sub69MdblBound.one_le_Dd hk1)
  have hlogJ := hlogJ_of_loglam484 hC.le hkf hkfBig hloglam
  exact avgPairWeak_produced_loss484 hC hKM hlam1 hkfBig hprod hGap hFirst hNum1 hlogJ

/-- **Eventual form with unconditional KM and loss `(Dd kf)^C0`, `C0 ≤ 200`**:
there exist `C > 0` with `KMInput230le265 C` (Sub412) and `kf0` (Sub237
budget + §3 log bound + `2 ≤ kf`) such that for every `kf ≥ kf0` and
`C0 ≤ 200`, the loss package at `kf` implies `WeightedAt kf`.  At `C0 = 0`
(`lam = 1`) this recovers the Sub490 package (`GapFibre250loss 1 =
GapFibre247`, §0). -/
theorem exists_C_kf0_weightedAt484 :
    ∃ C : ℝ, ∃ kf0 : ℕ, 0 < C ∧ KMInput230le265 C ∧
      ∀ kf : ℕ, kf0 ≤ kf → ∀ C0 : ℕ, C0 ≤ 200 → GapLossPackage484 C C0 kf →
        Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨C, hC, hKM⟩ := Erdos787Analytic.Sub412KMFinal.exists_KMInput412
  obtain ⟨kf0a, hk0a⟩ := Sub237HFNum.exists_kf0_scale237 hC
  obtain ⟨kf0b, hk0b⟩ := exists_kf0_loglam484
  refine ⟨C, max (max kf0a kf0b) 2, hC, hKM, fun kf hkf C0 hC0 hPack => ?_⟩
  have hkfa : kf0a ≤ kf := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hkf)
  have hkfb : kf0b ≤ kf := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hkf)
  have hk2 : 2 ≤ kf := le_trans (le_max_right _ _) hkf
  have hk1 : 1 ≤ kf := by omega
  have hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ) :=
    (hk0a kf hkfa).1
  have hloglam : Real.log ((Sub69MdblBound.Dd kf) ^ C0) ≤ 300 * (kf : ℝ) :=
    le_trans (log_Dd_pow_le484 hk2 hC0) (hk0b kf hkfb)
  exact weightedAt484_of_package hC hKM hk1 hkfBig hloglam hPack

/-! ## §5. Formalised counterexample at `lam = 1` (general `S`), and
non-liftability of the example -/

/-- The tiny example `S7 = {0,1,2,4} ⊆ ZMod 7` (Sub247 header numerics,
here formalised at `k = 1`). -/
def S7 : Finset (ZMod 7) := {0, 1, 2, 4}

theorem twoS38_S7 : twoS38 S7 = S7 := by decide

theorem card_S7 : S7.card = 4 := by decide

theorem mem_E7 {a x : ZMod 7} :
    x ∈ extSet38 S7 1 (fun _ => a) ↔ x ∈ S7 ∧ a + x ∈ S7 := by
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS, twoS38_S7]
  constructor
  · intro h
    exact ⟨h.1, h.2 0⟩
  · intro h
    refine ⟨h.1, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact h.2

theorem E7_0 :
    extSet38 ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (0 : ZMod 7))
      = ({0, 1, 2, 4} : Finset (ZMod 7)) := by
  ext x
  show x ∈ extSet38 S7 1 (fun _ => (0 : ZMod 7)) ↔ x ∈ S7
  rw [mem_E7]
  simp

theorem E7_1 :
    extSet38 ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (1 : ZMod 7))
      = ({0, 1} : Finset (ZMod 7)) := by
  ext x
  show x ∈ extSet38 S7 1 (fun _ => (1 : ZMod 7)) ↔ x ∈ ({0, 1} : Finset (ZMod 7))
  rw [mem_E7]
  revert x
  decide

theorem E7_2 :
    extSet38 ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (2 : ZMod 7))
      = ({0, 2} : Finset (ZMod 7)) := by
  ext x
  show x ∈ extSet38 S7 1 (fun _ => (2 : ZMod 7)) ↔ x ∈ ({0, 2} : Finset (ZMod 7))
  rw [mem_E7]
  revert x
  decide

theorem E7_4 :
    extSet38 ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (4 : ZMod 7))
      = ({0, 4} : Finset (ZMod 7)) := by
  ext x
  show x ∈ extSet38 S7 1 (fun _ => (4 : ZMod 7)) ↔ x ∈ ({0, 4} : Finset (ZMod 7))
  rw [mem_E7]
  revert x
  decide

theorem Tfin7_00 : Tfin225 S7 0 0 = S7 := by
  ext x
  simp [mem_Tfin225, twoS38_S7]

theorem midRepSum44_S7 : Sub44Propagation.midRepSum44 S7 = 10 := by
  have hsum : (∑ z ∈ S7, rep44 S7 (z + z)) = 10 := by decide
  unfold Sub44Propagation.midRepSum44
  rw [← Nat.cast_sum, hsum]
  norm_num

theorem Fmass1_S7 : Fmass231 S7 1 S7 = 10 := by
  have h0 : (0 : ZMod 7) ∉ ({1, 2, 4} : Finset (ZMod 7)) := by decide
  have h1 : (1 : ZMod 7) ∉ ({2, 4} : Finset (ZMod 7)) := by decide
  have h2 : (2 : ZMod 7) ∉ ({4} : Finset (ZMod 7)) := by decide
  have hc0 : (({0, 1, 2, 4} : Finset (ZMod 7)).card) = 4 := by decide
  have hc1 : (({0, 1} : Finset (ZMod 7)).card) = 2 := by decide
  have hc2 : (({0, 2} : Finset (ZMod 7)).card) = 2 := by decide
  have hc4 : (({0, 4} : Finset (ZMod 7)).card) = 2 := by decide
  show (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S7) 1).filter
      (fun y => ∀ j, y j ∈ S7), ((extSet38 S7 1 y).card : ℝ)) = 10
  rw [Erdos787Analytic.Sub247Pairstep.sum_GT1_eq_sum_U247 (Finset.Subset.refl S7)
    (fun y => ((extSet38 S7 1 y).card : ℝ))]
  show (∑ a ∈ S7, ((extSet38 S7 1 (fun _ => a)).card : ℝ)) = 10
  rw [show S7 = ({0, 1, 2, 4} : Finset (ZMod 7)) from rfl,
    Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_singleton, E7_0, E7_1, E7_2, E7_4, hc0, hc1, hc2, hc4]
  norm_num

/-- `pairSet241c {0,1,2,4} U` as a decidable filter card (the
`twoS38 {0,1,2,4} = {0,1,2,4}` rewrite by `Finset.filter_congr`). -/
theorem pairSet_S7_eq {U : Finset (ZMod 7)} :
    pairSet241c ({0, 1, 2, 4} : Finset (ZMod 7)) U
      = (((U ×ˢ U).filter (fun q => q.1 + q.2 ∈ ({0, 1, 2, 4} : Finset (ZMod 7)))).card : ℝ) := by
  have h2 : twoS38 ({0, 1, 2, 4} : Finset (ZMod 7))
      = ({0, 1, 2, 4} : Finset (ZMod 7)) := twoS38_S7
  unfold pairSet241c
  have h : ((U ×ˢ U).filter (fun q => q.1 + q.2 ∈ twoS38 ({0, 1, 2, 4} : Finset (ZMod 7))))
      = ((U ×ˢ U).filter (fun q => q.1 + q.2 ∈ ({0, 1, 2, 4} : Finset (ZMod 7)))) :=
    Finset.filter_congr (fun q _ => by rw [h2])
  rw [h]

theorem pairSet_S7_self :
    pairSet241c ({0, 1, 2, 4} : Finset (ZMod 7)) ({0, 1, 2, 4} : Finset (ZMod 7)) = 10 := by
  rw [pairSet_S7_eq]
  have h : ((({0, 1, 2, 4} : Finset (ZMod 7)) ×ˢ ({0, 1, 2, 4} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ ({0, 1, 2, 4} : Finset (ZMod 7)))).card = 10 := by decide
  rw [h]
  norm_num

theorem pairSet_S7_01 :
    pairSet241c ({0, 1, 2, 4} : Finset (ZMod 7)) ({0, 1} : Finset (ZMod 7)) = 4 := by
  rw [pairSet_S7_eq]
  have h : ((({0, 1} : Finset (ZMod 7)) ×ˢ ({0, 1} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ ({0, 1, 2, 4} : Finset (ZMod 7)))).card = 4 := by decide
  rw [h]
  norm_num

theorem pairSet_S7_02 :
    pairSet241c ({0, 1, 2, 4} : Finset (ZMod 7)) ({0, 2} : Finset (ZMod 7)) = 4 := by
  rw [pairSet_S7_eq]
  have h : ((({0, 2} : Finset (ZMod 7)) ×ˢ ({0, 2} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ ({0, 1, 2, 4} : Finset (ZMod 7)))).card = 4 := by decide
  rw [h]
  norm_num

theorem pairSet_S7_04 :
    pairSet241c ({0, 1, 2, 4} : Finset (ZMod 7)) ({0, 4} : Finset (ZMod 7)) = 4 := by
  rw [pairSet_S7_eq]
  have h : ((({0, 4} : Finset (ZMod 7)) ×ˢ ({0, 4} : Finset (ZMod 7))).filter
      (fun q => q.1 + q.2 ∈ ({0, 1, 2, 4} : Finset (ZMod 7)))).card = 4 := by decide
  rw [h]
  norm_num

theorem sumPair1_S7 :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S7) 1).filter
        (fun y => ∀ j, y j ∈ S7),
        pairSet241c S7 (extSet38 S7 1 y ∩ S7)) = 22 := by
  have h0 : (0 : ZMod 7) ∉ ({1, 2, 4} : Finset (ZMod 7)) := by decide
  have h1 : (1 : ZMod 7) ∉ ({2, 4} : Finset (ZMod 7)) := by decide
  have h2 : (2 : ZMod 7) ∉ ({4} : Finset (ZMod 7)) := by decide
  rw [Erdos787Analytic.Sub247Pairstep.sum_GT1_eq_sum_U247 (Finset.Subset.refl S7)
    (fun y => pairSet241c S7 (extSet38 S7 1 y ∩ S7))]
  show (∑ a ∈ S7, pairSet241c S7 (extSet38 S7 1 (fun _ => a) ∩ S7)) = 22
  rw [show S7 = ({0, 1, 2, 4} : Finset (ZMod 7)) from rfl,
    Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_singleton,
    Finset.inter_eq_left.mpr
      (extSet38_subset ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (0 : ZMod 7))),
    Finset.inter_eq_left.mpr
      (extSet38_subset ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (1 : ZMod 7))),
    Finset.inter_eq_left.mpr
      (extSet38_subset ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (2 : ZMod 7))),
    Finset.inter_eq_left.mpr
      (extSet38_subset ({0, 1, 2, 4} : Finset (ZMod 7)) 1 (fun _ => (4 : ZMod 7))),
    E7_0, E7_1, E7_2, E7_4,
    pairSet_S7_self, pairSet_S7_01, pairSet_S7_02, pairSet_S7_04]
  norm_num

/-- **Counterexample: `GapFibre247` (`lam = 1`) is false for general `S`.**
`S7 ⊆ ZMod 7`, `kf = 5`, gap pair `p = (0,0)` (`T_p = S7`,
`midRep = 10 > 4 = |S7|`), `k = 1`: `midRep·F₁ = 100 ≰ 88 = |S7|·Σ pairSet`
(`D2₁ = 22/25`). -/
theorem not_gapFibre247_S7 : ¬ GapFibre247 (kf := 5) S7 := by
  intro hGap
  have hp : (0, 0) ∈ (S7 ×ˢ S7).filter (fun p => p.1 + p.2 ∈ twoS38 S7) := by
    decide
  have hgap : (S7.card : ℝ) < Sub44Propagation.midRepSum44 (Tfin225 S7 0 0) := by
    rw [Tfin7_00, midRepSum44_S7, card_S7]
    norm_num
  have h1 := hGap (0, 0) hp 1 le_rfl (by norm_num) hgap
  rw [Tfin7_00, midRepSum44_S7, Fmass1_S7, sumPair1_S7, card_S7] at h1
  norm_num at h1

/-- **`S7` is not liftable:** there is no `X'' ⊆ ℤ` and Freiman-2 map
`f : ℤ → ZMod 7` with `X''.image f = S7`.  The `ZMod 7` relations
`0+2 = 1+1`, `0+4 = 2+2`, `4+4 = 0+1` pull back to `ℤ` equations forcing
`a₀ = a₁`, contradicting `f a₀ = 0 ≠ 1 = f a₁`.  Hence `S7` cannot arise
as a produced `S = X''.image f`; `lam = 1` for general `S` does not
transfer to produced tuples without liftable structure. -/
theorem not_freiman_lift_S7 :
    ¬ ∃ X'' : Finset ℤ, ∃ f : ℤ → ZMod 7,
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod 7)) f
        ∧ X''.image f = S7 := by
  rintro ⟨X'', f, hf, himg⟩
  have hpre : ∀ s ∈ S7, ∃ a ∈ X'', f a = s := by
    intro s hs
    rw [← himg] at hs
    obtain ⟨a, haX, hfa⟩ := Finset.mem_image.mp hs
    exact ⟨a, haX, hfa⟩
  obtain ⟨a0, ha0, hf0⟩ := hpre 0 (by decide)
  obtain ⟨a1, ha1, hf1⟩ := hpre 1 (by decide)
  obtain ⟨a2, ha2, hf2⟩ := hpre 2 (by decide)
  obtain ⟨a4, ha4, hf4⟩ := hpre 4 (by decide)
  have e1 : a0 + a2 = a1 + a1 :=
    eq_add_of_freimanIso_map_add_eq hf (Finset.mem_coe.mpr ha0)
      (Finset.mem_coe.mpr ha2) (Finset.mem_coe.mpr ha1)
      (by rw [hf0, hf1, hf2]; decide)
  have e2 : a0 + a4 = a2 + a2 :=
    eq_add_of_freimanIso_map_add_eq hf (Finset.mem_coe.mpr ha0)
      (Finset.mem_coe.mpr ha4) (Finset.mem_coe.mpr ha2)
      (by rw [hf0, hf2, hf4]; decide)
  have e3 : a4 + a4 = a0 + a1 := by
    have hsA : ∀ ⦃x : ℤ⦄, x ∈ ({a4, a4} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.mpr ha4
      · exact Finset.mem_coe.mpr ha4
    have htA : ∀ ⦃x : ℤ⦄, x ∈ ({a0, a1} : Multiset ℤ) → x ∈ (↑X'' : Set ℤ) := by
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.mpr ha0
      · exact Finset.mem_coe.mpr ha1
    have hcard1 : Multiset.card ({a4, a4} : Multiset ℤ) = 2 := by
      simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    have hcard2 : Multiset.card ({a0, a1} : Multiset ℤ) = 2 := by
      simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    have hiff := hf.map_sum_eq_map_sum (s := ({a4, a4} : Multiset ℤ))
      (t := ({a0, a1} : Multiset ℤ)) hsA htA hcard1 hcard2
    have hmap : (({a4, a4} : Multiset ℤ).map f).sum
        = (({a0, a1} : Multiset ℤ).map f).sum := by
      have hfab : f a4 + f a4 = f a0 + f a1 := by rw [hf4, hf0, hf1]; decide
      simpa using hfab
    have hsum := hiff.mp hmap
    simpa using hsum
  have ha01 : a0 = a1 := by linarith [e1, e2, e3]
  have h01 : (0 : ZMod 7) = 1 := by
    calc (0 : ZMod 7) = f a0 := hf0.symm
      _ = f a1 := congrArg f ha01
      _ = 1 := hf1
  exact (by decide : (0 : ZMod 7) ≠ 1) h01

end Erdos787Analytic.Sub496Gap

#print axioms Erdos787Analytic.Sub496Gap.gapFibre247_spec484
#print axioms Erdos787Analytic.Sub496Gap.hno_of_threshold484
#print axioms Erdos787Analytic.Sub496Gap.yPair_lower_produced484
#print axioms Erdos787Analytic.Sub496Gap.yPair_disjoint_intPair_produced484
#print axioms Erdos787Analytic.Sub496Gap.pairSet_eq_intPairCount_produced484
#print axioms Erdos787Analytic.Sub496Gap.avgPairWeak_level_loss484
#print axioms Erdos787Analytic.Sub496Gap.log_Dd_pow_le484
#print axioms Erdos787Analytic.Sub496Gap.exists_kf0_loglam484
#print axioms Erdos787Analytic.Sub496Gap.hlogJ_of_loglam484
#print axioms Erdos787Analytic.Sub496Gap.avgPairWeak_produced_loss484
#print axioms Erdos787Analytic.Sub496Gap.weightedAt484_of_package
#print axioms Erdos787Analytic.Sub496Gap.exists_C_kf0_weightedAt484
#print axioms Erdos787Analytic.Sub496Gap.not_gapFibre247_S7
#print axioms Erdos787Analytic.Sub496Gap.not_freiman_lift_S7
