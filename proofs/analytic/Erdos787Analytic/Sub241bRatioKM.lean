import Erdos787Analytic.Sub239CumRatio
import Erdos787Analytic.Sub238HF235
import Erdos787Analytic.Sub235CliqueKM
import Erdos787Analytic.Sub231WeakFibre

/-!
# Sub241b: RatioStep239 via direct clique expansion — exact remaining PairStep241b

Scratch only: `C:\Temp\opencode\sub241b_ratiokm.lean` (+ `sub241b_numeric.py`).
No edits to `proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub241b_ratiokm.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verdict (honest)

**RatioStep239 is not proved unconditionally here.** What is proved:

* §1 (`Fmass_succ_eq241b`): the direct clique (snoc) expansion of the
  fibre mass, for every `U`: `F_{k+1}(U) = Σ_{y∈GT_k∩U^k}
  Σ_{a∈E_y∩U} |E_{snoc y a}|` (exact bijection `GT_{k+1}∩U^{k+1} ≃
  Σ_{y∈GT_k∩U^k}(E_y∩U)` via `Fin.init`/`Fin.snoc`; **no threshold /
  bad-extension term** — `G_succ_eq239` of Sub239/Sub240 verbatim is
  over pairwise `GT` only, every snoc of a GT tuple by `a∈E_y` is GT).
  Summed over `U=Tfin_p` this is `G_{k+1}` by Sub237
  `sum_Fmass_pairs_eq236`.
* §2 (`Fmass_le_succ241b`): per-`U` monotonicity `F_k(U) ≤ F_{k+1}(U)`
  (`k≥1`, injection `y↦snoc y (y₀)`, Sub238 argument localised to `U`).
  Hence **PairStep at `p` whenever `midRep(T_p) ≤ |S|`**, and
  **RatioStep239 whenever `B ≤ |S|`** (`RatioStep_of_B_le_card241b`,
  via Sub238 `G238_succ_ge238`). This covers all random-like models
  tested (`random60 B=52≤60`, `random80 B=17≤80`, `random200 B=55≤200`).
* §3 (`sum_ext_snoc_ge_midRep241b`): fibre lower bound
  `Σ_{a∈E_y∩U}|E_{snoc y a}| ≥ midRep(E_y∩U)` (every `U`, odd `N`), via
  `E_{snoc y a} ⊇ (E_y∩U)∩E_a`, double counting
  `Σ_{a∈V}|V∩E_a| = #{(a,d)∈V²:a+d∈2S}` and
  `midRep(V) ≤ #{(a,d)∈V²:a+d∈2S}` (`midRep_le_pairSet241b`).
  Numerics flag: this fibre-midRep bound alone loses a factor ~4 at
  random60 `k=1` (min ratio `0.77<1`) and ~5x at random300 (min
  ratio `0.15–0.23`), so PairStep must keep the full
  `Σ_a|E_{snoc y a}|`, not only `pair(E_y∩U)`.

## Exact remaining (sharper than RatioStep239)

**PairStep241b** (§4): for every good pair `p=(a,b)` (`a+b∈2S`) and
every `k≥1`,
`midRep(Tfin_p) · F_k(Tfin_p) ≤ |S| · F_{k+1}(Tfin_p)`
(with its own `midRep(Tfin_p)`, not the global max `B`).
Sufficiency proved (`HF235_of_PairStep241b`): PairStep telescopes
per pair (`PairCum241b`: `midRep(T_p)^r ≤ |S|^{r-1}F_r(T_p)`, induction
using base `F_1(T_p) ≥ midRep(T_p)`, Sub235 `Fmass_one_ge235`), and
summing over `p` is exactly `HF235`. PairStep is *localised* versus
RatioStep239 (global `B`): it does not imply RatioStep239 and is not
implied by it, but each implies `HF235`; numerics
(`sub241b_numeric.py`, exact mask-DP) give per-pair PairStep minima
`interval50 3.99`, `subgroup105 1` (tight), `two-intervals 3.59`,
`random60 3.22→4.26`, `random80 8.33→11.9`, `random300 (sampled,
incl. all diagonal) 2.60→1.40`, `subgroup+1 1.01` — always attained
(or nearly) at a diagonal pair `p=(t,t)` maximising `midRep(T_p)`.

Exact remaining = PairStep241b at produced `S` (odd `N`), **plus**
`hBig237` for the downstream `Scale236` (Sub237/Sub240, unchanged).
RatioStep239 itself is the aggregate consequence needed only through
`HF235`; PairStep241b replaces it by the per-pair form that the
direct expansion actually produces. No `KMInput230` is used in
§1–§4 (per-pair KM on `Tfin`/`E_y∩U` would be the `KMInput230` route;
numerics show its loss `exp(-C(log(2N/|V|))¹²)` is `≪log|S|` at
produced scale for `|V|≥α^{O(k)}N`, but the `T0`-split subtraction
`T0·#pairs` vs `Σ|Tfin|²` still kills the naive Jensen route —
see `sub241b_numeric.py` scaled section; the level-0 bound
`pair(S) ≥ |S|²/(8exp(363kf))` modulo `TraceAlt242` (Sub244 via
Sub240 §D) is likewise not sufficient alone: a random-like model
with `α=kf^-100` satisfies density/doubling/`log|S|`/level-0-pair
yet has RatioStep margin `~α^(k-1)<1` in the main-term regime —
full produced structure (threshold/`Freiman`/diagonal data) must
enter beyond the listed numerical properties).

Flagged losses (Sub240, retained): inner-CS `Σ pair²/|E|` loses
`~avg|E_y|` (subgroup exact `1/|S|`); all-tuples Jensen
`Σ_{T^r}|E| ≥ midRep(T)^r/|S|^{r-1}` bounds `A_r(T)`, and
`F_r(T)/A_r(T)` is `1` for interval/subgroup `T_p` but
`0.006` at random60 `r=6` — the bad (non-pairwise) tuples are the
whole difficulty for random-like `T_p`, and are absent only in the
`B≤|S|` case handled unconditionally in §2.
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

namespace Erdos787Analytic.Sub241bRatioKM

set_option maxRecDepth 8192

/-! ## §1. Direct clique (snoc) expansion of `Fmass231` -/

/-- **Snoc expansion of fibre mass**: for every `U`,
`F_{k+1}(U) = Σ_{y∈GT_k∩U^k} Σ_{a∈E_y∩U} |E_{snoc y a}|`
(exact bijection via `Fin.init`/`Fin.snoc`; no bad-extension term —
pairwise `GT` has no threshold, cf. Sub239 `G_succ_eq239`). -/
theorem Fmass_succ_eq241b {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (k : ℕ) :
    Fmass231 S (k + 1) U
      = ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
          ∑ a ∈ (Sub38ExtensionEnergy.extSet38 S k y ∩ U),
            ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) := by
  classical
  have hL : Fmass231 S (k + 1) U
      = ∑ z ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1)).filter
            (fun z => ∀ j, z j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) z).card : ℝ) := rfl
  rw [hL, Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => (⟨Fin.init z, z (Fin.last k)⟩ :
      (Σ y : Fin k → ZMod N, ZMod N))) (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzGT, hzU⟩ := Finset.mem_filter.mp hz
    obtain ⟨hinit, hlast⟩ := init_mem_GT239 S hzGT
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_filter.mpr ⟨hinit, fun i => hzU (Fin.castSucc i)⟩,
      Finset.mem_inter.mpr ⟨hlast, hzU (Fin.last k)⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hyGT, hyU⟩ := Finset.mem_filter.mp hp1
    obtain ⟨haE, haU⟩ := Finset.mem_inter.mp hp2
    rw [Finset.mem_filter]
    refine ⟨snoc_mem_GT239 S hyGT haE, fun j => ?_⟩
    rcases fin_eq_last_or_cast238 j with rfl | ⟨i, rfl⟩
    · rw [Fin.snoc_last]
      exact haU
    · rw [Fin.snoc_castSucc]
      exact hyU i
  · intro z _
    exact Fin.snoc_init_self z
  · intro p _
    obtain ⟨y, a⟩ := p
    simp only [Fin.init_snoc, Fin.snoc_last]
  · intro z _
    simp only [Fin.snoc_init_self]

/-! ## §2. Per-`U` monotonicity; the `B ≤ |S|` case of RatioStep -/

/-- `∀ U r, 0 ≤ F_r(U)`. -/
theorem Fmass231_nonneg241b {N : ℕ} [NeZero N] (S U : Finset (ZMod N)) (r : ℕ) :
    0 ≤ Fmass231 S r U := by
  unfold Fmass231
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- **Per-`U` monotonicity** `F_k(U) ≤ F_{k+1}(U)` (`k≥1`; injection
`y ↦ snoc y (y₀)`, Sub238 `G238_succ_ge238` localised to the filter). -/
theorem Fmass_le_succ241b {N : ℕ} [NeZero N] (S U : Finset (ZMod N))
    {k : ℕ} (hk : 1 ≤ k) :
    Fmass231 S k U ≤ Fmass231 S (k + 1) U := by
  classical
  have hsub : ((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U)).image
        (fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩))
      ⊆ (goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1)).filter
        (fun z => ∀ j, z j ∈ U) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyGT, hyU⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_filter]
    refine ⟨mem_goodTuples_snoc_self238 S hk hyGT, fun j => ?_⟩
    rcases fin_eq_last_or_cast238 j with rfl | ⟨i, rfl⟩
    · rw [Fin.snoc_last]
      exact hyU _
    · rw [Fin.snoc_castSucc]
      exact hyU i
  have hinj : ∀ x ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U),
      ∀ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U),
      ((fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩))
        : (Fin k → ZMod N) → (Fin (k + 1) → ZMod N)) x
        = ((fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩))
          : (Fin k → ZMod N) → (Fin (k + 1) → ZMod N)) y → x = y := by
    intro x _ y _ hxy
    funext i
    have h := congrFun hxy (Fin.castSucc i)
    simpa [Fin.snoc_castSucc] using h
  calc Fmass231 S k U
      = ∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1)
            (Fin.snoc y (y ⟨0, by omega⟩))).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [extSet38_snoc_self238 S hk y]
    _ = ∑ z ∈ ((goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
            (fun y => ∀ j, y j ∈ U)).image
            (fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩)),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) z).card : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ z ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1)).filter
            (fun z => ∀ j, z j ∈ U),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) z).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Nat.cast_nonneg _)
    _ = Fmass231 S (k + 1) U := rfl

/-- **RatioStep239 in the case `B ≤ |S|`** (unconditional, odd or even
`N`): `G238` monotonicity (Sub238) gives `B·G_k ≤ |S|·G_k ≤ |S|·G_{k+1}`.
All random-like models tested have `B ≤ |S|`. -/
theorem RatioStep_of_B_le_card241b {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {B : ℝ} (hBle : B ≤ (S.card : ℝ)) (k : ℕ) (hk : 1 ≤ k) :
    B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1) := by
  classical
  have hGnn : (0 : ℝ) ≤ G238 S k := by
    unfold G238
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc B * G238 S k ≤ (S.card : ℝ) * G238 S k :=
        mul_le_mul_of_nonneg_right hBle hGnn
    _ ≤ (S.card : ℝ) * G238 S (k + 1) :=
        mul_le_mul_of_nonneg_left (G238_succ_ge238 S hk) (Nat.cast_nonneg _)

/-! ## §3. Fibre lower bound: `Σ_{a∈V}|E_{snoc y a}| ≥ midRep(E_y∩U)` -/

/-- `V∩E_a ⊆ E_{snoc y a}` for `V=E_y∩U` (`E_a` the level-1 fibre). -/
theorem inter_extSet_one_subset_extSet_snoc241b {N : ℕ} [NeZero N]
    (S U : Finset (ZMod N)) {k : ℕ} (y : Fin k → ZMod N) (a : ZMod N) :
    ((Sub38ExtensionEnergy.extSet38 S k y ∩ U)
      ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
      ⊆ Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a) := by
  classical
  intro x hx
  obtain ⟨hV, hxa⟩ := Finset.mem_inter.mp hx
  obtain ⟨hxEy, -⟩ := Finset.mem_inter.mp hV
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS] at hxEy hxa ⊢
  refine ⟨hxEy.1, fun j => ?_⟩
  rcases fin_eq_last_or_cast238 j with rfl | ⟨i, rfl⟩
  · rw [Fin.snoc_last]
    exact hxa.2 0
  · rw [Fin.snoc_castSucc]
    exact hxEy.2 i

/-- `V∩E_a = V.filter (fun d => a+d∈2S)` for `V=E_y∩U`. -/
theorem inter_extSet_one_eq_filter241b {N : ℕ} [NeZero N]
    (S U : Finset (ZMod N)) {k : ℕ} (y : Fin k → ZMod N) (a : ZMod N) :
    ((Sub38ExtensionEnergy.extSet38 S k y ∩ U)
      ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a))
      = (Sub38ExtensionEnergy.extSet38 S k y ∩ U).filter
          (fun d => a + d ∈ Sub38ExtensionEnergy.twoS38 S) := by
  classical
  ext d
  simp only [Finset.mem_inter, Finset.mem_filter,
    Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨⟨hdEy, hdU⟩, -, hd⟩
    exact ⟨⟨hdEy, hdU⟩, hd 0⟩
  · rintro ⟨⟨hdEy, hdU⟩, hd⟩
    refine ⟨⟨hdEy, hdU⟩, ?_, fun _ => hd⟩
    exact hdEy.1

/-- **Pair-set double count**: `#{(a,d)∈V²:a+d∈2S} ≤ Σ_{a∈V}|E_{snoc y a}|`
for `V=E_y∩U` (no hypothesis on `U` needed). -/
theorem pairSet_le_sum_ext_snoc241b {N : ℕ} [NeZero N]
    (S U : Finset (ZMod N)) {k : ℕ} (y : Fin k → ZMod N) :
    ((((Sub38ExtensionEnergy.extSet38 S k y ∩ U)
        ×ˢ (Sub38ExtensionEnergy.extSet38 S k y ∩ U)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)
      ≤ ∑ a ∈ (Sub38ExtensionEnergy.extSet38 S k y ∩ U),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) := by
  classical
  set V := Sub38ExtensionEnergy.extSet38 S k y ∩ U with hVdef
  have hcount : ((((V ×ˢ V).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))
      = ∑ a ∈ V, (((V ∩ Sub38ExtensionEnergy.extSet38 S 1 (fun _ => a)).card : ℝ)) := by
    have h1 : (∑ a ∈ V, (((V.filter
            (fun d => a + d ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)))
        = (((V ×ˢ V).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ) := by
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [← h1]
    apply Finset.sum_congr rfl
    intro a _
    rw [inter_extSet_one_eq_filter241b S U y a]
  rw [hcount]
  apply Finset.sum_le_sum
  intro a _
  exact_mod_cast Finset.card_le_card
    (inter_extSet_one_subset_extSet_snoc241b S U y a)

/-- **`midRep(V) ≤ #{(a,d)∈V²:a+d∈2S}`** for `V⊆S` (odd `N`):
`Σ_{z∈V}r_V(2z) = Σ_{t∈2V}r_V(t) ≤ Σ_{t∈2S}r_V(t)`. -/
theorem midRep_le_pairSet241b {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S V : Finset (ZMod N)} (hVS : V ⊆ S) :
    Sub44Propagation.midRepSum44 V
      ≤ ((((V ×ˢ V).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ)) := by
  classical
  have hpair_eq : ((V ×ˢ V).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card
      = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, Sub44Propagation.rep44 V t := by
    calc ((V ×ˢ V).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card
        = ∑ p ∈ V ×ˢ V, (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
            then (1 : ℕ) else 0) := Finset.card_filter _ _
      _ = ∑ p ∈ V ×ˢ V, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
            (if p.1 + p.2 = t then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          exact (Finset.sum_ite_eq (Sub38ExtensionEnergy.twoS38 S)
            (p.1 + p.2) (fun _ => (1 : ℕ))).symm
      _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ p ∈ V ×ˢ V,
            (if p.1 + p.2 = t then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, Sub44Propagation.rep44 V t := by
          apply Finset.sum_congr rfl
          intro t _
          unfold Sub44Propagation.rep44
          rw [Finset.card_filter]
  have hmid_le : (∑ z ∈ V, Sub44Propagation.rep44 V (z + z))
      ≤ ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, Sub44Propagation.rep44 V t := by
    have hsub : V.image (fun z : ZMod N => z + z)
        ⊆ Sub38ExtensionEnergy.twoS38 S := by
      intro t ht
      obtain ⟨z, hzV, rfl⟩ := Finset.mem_image.mp ht
      unfold Sub38ExtensionEnergy.twoS38
      exact Finset.mem_image.mpr ⟨z, hVS hzV, rfl⟩
    calc (∑ z ∈ V, Sub44Propagation.rep44 V (z + z))
        = ∑ t ∈ V.image (fun z : ZMod N => z + z), Sub44Propagation.rep44 V t := by
          rw [Finset.sum_image (fun x _ y _ hxy =>
            injective_add_self_of_odd hNodd hxy)]
      _ ≤ ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, Sub44Propagation.rep44 V t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hcast_mid : Sub44Propagation.midRepSum44 V
      = (((∑ z ∈ V, Sub44Propagation.rep44 V (z + z)) : ℕ) : ℝ) := by
    simp [Sub44Propagation.midRepSum44]
  have hcast_pair : ((((V ×ˢ V).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S)).card : ℝ))
      = (((∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
          Sub44Propagation.rep44 V t) : ℕ) : ℝ) := by
    rw [hpair_eq]
  rw [hcast_mid, hcast_pair]
  exact_mod_cast hmid_le

/-- **Fibre-midRep lower bound**: for every `U` (odd `N`;
`E_y∩U ⊆ E_y ⊆ S`),
`midRep(E_y∩U) ≤ Σ_{a∈E_y∩U}|E_{snoc y a}|`. -/
theorem sum_ext_snoc_ge_midRep241b {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S U : Finset (ZMod N)) {k : ℕ} (y : Fin k → ZMod N) :
    Sub44Propagation.midRepSum44
        (Sub38ExtensionEnergy.extSet38 S k y ∩ U)
      ≤ ∑ a ∈ (Sub38ExtensionEnergy.extSet38 S k y ∩ U),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y a)).card : ℝ) := by
  classical
  have hVS : (Sub38ExtensionEnergy.extSet38 S k y ∩ U) ⊆ S :=
    Finset.Subset.trans Finset.inter_subset_left
      (Sub38ExtensionEnergy.extSet38_subset S k y)
  exact le_trans (midRep_le_pairSet241b hNodd hVS)
    (pairSet_le_sum_ext_snoc241b S U y)

/-- **Fibre-midRep lower bound for `F_{k+1}(U)`** (every `U`, odd `N`):
`Σ_{y∈GT_k∩U^k}midRep(E_y∩U) ≤ F_{k+1}(U)` (§1 expansion + fibre bound).
Numerics: this bound loses a factor ~4 at random60 `k=1` (ratio
0.77) and ~5x at random300 (ratio ~0.2), so it does not by itself
prove PairStep241b (§4) — the full `Σ_a|E_{snoc y a}|`
must be kept. -/
theorem sum_midRep_le_Fmass_succ241b {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S U : Finset (ZMod N)) (k : ℕ) :
    (∑ y ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).filter
        (fun y => ∀ j, y j ∈ U),
        Sub44Propagation.midRepSum44
          (Sub38ExtensionEnergy.extSet38 S k y ∩ U))
      ≤ Fmass231 S (k + 1) U := by
  classical
  rw [Fmass_succ_eq241b S U k]
  apply Finset.sum_le_sum
  intro y _
  exact sum_ext_snoc_ge_midRep241b hNodd S U y

/-! ## §4. PairStep241b (exact remaining, sharper per-pair form) and sufficiency -/

/-- **PairStep241b** (exact remaining per-pair step, sharper than the
global-`B` RatioStep239): for every good pair `p` (`p.1+p.2∈2S`) and
every `1≤k<kf`, `midRep(Tfin_p)·F_k(Tfin_p) ≤ |S|·F_{k+1}(Tfin_p)`
(with the pair's own `midRep`, not `B=max_p midRep`). Via §1,
`F_{k+1}(T_p)` is the full snoc sum `Σ_{y∈GT_k∩T_p^k}Σ_{a∈E_y∩T_p}
|E_{snoc y a}|`. -/
def PairStep241b {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
    ∀ k : ℕ, 1 ≤ k → k < kf →
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2)
        ≤ (S.card : ℝ)
          * Fmass231 S (k + 1) (Tfin225 S p.1 p.2)

/-- **PairStep at `U` whenever `midRep(U) ≤ |S|`** (unconditional):
`F` monotonicity (§2). -/
theorem PairStep_of_midRep_le_card241b {N : ℕ} [NeZero N] (S U : Finset (ZMod N))
    (hU : Sub44Propagation.midRepSum44 U ≤ (S.card : ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    Sub44Propagation.midRepSum44 U * Fmass231 S k U
      ≤ (S.card : ℝ) * Fmass231 S (k + 1) U := by
  calc Sub44Propagation.midRepSum44 U * Fmass231 S k U
      ≤ (S.card : ℝ) * Fmass231 S k U :=
        mul_le_mul_of_nonneg_right hU (Fmass231_nonneg241b S U k)
    _ ≤ (S.card : ℝ) * Fmass231 S (k + 1) U :=
        mul_le_mul_of_nonneg_left (Fmass_le_succ241b S U hk) (Nat.cast_nonneg _)

/-- **PairCum241b**: per-pair cumulative form
`midRep(T_p)^r ≤ |S|^{r-1}·F_r(T_p)` (`1≤r`, `r≤kf`). -/
theorem PairCum_of_PairStep241b {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (hPair : PairStep241b (kf := kf) S)
    (p : ZMod N × ZMod N)
    (hp : p ∈ (S ×ˢ S).filter
      (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S))
    (r : ℕ) (hr : 1 ≤ r) (hrkf : r ≤ kf) :
    (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ r
      ≤ (S.card : ℝ) ^ (r - 1) * Fmass231 S r (Tfin225 S p.1 p.2) := by
  classical
  have hTS : Tfin225 S p.1 p.2 ⊆ S :=
    fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1
  have hmnn : (0 : ℝ) ≤ Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) :=
    midRepSum44_nonneg235 _
  have hsn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  -- induction on `r = n+1`
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hmain : ∀ n : ℕ, n + 1 ≤ kf →
      (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1)
        ≤ (S.card : ℝ) ^ n
          * Fmass231 S (n + 1) (Tfin225 S p.1 p.2) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [pow_one, pow_zero, Nat.zero_add, one_mul]
      exact Fmass_one_ge235 hNodd hTS
    | succ n ih =>
      intro hn1
      have hn1' : n + 1 ≤ kf := by omega
      have ih' := ih hn1'
      have hstep := hPair p hp (n + 1) (by omega) (by omega)
      calc (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1 + 1)
          = (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)) ^ (n + 1)
            * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := by
            rw [pow_succ]
        _ ≤ ((S.card : ℝ) ^ n
              * Fmass231 S (n + 1) (Tfin225 S p.1 p.2))
            * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) :=
            mul_le_mul_of_nonneg_right ih' hmnn
        _ = (S.card : ℝ) ^ n
            * (Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
              * Fmass231 S (n + 1) (Tfin225 S p.1 p.2)) := by ring
        _ ≤ (S.card : ℝ) ^ n
            * ((S.card : ℝ)
              * Fmass231 S (n + 1 + 1) (Tfin225 S p.1 p.2)) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hsn n)
        _ = (S.card : ℝ) ^ (n + 1)
            * Fmass231 S (n + 1 + 1) (Tfin225 S p.1 p.2) := by
            rw [pow_succ]
            ring
  have h := hmain n (by omega)
  simpa using h

/-- **HF235 from PairStep241b** (odd `N`): PairCum per pair (§4),
summed over good pairs = `HF235` level inequality. No `KMInput230`,
no level-0 pair bound needed for this reduction. -/
theorem HF235_of_PairStep241b {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (hPair : PairStep241b (kf := kf) S) :
    HF235 (kf := kf) S := by
  classical
  intro r hr1 hrkf
  calc (∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
      ≤ ∑ p ∈ (S ×ˢ S).filter
          (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (S.card : ℝ) ^ (r - 1) * Fmass231 S r (Tfin225 S p.1 p.2) := by
        apply Finset.sum_le_sum
        intro p hp
        exact PairCum_of_PairStep241b hNodd S hPair p hp r hr1 (by omega)
    _ = (S.card : ℝ) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Fmass231 S r (Tfin225 S p.1 p.2) := by
        rw [Finset.mul_sum]

/-- **Weighted aggregate consequence of PairStep241b**:
`Σ_p midRep(T_p)·F_k(T_p) ≤ |S|·Σ_p F_{k+1}(T_p)` (`1≤k<kf`).
(Alone, with only per-pair monotonicity + `F_1≥midRep`, this
aggregate does not imply `HF235` — abstract 2-pair counterexample
in the header numerics discussion; the per-pair form above is the
sufficient remaining.) -/
theorem weighted_sum_of_PairStep241b {kf N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (hPair : PairStep241b (kf := kf) S)
    (k : ℕ) (hk : 1 ≤ k) (hkf : k < kf) :
    (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
          * Fmass231 S k (Tfin225 S p.1 p.2))
      ≤ (S.card : ℝ)
        * ∑ p ∈ (S ×ˢ S).filter
            (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Fmass231 S (k + 1) (Tfin225 S p.1 p.2) := by
  classical
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun p hp => hPair p hp k hk hkf)

/-- **HF235 at produced tuples from PairStep241b** (odd `N` from the
produced tuple; no `KMInput230`, no `TraceAlt242` needed for this
reduction — those enter only downstream `Scale236`/`hBig237`). -/
theorem HF235_produced_of_PairStep241b
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hPair : PairStep241b (kf := kf) (X''.image f)) :
    HF235 (kf := kf) (X''.image f) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNodd⟩ := hprod
  exact HF235_of_PairStep241b hNodd (X''.image f) hPair

end Erdos787Analytic.Sub241bRatioKM

#print axioms Erdos787Analytic.Sub241bRatioKM.Fmass_succ_eq241b
#print axioms Erdos787Analytic.Sub241bRatioKM.Fmass231_nonneg241b
#print axioms Erdos787Analytic.Sub241bRatioKM.Fmass_le_succ241b
#print axioms Erdos787Analytic.Sub241bRatioKM.RatioStep_of_B_le_card241b
#print axioms Erdos787Analytic.Sub241bRatioKM.inter_extSet_one_subset_extSet_snoc241b
#print axioms Erdos787Analytic.Sub241bRatioKM.inter_extSet_one_eq_filter241b
#print axioms Erdos787Analytic.Sub241bRatioKM.pairSet_le_sum_ext_snoc241b
#print axioms Erdos787Analytic.Sub241bRatioKM.midRep_le_pairSet241b
#print axioms Erdos787Analytic.Sub241bRatioKM.sum_ext_snoc_ge_midRep241b
#print axioms Erdos787Analytic.Sub241bRatioKM.sum_midRep_le_Fmass_succ241b
#print axioms Erdos787Analytic.Sub241bRatioKM.PairStep_of_midRep_le_card241b
#print axioms Erdos787Analytic.Sub241bRatioKM.PairCum_of_PairStep241b
#print axioms Erdos787Analytic.Sub241bRatioKM.HF235_of_PairStep241b
#print axioms Erdos787Analytic.Sub241bRatioKM.weighted_sum_of_PairStep241b
#print axioms Erdos787Analytic.Sub241bRatioKM.HF235_produced_of_PairStep241b
