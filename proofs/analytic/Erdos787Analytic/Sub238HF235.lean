import Erdos787Analytic.Sub237HFNum

/-!
# Sub238: HF235 at produced `S` — reduction to a cumulative ratio bound,
unconditional `M ≤ |S|` case, corrected KM-weighted downstream form,
and recheck of `hBig237`

Scratch only: `C:\Temp\opencode\sub238_hf235.lean` (+ `sub238_numeric.py`).
No edits to `proofs/`, `verify_all.py`, `README`. No `lake build`, no
`sorry`/`native_decide`. Verify with
`lake env lean C:\Temp\opencode\sub238_hf235.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.
Imports Sub237HFNum (olean present; transitively Sub235/Sub231/Sub230).

## Verdict (honest)

**HF235 is not proved unconditionally at produced `S` here, and no
finite counterexample to HF235 was found.** What is proved:

* **Reduction (exact).** For any `B ≥ 0` bounding every
  `midRep(Tfin_p)` over good pairs `p`, HF235 at level `r ≥ 1` follows
  from the *cumulative ratio bound*
  `B^{r-1} · Σ_p midRep(Tfin_p) ≤ |S|^{r-1} · G238 S r`
  (`HF235_level_of_cum238`), where
  `G238 S r = Σ_{y∈GT_r}|E_y|·pair(E_y) = Σ_p F_r(Tfin_p)` (Sub237 swap).
  Proof: `Σ midRep^r ≤ B^{r-1}·Σ midRep ≤ B^{r-1}·G238 S 1` (r=1 bound,
  Sub235 `Fmass_one_ge235` + swap), then the cumulative bound.
* **Per-step ratio ⇒ cumulative** (`HF235_of_ratio238`): the hypothesis
  `B·G238 S k ≤ |S|·G238 S (k+1)` for all `k ≥ 1` telescopes to the
  cumulative bound. Numerics (`sub238_numeric.py`): this ratio bound
  holds with margin in every family tested (interval, subgroup
  (equality), AP, CRT/Bohr boxes, two-interval, subgroup cosets,
  subgroup+isolated point (near-equality: ratio `≈h` vs `M/|S|≈h−1`),
  random sets), at all `k` tested (`≤8`, and HF itself to `r=12`).
* **Unconditional case `M ≤ |S|`** (`HF235_of_M_le_card238`): if every
  `midRep(Tfin_p) ≤ |S|`, HF235 holds at every level, for every `S`
  (odd `N` only). Key lemma `G238_succ_ge238`: `G238 S (k+1) ≥ G238 S k`
  for `k ≥ 1`, by the injection `y ↦ (y, y₀)` on GT tuples
  (`extSet38` is unchanged: the new coordinate repeats the `0`-th
  condition). This case covers random-like `S` at tested scales
  (`M/|S| = 0.97` random60, `0.24` random80, `0.30` random300) but
  **not** interval-like (`M/|S| = 6.26` interval50, `18.8` interval150)
  or subgroup-like (`M/|S| = |S|`) `S`; there the cumulative ratio is
  the genuine remaining input (verified numerically: cumulative
  margin `≥1` in all families, equality for subgroup, `1.01` at `r=2`
  for subgroup+one point, `≥2` interval, `≥22` random60 at `r=2`
  growing to `7.5×10⁶` at `r=12`). The Φ/`HF''` route (Sub236) and
  the per-fibre KM extension route both fail exactly here
  (exact numerics: `HF''` ratio `>1` for random200 at `r=2,3,4`:
  `3.95, 13.0, 38.0`; `HF'` ratio `>1` at `r=3,4`: `1.23, 3.49`, and
  for random60 grows to `234` at `r=12`, while HF itself stays
  `<10⁻⁸` there — the `δ(T)=midRep(T)/|T|²` factor, `δ_eff≈0.12`
  random vs `0.50` interval vs `1` subgroup, is essential).
* **Pointwise strengthening is false** (exact numerics in
  `sub238_numeric.py`): for `T=S`, seed `1000`, `N=301`, `|S|=60`:
  `midRep(S)=744`, `F₂(S)=3504`, pointwise ratio at `r=2` is
  `744²/(60·3504)=2.633>1`. So HF235 cannot be proved pair-by-pair
  for arbitrary `T ⊆ S`; aggregation over pairs (equivalently the
  ratio growth of `G238`) is essential. Mechanism at large `r`:
  LHS is dominated by diagonal pairs `a=b` for random `S`
  (share `0.999` at `r=6`, random60), by all pairs equally for
  interval/subgroup. No proof of the `T=Tfin_p` pointwise form is
  claimed here.
* **Corrected downstream form.** `HF_KM238` (KM-weighted LHS:
  `Σ_p (|Tfin_p|²·exp(−C(log(2N/|Tfin_p|))¹²))^r ≤ |S|^{r-1}Σ_p F_r(Tfin_p)`)
  is weaker than HF235 (per-pair KM, Sub235) and suffices downstream:
  `avgPairWeak_level_of_HFKM_HNum238` and the produced assembly
  `avgPairWeak238_produced_of_HFKM_Scale` (levels `r ≥ 2` via
  `Scale236` ⇒ `HNum235`, Sub237; level `1` via Sub235 hybrid input
  `hNum1` as in Sub237). HF235 ⇒ `HF_KM238`
  (`HFKM238_of_HF235238`), so the cumulative-ratio reduction above
  also discharges the corrected form under the same hypothesis.
* **`hBig237` recheck.** The exact bound consumed by Sub237's
  `Scale236_of_big237` (lines 1335–1340 there) is
  `|S|⁴·exp(−C·B¹²)⁴·exp(−2C·Λ₁¹²)/8 ≤ Σ_{|Tfin|≥t0}|Tfin|²`,
  `t0 = |S|·exp(−C·B¹²)/2`, `B = B237 kf = 1000·log kf + 3000`,
  `Λ₁ = B + C·B¹² + 2`; wrapper `Scale236_produced_of_big238238` below
  restates it verbatim and applies Sub237. Elementary routes fall
  short at produced scale (numeric scaled section, `C=1`,
  `kf=10¹⁰⁰⁰` satisfying the budget `C·Λ₁¹² ≤ kf`):
  diagonal pairs give only `Σ_{large}|Tfin|² ≥ |S|³L_KM²/4`
  (short by `exp(log|S| − 2CB¹² − 2CΛ₁¹²)`, `log|S| ≥ kf¹³/2048`
  by Sub227 `log_card_ge_produced227`, i.e. short by
  `≈ exp(10¹³⁰⁰⁰)`); the Cauchy route
  `(Σ|Tfin|)²/#pairs − t0²·#pairs` collapses because its KM lower
  bound for `Σ|Tfin|` loses a factor `exp(−CΛ₁¹²)` against the
  `t0²·#pairs` subtraction (ratio `≈ exp(−CΛ₁¹²)`). So `hBig237`
  remains a hypothesis (flagged), exactly as in Sub237; it is
  verified in scaled models there, but no elementary proof is claimed.

`KMInput230 C` remains a hypothesis (Sub229 scope) where used.
No `sorry`/`native_decide`/`axiom` beyond Mathlib/Classical.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub235CliqueKM
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub225Q1Clique
open Erdos787Analytic.Sub224CloseAvg
open Erdos787Analytic.Sub223AvgPairEighth
open Erdos787Analytic.Sub237HFNum
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub238HF235

set_option maxRecDepth 8192

/-! ## §1. The GT mass `G238` and its monotonicity in `r` -/

/-- `G238 S r = Σ_{y∈GT_r}|E_y|·pair(E_y)`
(= `Σ_{pairs}F_r(Tfin)` by Sub237 `sum_Fmass_pairs_eq236`). -/
noncomputable def G238 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ) : ℝ :=
  ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
    ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
      * ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)

/-- Split `j : Fin (k+1)` into last / castSucc. -/
theorem fin_eq_last_or_cast238 {k : ℕ} (j : Fin (k + 1)) :
    j = Fin.last k ∨ ∃ i : Fin k, j = Fin.castSucc i := by
  by_cases hj : j = Fin.last k
  · exact Or.inl hj
  · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hj
    exact Or.inr ⟨i, hi.symm⟩

/-- Appending the `0`-th coordinate does not change `E_y` (`k ≥ 1`):
the new condition is the old `j = 0` condition. -/
theorem extSet38_snoc_self238 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} (hk : 1 ≤ k) (y : Fin k → ZMod N) :
    Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y (y ⟨0, by omega⟩))
      = Sub38ExtensionEnergy.extSet38 S k y := by
  ext a
  rw [Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS,
    Sub38ExtensionEnergy.mem_extSet38_iff_mem_and_mem_twoS]
  constructor
  · rintro ⟨haS, h⟩
    refine ⟨haS, fun i => ?_⟩
    have hi := h (Fin.castSucc i)
    rwa [Fin.snoc_castSucc] at hi
  · rintro ⟨haS, h⟩
    refine ⟨haS, fun j => ?_⟩
    rcases fin_eq_last_or_cast238 j with rfl | ⟨i, rfl⟩
    · rw [Fin.snoc_last]
      exact h ⟨0, by omega⟩
    · rw [Fin.snoc_castSucc]
      exact h i

/-- Appending the `0`-th coordinate preserves pairwise goodness
(`k ≥ 1`): pairs against the new last coordinate are the `(0, i)`
pairs of `y` (or the diagonal `2y₀ ∈ 2S` for `i = 0`). -/
theorem mem_goodTuples_snoc_self238 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} (hk : 1 ≤ k) {y : Fin k → ZMod N}
    (hy : y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k) :
    Fin.snoc y (y ⟨0, by omega⟩)
      ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1) := by
  obtain ⟨hyS, hypair⟩ := Sub31ZModConfig.mem_goodTuples_midpointGoodPred hy
  apply Sub91SamplerGlue.mem_goodTuples_midpointGoodPred_of_forall
  · intro j
    rcases fin_eq_last_or_cast238 j with rfl | ⟨i, rfl⟩
    · rw [Fin.snoc_last]
      exact hyS ⟨0, by omega⟩
    · rw [Fin.snoc_castSucc]
      exact hyS i
  · intro i j hij
    rcases fin_eq_last_or_cast238 i with rfl | ⟨i', rfl⟩ <;>
      rcases fin_eq_last_or_cast238 j with rfl | ⟨j', rfl⟩
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (not_lt.mpr (Fin.le_last _))
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hi0 : i' = ⟨0, by omega⟩
      · have hyi : y i' = y ⟨0, by omega⟩ := congrArg y hi0
        rw [hyi]
        exact ⟨y ⟨0, by omega⟩, hyS ⟨0, by omega⟩, rfl⟩
      · have hpos : (⟨0, by omega⟩ : Fin k) < i' := by
          show (0 : ℕ) < i'.val
          exact Nat.pos_of_ne_zero (fun hv => hi0 (Fin.ext hv))
        obtain ⟨z, hzS, hz⟩ := hypair ⟨0, by omega⟩ i' hpos
        refine ⟨z, hzS, ?_⟩
        rw [add_comm (y i') (y ⟨0, by omega⟩)]
        exact hz
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hypair i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- `pair(E_{(y,y₀)}) = pair(E_y)` (same extension set). -/
theorem pairEnergy38_snoc_self238 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} (hk : 1 ≤ k) (y : Fin k → ZMod N) :
    Sub38ExtensionEnergy.pairEnergy38 S (k + 1) (Fin.snoc y (y ⟨0, by omega⟩))
      = Sub38ExtensionEnergy.pairEnergy38 S k y := by
  unfold Sub38ExtensionEnergy.pairEnergy38
  rw [extSet38_snoc_self238 S hk y]

/-- **Monotonicity** `G238 S k ≤ G238 S (k+1)` for `k ≥ 1`
(injection `y ↦ Fin.snoc y (y 0)`, extension set unchanged). -/
theorem G238_succ_ge238 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {k : ℕ} (hk : 1 ≤ k) : G238 S k ≤ G238 S (k + 1) := by
  have hsub : (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).image
        (fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩))
      ⊆ goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact mem_goodTuples_snoc_self238 S hk hy
  have hinj : ∀ x ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
      ∀ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
      ((fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩))
        : (Fin k → ZMod N) → (Fin (k + 1) → ZMod N)) x
        = ((fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩))
          : (Fin k → ZMod N) → (Fin (k + 1) → ZMod N)) y → x = y := by
    intro x _ y _ hxy
    funext i
    have h := congrFun hxy (Fin.castSucc i)
    simpa [Fin.snoc_castSucc] using h
  calc G238 S k
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) (Fin.snoc y (y ⟨0, by omega⟩))).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1)
                (Fin.snoc y (y ⟨0, by omega⟩)) : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [extSet38_snoc_self238 S hk y, pairEnergy38_snoc_self238 S hk y]
    _ = ∑ z ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) k).image
          (fun y : Fin k → ZMod N => Fin.snoc y (y ⟨0, by omega⟩)),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) z).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) z : ℕ) : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ z ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (k + 1),
          ((Sub38ExtensionEnergy.extSet38 S (k + 1) z).card : ℝ)
            * ((Sub38ExtensionEnergy.pairEnergy38 S (k + 1) z : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = G238 S (k + 1) := rfl

/-- `G238 S 1 ≤ G238 S r` for `r ≥ 1` (chain of `G238_succ_ge238`). -/
theorem G238_one_le238 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {r : ℕ} (hr : 1 ≤ r) : G238 S 1 ≤ G238 S r := by
  induction r, hr using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih => exact le_trans ih (G238_succ_ge238 S hn)

/-! ## §2. HF235 from the cumulative ratio bound; the `M ≤ |S|` case -/

/-- `Σ_{pairs}midRep(Tfin) ≤ G238 S 1` (odd `N`): pointwise
`midRep(T) ≤ F₁(T)` (Sub235) summed, then the swap identity. -/
theorem sum_midRep_le_G238_one238 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2))
      ≤ G238 S 1 := by
  classical
  have hper : ∀ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2)
        ≤ Erdos787Analytic.Sub231WeakFibre.Fmass231 S 1 (Tfin225 S p.1 p.2) :=
    fun p _ => Fmass_one_ge235 hNodd
      (fun x hx => ((mem_Tfin225 S p.1 p.2 x).mp hx).1)
  have hsum := Finset.sum_le_sum hper
  rw [sum_Fmass_pairs_eq236 S 1] at hsum
  exact hsum

/-- **HF235 level from the cumulative ratio bound**: if `B ≥ 0` bounds
every `midRep(Tfin_p)` and
`B^{r-1}·Σ_p midRep(Tfin_p) ≤ |S|^{r-1}·G238 S r`, then the HF235
level inequality holds at `r ≥ 1`. No doubling/KM hypothesis. -/
theorem HF235_level_of_cum238 {N : ℕ} [NeZero N] (_hNodd : Odd N)
    (S : Finset (ZMod N)) {B : ℝ} (_hBnn : 0 ≤ B)
    (hB : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ B)
    (hCum : ∀ r : ℕ, 1 ≤ r →
        B ^ (r - 1)
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2))
        ≤ (S.card : ℝ) ^ (r - 1) * G238 S r)
    (r : ℕ) (hr : 1 ≤ r) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) := by
  classical
  have hper : ∀ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
      Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r
        ≤ B ^ (r - 1) * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := by
    intro p hp
    have hxnn := midRepSum44_nonneg235 (Tfin225 S p.1 p.2)
    have hpow : Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ (r - 1)
        ≤ B ^ (r - 1) := pow_le_pow_left₀ hxnn (hB p hp) _
    have heq : Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r
        = Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ (r - 1)
          * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpow hxnn
  have hsum1 := Finset.sum_le_sum hper
  have hfactor : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        B ^ (r - 1) * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2))
      = B ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := by
    rw [Finset.mul_sum]
  have hswap : (∑ p ∈ (S ×ˢ S).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2))
      = G238 S r := sum_Fmass_pairs_eq236 S r
  calc (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ^ r)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          B ^ (r - 1) * Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := hsum1
    _ = B ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) := hfactor
    _ ≤ (S.card : ℝ) ^ (r - 1) * G238 S r := hCum r hr
    _ = (S.card : ℝ) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) := by
        rw [hswap]

/-- **HF235 from the cumulative ratio bound** (all levels `1 ≤ r < kf`). -/
theorem HF235_of_cum238 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {B : ℝ} (hBnn : 0 ≤ B)
    (hB : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ B)
    (hCum : ∀ r : ℕ, 1 ≤ r →
        B ^ (r - 1)
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2))
        ≤ (S.card : ℝ) ^ (r - 1) * G238 S r) :
    HF235 (kf := kf) S := by
  intro r hr1 _
  exact HF235_level_of_cum238 hNodd S hBnn hB hCum r hr1

/-- **HF235 in the case `max_p midRep(Tfin_p) ≤ |S|`** (unconditional
in `S`, odd `N` only): the cumulative bound with `B = |S|` follows
from `ΣmidRep ≤ G238 S 1 ≤ G238 S r`. -/
theorem HF235_of_M_le_card238 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N))
    (hM : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ (S.card : ℝ)) :
    HF235 (kf := kf) S := by
  classical
  have hsum1 := sum_midRep_le_G238_one238 hNodd S
  refine HF235_of_cum238 hNodd S (Nat.cast_nonneg _) hM (fun r hr => ?_)
  exact mul_le_mul_of_nonneg_left
    (le_trans hsum1 (G238_one_le238 S hr)) (pow_nonneg (Nat.cast_nonneg _) _)

/-- **HF235 from the per-step ratio bound**
`B·G238 S k ≤ |S|·G238 S (k+1)` (`k ≥ 1`), telescoped to the
cumulative bound. -/
theorem HF235_of_ratio238 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) {B : ℝ} (hBnn : 0 ≤ B)
    (hB : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        Sub44Propagation.midRepSum44 (Tfin225 S p.1 p.2) ≤ B)
    (hRatio : ∀ k : ℕ, 1 ≤ k → B * G238 S k ≤ (S.card : ℝ) * G238 S (k + 1)) :
    HF235 (kf := kf) S := by
  classical
  have hsum1 := sum_midRep_le_G238_one238 hNodd S
  refine HF235_of_cum238 hNodd S hBnn hB (fun r hr => ?_)
  -- cumulative bound by induction on `r ≥ 1`, then `ΣmidRep ≤ G238 S 1`
  have hcumG : ∀ r : ℕ, 1 ≤ r →
      B ^ (r - 1) * G238 S 1 ≤ (S.card : ℝ) ^ (r - 1) * G238 S r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hpowB : B ^ (n + 1 - 1) = B * B ^ (n - 1) := by
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
      have hpowS : (S.card : ℝ) ^ (n + 1 - 1) = (S.card : ℝ) ^ (n - 1) * (S.card : ℝ) := by
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
      calc B ^ (n + 1 - 1) * G238 S 1
          = B * (B ^ (n - 1) * G238 S 1) := by rw [hpowB]; ring
        _ ≤ B * ((S.card : ℝ) ^ (n - 1) * G238 S n) :=
            mul_le_mul_of_nonneg_left ih hBnn
        _ = (S.card : ℝ) ^ (n - 1) * (B * G238 S n) := by ring
        _ ≤ (S.card : ℝ) ^ (n - 1) * ((S.card : ℝ) * G238 S (n + 1)) :=
            mul_le_mul_of_nonneg_left (hRatio n hn) (pow_nonneg (Nat.cast_nonneg _) _)
        _ = (S.card : ℝ) ^ (n + 1 - 1) * G238 S (n + 1) := by rw [hpowS]; ring
  exact le_trans
    (mul_le_mul_of_nonneg_left hsum1 (pow_nonneg hBnn _)) (hcumG r hr)

/-! ## §3. Corrected KM-weighted downstream form `HF_KM238` -/

/-- **Corrected HF (KM-weighted)**: the KM main term over pairs is
dominated by `|S|^{r-1}·Σ_p F_r(Tfin_p)`. Weaker than HF235
(per-pair KM); suffices for `AvgPairWeak231` with `Scale236`. -/
def HFKM238 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (C : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
        (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
          * Real.exp (-(C * (Real.log (2 * (N : ℝ)
              / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
      ≤ (S.card : ℝ) ^ (r - 1)
        * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
            Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2)

/-- **HF235 ⇒ HF_KM238** (per-pair KM lower bound on `midRep`). -/
theorem HFKM238_of_HF235238 {C : ℝ}
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    (hF : HF235 (kf := kf) S) : HFKM238 (kf := kf) S C := by
  classical
  intro r hr1 hrkf
  refine le_trans ?_ (hF r hr1 hrkf)
  apply Finset.sum_le_sum
  intro p _
  exact pow_le_pow_left₀
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (midRep_ge_KM235 hKM (Tfin225 S p.1 p.2)) r

/-- **Weak level bound from `HF_KM238` + `HNum235` level hypothesis**
(Sub235 `avgPairWeak_level_of_HF_HNum235` with the KM step replaced
by `HF_KM238` directly). -/
theorem avgPairWeak_level_of_HFKM_HNum238
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hSpos : 0 < S.card)
    {τ₁ K C : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) (hr : 1 ≤ r)
    (hFKM : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        ≤ (S.card : ℝ) ^ (r - 1)
          * ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2))
    (hNum : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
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
  have hdivle : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          (((Tfin225 S p.1 p.2).card : ℝ) ^ 2
            * Real.exp (-(C * (Real.log (2 * (N : ℝ)
                / (((Tfin225 S p.1 p.2).card : ℝ)))) ^ 12))) ^ r)
        / (S.card : ℝ) ^ (r - 1)
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) := by
    rw [div_le_iff₀ (pow_pos hsposR _)]
    exact le_trans hFKM (le_of_eq (mul_comm _ _))
  have hMass : Sub44Propagation.tau44 τ₁ K r
          * (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
              (((Tfin225 S p.1 p.2).card : ℝ)) ^ r)
        + 2 * Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ) ^ 2
      ≤ ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S),
          Erdos787Analytic.Sub231WeakFibre.Fmass231 S r (Tfin225 S p.1 p.2) :=
    le_trans hNum hdivle
  exact Erdos787Analytic.Sub231WeakFibre.avgPairWeak_level_of_Fmass231 hSpos
    hτ₁pos hKpos r hr hMass

/-- **Produced assembly with the corrected form**: `KMInput230 C` +
`HFKM238` + `Scale236` (levels `r ≥ 2`, Sub237) + Sub235 level-1
numeric hypothesis ⇒ `AvgPairWeak231` at produced tuples. -/
theorem avgPairWeak238_produced_of_HFKM_Scale {C : ℝ} (hCnn : 0 ≤ C)
    (hKM : Erdos787Analytic.Sub230KMHp1.KMInput230 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    (hFKM : HFKM238 (kf := kf) (X''.image f) C)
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
    exact avgPairWeak_level_of_HFKM_HNum238 hSpos hτpos hKpos r hr1
      (hFKM r hr1 hrkf)
      (HNum235_of_scale236 hCnn hSpos hScale r hr2 hrkf)

/-! ## §4. Exact `hBig237` consumed by Scale236 (recheck) -/

/-- **Exact big-pair bound `hBig237`** (verbatim Sub237
`Scale236_of_big237` hypothesis, lines 1335–1340 there):
`Σ_{|Tfin|≥t0}|Tfin|² ≥ |S|⁴L⁴exp(−2CΛ₁¹²)/8` with
`t0 = |S|L/2`, `L = exp(−C·B237(kf)¹²)`, `Λ₁ = B237 + C·B237¹² + 2`.
This is the *only* lower bound on `Σ_{large}|Tfin|²` that the
Scale236 closure consumes (see header: elementary diagonal/Cauchy
routes fall short at produced scale). -/
theorem Scale236_produced_of_big238238 {C : ℝ} (hC : 0 < C)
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
      (8 * Real.exp (363 * (kf : ℝ))) C :=
  Erdos787Analytic.Sub237HFNum.Scale236_produced_of_big237 hC hkfBig hprod hBig

/-- **Produced HF235 under the cumulative ratio bound at produced
tuples** (odd `N` from the produced package; `B` bounding all
`midRep(Tfin_p)`, cumulative bound as hypothesis — verified
numerically in all scaled families, see header). -/
theorem HF235_produced238_of_cum238 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f)
    {B : ℝ} (hBnn : 0 ≤ B)
    (hB : ∀ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
        (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
        Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2) ≤ B)
    (hCum : ∀ r : ℕ, 1 ≤ r →
        B ^ (r - 1)
          * (∑ p ∈ ((X''.image f) ×ˢ (X''.image f)).filter
              (fun p => p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 (X''.image f)),
              Sub44Propagation.midRepSum44 (Tfin225 (X''.image f) p.1 p.2))
        ≤ ((X''.image f).card : ℝ) ^ (r - 1) * G238 (X''.image f) r) :
    HF235 (kf := kf) (X''.image f) := by
  have hNodd : Odd N := hprod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact HF235_of_cum238 hNodd _ hBnn hB hCum

end Erdos787Analytic.Sub238HF235

#print axioms Erdos787Analytic.Sub238HF235.fin_eq_last_or_cast238
#print axioms Erdos787Analytic.Sub238HF235.extSet38_snoc_self238
#print axioms Erdos787Analytic.Sub238HF235.mem_goodTuples_snoc_self238
#print axioms Erdos787Analytic.Sub238HF235.G238_succ_ge238
#print axioms Erdos787Analytic.Sub238HF235.G238_one_le238
#print axioms Erdos787Analytic.Sub238HF235.sum_midRep_le_G238_one238
#print axioms Erdos787Analytic.Sub238HF235.HF235_level_of_cum238
#print axioms Erdos787Analytic.Sub238HF235.HF235_of_cum238
#print axioms Erdos787Analytic.Sub238HF235.HF235_of_M_le_card238
#print axioms Erdos787Analytic.Sub238HF235.HF235_of_ratio238
#print axioms Erdos787Analytic.Sub238HF235.HFKM238_of_HF235238
#print axioms Erdos787Analytic.Sub238HF235.avgPairWeak_level_of_HFKM_HNum238
#print axioms Erdos787Analytic.Sub238HF235.avgPairWeak238_produced_of_HFKM_Scale
#print axioms Erdos787Analytic.Sub238HF235.Scale236_produced_of_big238238
#print axioms Erdos787Analytic.Sub238HF235.HF235_produced238_of_cum238
