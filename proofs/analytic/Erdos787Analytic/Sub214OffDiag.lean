import Erdos787Analytic.Sub213AvgRep
import Erdos787Analytic.Sub209Hp1Prod

/-!
# Sub214: `OffDiagAvg213` at produced tuples — incidence attempt, exact
# pair-weighted remaining inequality, and reduction to the counting step

Scratch only: `C:\Temp\opencode\sub214_offdiag.lean`. No edits to `proofs/`,
`verify_all.py`, `README`. No `lake build`, no `sorry`/`native_decide`. Verify
with `lake env lean C:\Temp\opencode\sub214_offdiag.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verdict (summary)

`OffDiagAvg213` (the `midRepSum44` off-diagonal bound of Sub213) is **not
proved** here from the produced-tuple data. What is proved:

1. **Exact definitions and the `r`-range actually consumed (§1).**
   `tau44 τ₁ K r = τ₁/(2K)^(r-1)` (truncated subtraction), so
   `tau44 τ₁ K (r+1) = τ₁/(2K)^r` and `sigma44 τ₁ K N r * N = tau44 τ₁ K (r+1)`
   (`Sub44Propagation.sigma44_mul_N`).  In `nearAmbient212`
   (`Sub212HrepDown.lean:833-848`) `AvgRep212` is consumed only through
   `sum_goodExtensions_ge_of_avgRep212` at levels `r < kf`, producing
   `hStepAvg` (∀ `r < kf`), which feeds
   `exists_injective_midpoint_config_avg212`.  Levels `r ≥ kf` of
   `AvgRep212`/`OffDiagAvg213` are never used downstream.
   The `count_y` in `hStepAvg` is **not** `|E_y|` and not `|E_{r+1}|`:
   by `filter_goodExtensions_eq_extSet38_filter` (proved here as
   `count_filter214`),
   `count_y = #{a ∈ E_y : τ(r+1) ≤ |E_{r+1}(snoc y a)|}`, where
   `E_y = extSet38 S r y = {a ∈ S : ∀ j, y j + a ∈ 2S}`,
   `E_{r+1}(snoc y a) = {b ∈ E_y : a + b ∈ 2S}`, and
   `Σ_{a∈E_y} |E_{r+1}(snoc y a)| = pairEnergy38 S r y`.
   `goodPrefixes S τ r ⊆ S^r` (pairwise-good tuples with `τ(r) ≤ |E_y|`
   for `r ≥ 1`), hence `#good_r ≤ |S|^r` (`card_goodPrefixes_le214`).

2. **Incidence identities and why the elementary bounds do not close (§2).**
   Proved: `Σ_{y∈(ZMod N)^r} |E_y| = |S|^(r+1)` for odd `N`
   (`sum_card_extSet38_univ214`: double-count `a∈S`, `|2S-a|=|S|`),
   Markov `#good_r · τ(r) ≤ |S|^(r+1)` (`markov_goodPrefixes214`), and the
   `r=1` second-moment bound `Σ_y |E_y|² ≥ |S|⁴/N`
   (`sq_card_le_sum_sq214`, Cauchy over all `y∈ZMod N`).
   These do **not** imply the needed bound:
   * Diagonal (`pair ≥ |E|`, i.e. weighted term `≥1`) gives only
     `Σcount ≥ Σ|E| - τ(r+1)#good` after reverse Markov — useless when
     `2τ(r+1) > 1`, which at produced tuples holds at **every** level
     `r < kf` (`one_lt_two_tau44_succ_of214` gives the sufficient
     cardinality condition `(2K)^(r+1) < 2|S|`; produced scale:
     `log|S| ≥ kf^13 - O(kf)` from Sub83/Sub212's `hlogN` + density,
     while `log((2K)^(r+1)) ≤ 363·kf·(kf+1)` for `r < kf`, and
     `kf ≥ 115200·C₁²`, so `kf^13 ≫ 363·kf²`).
   * Bad-fibre subtraction over all `y`: `Σ_{|E_y|<τ(r)}|E_y| ≤ τ(r)·N^r`.
     The ratio to `Σ_all|E| = |S|^(r+1)` is `τ(r)/(α^r|S|)`, `α=|S|/N`.
     At `r=1` this is `τ₁/(α|S|) ≈ c/α ≫ 1` for interval-like `S`
     (`τ₁≈|S|/4`), so `Σ_all|E|² - τ₁Σ_all|E|` (the `r=1` second-moment
     lower bound for good fibres) is negative: numerically
     `N=1009, |S|=50, α≈0.05`: `α|S|³=6250` vs bad bound
     `τ₁|S|²=31250`.  For `r≥2` the threshold ratio is fine, but
     `good_r` is the *pairwise*-good subset: most threshold-good mass
     sits on non-pairwise tuples (random-set heuristic: pairwise-good
     fraction `α^{r(r-1)/2}` of `S^r`), so bounds over all `y` or over
     `S^r` lose a factor `α^{-r(r-1)/2}`, super-polynomial in `r`, which
     at `r≈kf` dwarfs any `K^r` margin.  (Two-interval numerics below:
     `Σ_{S²}|E|=29370` vs `Σ_{good}|E|=28610` — non-pairwise fibres with
     `E_y≠∅` exist and carry mass.)
   * Jensen/zero-frequency second moment
     `Σ_all|E_y|² ≥ α^r|S|^(r+2)` (proved in §2b:
     `sum_sq_card_extSet38_univ214` exact identity +
     `sum_sq_card_ge214`) and the hp1-only variant
     `Σ_all|E_y|² ≥ |S|^(r+2)/K^{2r}` both lose `K^{2r}` (resp. `α^{-r}`
     relative to the typical size) against the needed
     `|S|^(r+2)/(2K)^r` coming from `(1/|E_y| ≥ 1/|S|)` + `#good ≤ |S|^r`;
     the unweighted-to-weighted transfer is false in general
     (Sub212 `unweighted_countermodel212`).

3. **Exact remaining inequality (§3): the pair-weighted form.**
   Since downstream only needs `hStepAvg`, and
   `midRepSum44 (E_y) ≤ pairEnergy38 S r y` (odd `N`), the *pair* version
   ```text
   AvgPair214 S τ₁ K : ∀ r, 2·τ(r+1)·#good_r ≤ Σ_{y∈good_r} pair_y/|E_y|
   ```
   is strictly weaker than `AvgRep212` (proved:
   `avgPair214_of_avgRep212214`) and still implies `hStepAvg` at each
   level (`sum_goodExtensions_ge_of_avgPair_level214`, the Sub212
   reverse-Markov proof with `midRep` replaced by `pair`).
   Equivalently (proved iff, §3) it is the off-diagonal pair bound
   `OffDiagPair214`.  Level `0` is free for `τ₁=tau1Canon S`
   (`avgPair_level_zero214`, from Sub212 level-0 equality +
   `midRep ≤ pair`), and every level with `2τ(r+1) ≤ 1` is free by the
   diagonal `pair ≥ |E|` (`avgPair_level_of_two_tau_le_one214`).
   **The exact remaining input is `OffDiagPair214`/`AvgPair214` at
   levels `1 ≤ r < kf`** (all of them nontrivial at produced scale, §2),
   at produced tuples `S = X''.image f`, `τ₁ = tau1Canon S`,
   `K = 8·exp(363·kf)`.  `hp1` for `S` (the level-1 bound giving
   `τ₁ ≥ |S|/(2K)`, `tau1Canon_ge214`) is available verbatim from
   Sub209 (`hp1_of_producedTuple214`) modulo the flagged hypothesis
   `InitFirstOrWeak196` (Sub196); it is *not* sufficient by itself for
   the fibre sums, per §2.

4. **Numerics (scratch `sub214_numeric.py`, brute force over `S^r`,
   `r ≤ 3`, intervals/APs/two-intervals/subgroup coset/random control).**
   `AvgRep212` (hence `OffDiagAvg213`) holds for intervals with margin
   `≈ K/Kmin` at `r=1` growing like `(2K)^r/r²`:
   `N=1009, S=[0,50)`, `K=20` (`Kmin=2`): AvgRep ratios
   `r=1: 20.0, r=2: 800, r=3: 32000`; tight `K=5`: `5.0, 50, 500`.
   Even-length (parity) intervals behave identically (AvgRep true;
   the Sub213 sampler obstruction is to the *route*, not the statement).
   Subgroup coset (`ZMod 945`): ratio `40` at `r=1, K=20`.
   Random control (`n=50, α≈0.05`): AvgRep ratio `20` at the scaled
   `K=31`, but the unweighted sufficient target
   `Σ_good midRep ≥ |S|^(r+2)/(2K)^r` **fails** (ratio `0.082` at `r=1`),
   confirming §2: unweighted incidence targets are false/too strong,
   while the weighted statement holds.  Random-set asymptotics at
   produced scale (`α^{-1} = poly(kf) ≪ K = exp(363kf)`, `|S|` with
   `log|S| ≳ kf^13`): typical good fibre has
   `pair/|E| ≈ 1 + α|E| ≈ α^(r+1)|S|` vs needed
   `2τ(r+1) ≈ α|S|/(2K)^r`, margin `(2αK)^r ≫ 1`; interval margin `≈K`;
   subgroup margin `≈4K`.  So both `OffDiagAvg213` and the weaker
   `OffDiagPair214` are heuristic-true at produced parameters with
   margin at least `α²K` (random) — but every unconditional incidence
   bound above loses a factor `K`, `α^{-1}`, or `α^{-r²/2}` against
   that margin, which is why this file isolates `OffDiagPair214` as
   the exact remaining inequality rather than claiming a proof.
-/

open Erdos787Analytic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub214OffDiag

set_option maxRecDepth 8192

/-! ## §1. Exact definitions, `r`-range, and the `count_y` identification -/

/- **Range actually used downstream.** `nearAmbient212` (Sub212)
consumes `AvgRep212` only via `sum_goodExtensions_ge_of_avgRep212` at
levels `r < kf` (its `hStepAvg` is `∀ r < kf`).  Hence the pair-weighted
level bound at `r < kf` (proved to give `hStepAvg` in §3) is exactly
the downstream need; `OffDiagAvg213` at `r ≥ kf` is never used. -/

/-- `σ_r · N = τ(r+1)` where `σ_r = sigma44 τ₁ K N r`
(`Sub44Propagation.sigma44_mul_N`, restated). -/
theorem sigma44_mul_N214 {τ₁ K : ℝ} {N : ℕ} (hN : (N : ℝ) ≠ 0) (r : ℕ) :
    Sub44Propagation.sigma44 τ₁ K N r * (N : ℝ)
      = Sub44Propagation.tau44 τ₁ K (r + 1) :=
  Sub44Propagation.sigma44_mul_N hN r

/-- **The `count_y` in `hStepAvg`, identified.** For a good `r`-prefix
`y`, the extension filter defining `count_y` equals the filter of
`E_y = extSet38 S r y` by the next-level threshold:
`count_y = #{a ∈ E_y : τ(r+1) ≤ |E_{r+1}(snoc y a)|}`.
In particular `count_y ≤ |E_y|`, with equality only if every
`a ∈ E_y` has a good snoc-extension; and
`Σ_{a∈E_y} |E_{r+1}(snoc y a)| = pairEnergy38 S r y`
(`sum_extCount_snoc_cast_eq_pairEnergy38_extSet`). -/
theorem count_filter214 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ : ℕ → ℝ}
    {r : ℕ} {y : Fin r → ZMod N} (hy : y ∈ goodPrefixes S τ r) :
    Finset.univ.filter
        (fun a => Sub31ZModConfig.midpointGoodPred S r y a
          ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))
      = (Sub38ExtensionEnergy.extSet38 S r y).filter
          (fun a => τ (r + 1)
            ≤ ((Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).card : ℝ)) := by
  rw [Sub38ExtensionEnergy.filter_goodExtensions_eq_extSet38_filter hy]
  apply Finset.filter_congr
  intro a _
  rw [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38]

/-- **Good prefixes live in `S^r`.** `#good_r ≤ |S|^r` for every
threshold sequence `τ` (good tuples have all coordinates in `S`). -/
theorem card_goodPrefixes_le214 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ : ℕ → ℝ) (r : ℕ) :
    (goodPrefixes S τ r).card ≤ S.card ^ r := by
  have hsub : goodPrefixes S τ r ⊆ Fintype.piFinset (fun _ => S) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    exact (Sub31ZModConfig.mem_goodTuples_midpointGoodPred
      (goodPrefixes_subset_goodTuples S τ r hy)).1
  calc (goodPrefixes S τ r).card
      ≤ (Fintype.piFinset (fun _ => S)).card := Finset.card_le_card hsub
    _ = S.card ^ r := by
        rw [Fintype.card_piFinset]
        simp

/-! ## §2. Incidence: exact first moment, Markov bound, second moment -/

/-- `|2S| = |S|` for odd `N` (doubling is injective on `ZMod N`). -/
theorem twoS38_card214 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N)) :
    (Sub38ExtensionEnergy.twoS38 S).card = S.card := by
  have hinj : Function.Injective (fun z : ZMod N => z + z) :=
    fun x y h => injective_add_self_of_odd hNodd h
  unfold Sub38ExtensionEnergy.twoS38
  exact Finset.card_image_of_injective S hinj

/-- **Exact first moment over all tuples.** For odd `N`,
`Σ_{y∈(ZMod N)^r} |E_y| = |S|^(r+1)`.
Proof: double-count `{(y,a) : a ∈ E_y}`; for fixed `a∈S` the
condition on `y` is `y_j ∈ 2S - a` for all `j`, giving `|S|^r`
tuples (`|2S-a|=|S|`). -/
theorem sum_card_extSet38_univ214 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) :
    ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        (Sub38ExtensionEnergy.extSet38 S r y).card
      = S.card ^ (r + 1) := by
  classical
  have hTcard : (Sub38ExtensionEnergy.twoS38 S).card = S.card :=
    twoS38_card214 hNodd S
  have hexp : ∀ y : Fin r → ZMod N,
      (Sub38ExtensionEnergy.extSet38 S r y).card
        = ∑ a ∈ S, (if (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
            then 1 else 0) := by
    intro y
    rw [Sub38ExtensionEnergy.extSet38_eq_filter, Finset.card_filter]
  have hinj_sub : ∀ a : ZMod N,
      Function.Injective (fun t : ZMod N => t - a) := by
    intro a x y h
    have h2 := congrArg (· + a) h
    simpa using h2
  have hinner : ∀ a ∈ S,
      (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        (if (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
          then (1 : ℕ) else 0))
        = S.card ^ r := by
    intro a _
    rw [← Finset.card_filter]
    have hset : Finset.univ.filter
          (fun y : Fin r → ZMod N =>
            ∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
        = Fintype.piFinset
            (fun _ => (Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_image]
      constructor
      · intro h j
        exact ⟨y j + a, h j, by simp⟩
      · intro h j
        obtain ⟨t, ht, ht_eq⟩ := h j
        have : y j + a = t := by
          rw [← ht_eq]
          simp
        rw [this]
        exact ht
    rw [hset, Fintype.card_piFinset]
    simp [hTcard, Finset.card_image_of_injective _
      (hinj_sub a)]
  calc (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          (Sub38ExtensionEnergy.extSet38 S r y).card)
      = ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          ∑ a ∈ S, (if (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hexp y)
    _ = ∑ a ∈ S, ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          (if (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ _a ∈ S, S.card ^ r := Finset.sum_congr rfl hinner
    _ = S.card ^ (r + 1) := by
        rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Real-cast first moment: `Σ_y (|E_y| : ℝ) = |S|^(r+1)`. -/
theorem sum_card_extSet38_univ_cast214 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) :
    ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
      = (S.card : ℝ) ^ (r + 1) := by
  have h := sum_card_extSet38_univ214 hNodd S r
  have hcast : (((∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        (Sub38ExtensionEnergy.extSet38 S r y).card) : ℕ) : ℝ)
      = ((S.card ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hcast
  exact hcast

/-- **Markov bound on `#good_r`.** For `r ≥ 1`,
`τ(r) · #good_r ≤ |S|^(r+1)` (each good fibre has `|E_y| ≥ τ(r)`,
and `Σ_{all y}|E_y| = |S|^(r+1)`). -/
theorem markov_goodPrefixes214 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {r : ℕ} (hr : 1 ≤ r) :
    Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ (r + 1) := by
  have hle1 : Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have heq : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.tau44 τ₁ K r)
        = Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← heq]
    exact Finset.sum_le_sum (fun y hy =>
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
  have hle2 : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_card_extSet38_univ_cast214 hNodd S r] at hle2
  exact le_trans hle1 hle2

/-- **Second moment at level 1 (Cauchy over all `y`).**
`|S|⁴ ≤ N · Σ_{y} |E_y|²` (sum over `y : Fin 1 → ZMod N`).
Equivalently `Σ_y|E_y|² ≥ α|S|³` with `α=|S|/N`.  As discussed in the
header, subtracting the bad-fibre bound `τ₁·Σ|E_y| = τ₁|S|²` leaves
`|S|²(α|S| - τ₁)`, which is `≤ 0` whenever `τ₁ ≥ α|S|` (e.g.
interval-like `S` at produced scale), so this bound alone cannot
lower-bound the good-fibre second moment at `r=1`. -/
theorem sq_card_le_sum_sq214 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (S.card : ℝ) ^ 4 ≤ (N : ℝ)
      * ∑ y : Fin 1 → ZMod N,
          ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ^ 2 := by
  have hsumR : ∑ y : Fin 1 → ZMod N,
        ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ)
      = (S.card : ℝ) ^ 2 := by
    have h := sum_card_extSet38_univ_cast214 hNodd S 1
    simpa using h
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 1 → ZMod N))
    (fun _ => (1 : ℝ)) (fun y => ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ))
  have hcarduniv : ((Finset.univ : Finset (Fin 1 → ZMod N)).card : ℝ) = (N : ℝ) := by
    simp
  simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hCauchy
  rw [hsumR, hcarduniv] at hCauchy
  have heq : (S.card : ℝ) ^ 4 = ((S.card : ℝ) ^ 2) ^ 2 := by ring
  rw [heq]
  exact hCauchy

/-! ## §2b. Exact second moment and its Jensen lower bound -/

/-- **Exact second moment over all tuples.**
`Σ_{y∈(ZMod N)^r} |E_y|² = Σ_{a,b∈S} |(2S-a) ∩ (2S-b)|^r`
for odd or even `N` (no oddness needed: `2S` is the dilate image,
`|2S-a|` translation counts are used only through the intersection
sets).  Proof: double-count `{(y,a,b) : a,b ∈ E_y}`. -/
theorem sum_sq_card_extSet38_univ214 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (r : ℕ) :
    ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        (Sub38ExtensionEnergy.extSet38 S r y).card ^ 2
      = ∑ ab ∈ S ×ˢ S,
          (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.1))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.2))).card ^ r := by
  classical
  have hexp : ∀ y : Fin r → ZMod N,
      (Sub38ExtensionEnergy.extSet38 S r y).card ^ 2
        = ∑ a ∈ S, ∑ b ∈ S,
            (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S))
              then (1 : ℕ) else 0) := by
    intro y
    have h1 : (Sub38ExtensionEnergy.extSet38 S r y).card
        = ∑ a ∈ S, (if (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
            then (1 : ℕ) else 0) := by
      rw [Sub38ExtensionEnergy.extSet38_eq_filter, Finset.card_filter]
    rw [pow_two, h1, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : ∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S <;>
      by_cases hb : ∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S <;>
      simp [ha, hb]
  have hinner : ∀ a ∈ S, ∀ b ∈ S,
      (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
        (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
              ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S))
          then (1 : ℕ) else 0))
        = (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))).card ^ r := by
    intro a _ b _
    rw [← Finset.card_filter]
    have hset : Finset.univ.filter
          (fun y : Fin r → ZMod N =>
            (∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
              ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S))
        = Fintype.piFinset
            (fun _ => ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
              ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_inter, Finset.mem_image]
      constructor
      · intro h j
        constructor
        · exact ⟨y j + a, h.1 j, by simp⟩
        · exact ⟨y j + b, h.2 j, by simp⟩
      · intro h
        constructor
        · intro j
          obtain ⟨t, ht, ht_eq⟩ := (h j).1
          have hteq : y j + a = t := by
            rw [← ht_eq]; simp
          rw [hteq]; exact ht
        · intro j
          obtain ⟨t, ht, ht_eq⟩ := (h j).2
          have hteq : y j + b = t := by
            rw [← ht_eq]; simp
          rw [hteq]; exact ht
    rw [hset, Fintype.card_piFinset]
    simp
  calc (∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          (Sub38ExtensionEnergy.extSet38 S r y).card ^ 2)
      = ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          ∑ a ∈ S, ∑ b ∈ S,
            (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S))
              then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun y _ => hexp y)
    _ = ∑ a ∈ S, ∑ b ∈ S,
          ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
            (if ((∀ j : Fin r, y j + a ∈ Sub38ExtensionEnergy.twoS38 S)
                  ∧ (∀ j : Fin r, y j + b ∈ Sub38ExtensionEnergy.twoS38 S))
              then (1 : ℕ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ S,
          (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - a))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - b))).card ^ r :=
        Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))
    _ = ∑ ab ∈ S ×ˢ S,
          (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.1))
            ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.2))).card ^ r := by
        rw [Finset.sum_product]

/-- **Jensen/power-mean corollary** (uniform weights): for nonnegative
reals `x_i` on a finset of cardinality `C ≥ 1` and exponent `m+1`,
`(Σ x_i)^(m+1) ≤ C^m · Σ x_i^(m+1)`.  From Mathlib's
`Real.pow_arith_mean_le_arith_mean_pow`. -/
theorem pow_sum_le_card_pow_mul_sum_pow214 {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (m : ℕ) :
    (∑ i ∈ s, x i) ^ (m + 1) ≤ (s.card : ℝ) ^ m * ∑ i ∈ s, (x i) ^ (m + 1) := by
  by_cases hs0 : s.card = 0
  · have hseq : s = ∅ := Finset.card_eq_zero.mp hs0
    subst hseq
    simp
  · have hcardpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hs0
    have hcardne : (s.card : ℝ) ≠ 0 := ne_of_gt hcardpos
    have hw' : ∑ _i ∈ s, ((s.card : ℝ))⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcardne]
    have hJ := Real.pow_arith_mean_le_arith_mean_pow s
      (fun _ => ((s.card : ℝ))⁻¹) x
      (fun _ _ => inv_nonneg.mpr hcardpos.le) hw' hx (m + 1)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
    have hmul := mul_le_mul_of_nonneg_left hJ
      (pow_nonneg hcardpos.le (m + 1))
    have hleft : (s.card : ℝ) ^ (m + 1)
        * (((s.card : ℝ))⁻¹ * ∑ i ∈ s, x i) ^ (m + 1)
        = (∑ i ∈ s, x i) ^ (m + 1) := by
      rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hcardne),
        one_mul]
    have hright : (s.card : ℝ) ^ (m + 1)
        * (((s.card : ℝ))⁻¹ * ∑ i ∈ s, (x i) ^ (m + 1))
        = (s.card : ℝ) ^ m * ∑ i ∈ s, (x i) ^ (m + 1) := by
      have hc1 : (s.card : ℝ) ^ (m + 1) * ((s.card : ℝ))⁻¹ = (s.card : ℝ) ^ m := by
        rw [pow_succ']
        field_simp
      calc (s.card : ℝ) ^ (m + 1)
            * (((s.card : ℝ))⁻¹ * ∑ i ∈ s, (x i) ^ (m + 1))
          = ((s.card : ℝ) ^ (m + 1) * ((s.card : ℝ))⁻¹)
            * ∑ i ∈ s, (x i) ^ (m + 1) := by ring
        _ = (s.card : ℝ) ^ m * ∑ i ∈ s, (x i) ^ (m + 1) := by rw [hc1]
    rwa [hleft, hright] at hmul

/-- **Second-moment lower bound over all tuples (zero-frequency/Jensen).**
For odd `N`, `0<|S|`, and every `m`,
`α^(m+1) · |S|^(m+3) ≤ Σ_{y∈(ZMod N)^(m+1)} |E_y|²` where
`α = |S|/N`.  This is the bound the task's incidence attempt produces;
as quantified in the header its shortfall against the needed
`|S|^(m+3)/(2K)^(m+1)`-scale (after the `(1/|E|≥1/|S|)` and
`#good≤|S|^(m+1)` losses) is the factor `(2αK)^(m+1)/α` in the wrong
direction at `m=0`, and the pairwise-good restriction (§1) is not
captured at all: the sum is over *all* tuples. -/
theorem sum_sq_card_ge214 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (m : ℕ) :
    ((S.card : ℝ) / (N : ℝ)) ^ (m + 1) * (S.card : ℝ) ^ (m + 3)
      ≤ ∑ y ∈ (Finset.univ : Finset (Fin (m + 1) → ZMod N)),
          ((Sub38ExtensionEnergy.extSet38 S (m + 1) y).card : ℝ) ^ 2 := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hnR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  -- Abbreviate the intersection sizes.
  set U : ZMod N × ZMod N → ℕ := fun ab =>
    (((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.1))
      ∩ ((Sub38ExtensionEnergy.twoS38 S).image (fun t => t - ab.2))).card with hUdef
  -- Cast the exact identity to ℝ.
  have hidentR : (∑ y ∈ (Finset.univ : Finset (Fin (m + 1) → ZMod N)),
        ((Sub38ExtensionEnergy.extSet38 S (m + 1) y).card : ℝ) ^ 2)
      = ∑ ab ∈ S ×ˢ S, ((U ab : ℝ)) ^ (m + 1) := by
    have h := sum_sq_card_extSet38_univ214 S (m + 1)
    have hcast : (((∑ y ∈ (Finset.univ : Finset (Fin (m + 1) → ZMod N)),
          (Sub38ExtensionEnergy.extSet38 S (m + 1) y).card ^ 2) : ℕ) : ℝ)
        = (((∑ ab ∈ S ×ˢ S, (U ab) ^ (m + 1)) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    exact hcast
  -- Σ_{a,b} |U_{a,b}| in ℝ equals the level-1 second moment, ≥ |S|⁴/N.
  have hsumU : (∑ ab ∈ S ×ˢ S, (U ab : ℝ))
      = ∑ y : Fin 1 → ZMod N,
          ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ^ 2 := by
    have h := sum_sq_card_extSet38_univ214 S 1
    have hcast : (((∑ y ∈ (Finset.univ : Finset (Fin 1 → ZMod N)),
          (Sub38ExtensionEnergy.extSet38 S 1 y).card ^ 2) : ℕ) : ℝ)
        = (((∑ ab ∈ S ×ˢ S, (U ab) ^ 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    simp only [pow_one] at hcast
    exact hcast.symm
  have hge1 : (S.card : ℝ) ^ 4 / (N : ℝ) ≤ ∑ ab ∈ S ×ˢ S, (U ab : ℝ) := by
    rw [hsumU]
    have hsq := sq_card_le_sum_sq214 hNodd S
    rw [div_le_iff₀ hNposR]
    calc (S.card : ℝ) ^ 4 ≤ (N : ℝ)
          * ∑ y : Fin 1 → ZMod N,
              ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ^ 2 := hsq
      _ = (∑ y : Fin 1 → ZMod N,
              ((Sub38ExtensionEnergy.extSet38 S 1 y).card : ℝ) ^ 2) * (N : ℝ) := by ring
  -- Jensen over the pairs (a,b).
  have hJ := pow_sum_le_card_pow_mul_sum_pow214 (S ×ˢ S)
    (fun ab => (U ab : ℝ)) (fun _ _ => Nat.cast_nonneg _) m
  have hcardprod : ((S ×ˢ S).card : ℝ) = (S.card : ℝ) ^ 2 := by
    rw [Finset.card_product]
    push_cast
    ring
  rw [hcardprod] at hJ
  have h2 : ((S.card : ℝ) ^ 4 / (N : ℝ)) ^ (m + 1)
      ≤ ((S.card : ℝ) ^ 2) ^ m * ∑ ab ∈ S ×ˢ S, ((U ab : ℝ)) ^ (m + 1) :=
    le_trans (pow_le_pow_left₀ (div_nonneg (pow_nonneg hnR.le 4) hNposR.le) hge1 _)
      hJ
  have hpos2 : (0 : ℝ) < ((S.card : ℝ) ^ 2) ^ m := pow_pos (pow_pos hnR 2) m
  have heq : ((S.card : ℝ) ^ 4 / (N : ℝ)) ^ (m + 1) / (((S.card : ℝ) ^ 2) ^ m)
      = ((S.card : ℝ) / (N : ℝ)) ^ (m + 1) * (S.card : ℝ) ^ (m + 3) := by
    rw [div_pow, div_pow]
    field_simp
    rw [← pow_mul, ← pow_mul, ← pow_add]
    ring
  rw [hidentR, ← heq, div_le_iff₀ hpos2, mul_comm]
  exact h2

/-! ## §3. The pair-weighted form: exact remaining inequality -/

/-- **Pair-weighted averaged bound (`AvgPair214`).** Level-`r` form of
the exact remaining inequality: replace `midRepSum44 (E_y)` in
`AvgRep212` by `pairEnergy38 S r y = Σ_{a∈E_y}|E_{r+1}(snoc y a)|`.
Weaker than `AvgRep212` (since `midRep ≤ pair` for odd `N`), still
sufficient for `hStepAvg` (reverse Markov consumes `pair` directly). -/
def AvgPair214 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ,
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- **Off-diagonal pair bound (`OffDiagPair214`), the exact remaining
input.** At every level `r`:
`(2τ(r+1)-1)·#good_r ≤ Σ_{y∈good_r} (pair_y - |E_y|)/|E_y|`.
For produced tuples read `S = X''.image f`, `τ₁ = tau1Canon S`,
`K = 8·exp(363·kf)`, and only levels `r < kf` are consumed (§1).
Proved equivalent to `AvgPair214` below
(`avgPair214_iff_offDiagPair214214`), and implied by
`OffDiagAvg213`/`AvgRep212` (proved). -/
def OffDiagPair214 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ,
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1) - 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- Each pair-weighted summand over a good prefix is at least `1`
(diagonal pairs `a=b` in `pairEnergy38`). -/
theorem one_le_pair_div_card214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} {y : Fin r → ZMod N}
    (hy : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r) :
    (1 : ℝ) ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  have hEposNat :=
    Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
      hSpos hτ₁pos hK hy
  have hEpos : (0 : ℝ)
      < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    exact_mod_cast hEposNat
  rw [one_le_div hEpos]
  exact_mod_cast Sub38ExtensionEnergy.card_extSet38_le_pairEnergy38 S r y

/-- Levels with `2τ(r+1) ≤ 1` are free for the pair form (diagonal). -/
theorem avgPair_level_of_two_tau_le_one214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) (r : ℕ)
    (hτ : 2 * Sub44Propagation.tau44 τ₁ K (r + 1) ≤ 1) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    exact le_trans hτ
      (one_le_pair_div_card214 hSpos hτ₁pos hK hy)
  have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ))
      = (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hconst]
  exact Finset.sum_le_sum hterm

/-- **Equivalence** `AvgPair214 ↔ OffDiagPair214` (diagonal split
`pair/|E| = 1 + (pair-|E|)/|E|` on good fibres), mirroring Sub213 §2. -/
theorem avgPair214_iff_offDiagPair214214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) :
    AvgPair214 S τ₁ K ↔ OffDiagPair214 S τ₁ K := by
  constructor
  · intro hAvg r
    have hsplit : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          = 1 + (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      intro y hy
      have hEposNat :=
        Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
          hSpos hτ₁pos hK hy
      have hEne : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hEposNat)
      field_simp
      ring
    have hsumsplit :
        (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
          = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            + ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
                  - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
                / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp
    have hL := hAvg r
    rw [hsumsplit] at hL
    have heq : (2 * Sub44Propagation.tau44 τ₁ K (r + 1) - 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          - ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      ring
    rw [heq]
    linarith
  · intro hOff r
    have hsplit : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          = 1 + (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
                - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      intro y hy
      have hEposNat :=
        Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
          hSpos hτ₁pos hK hy
      have hEne : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hEposNat)
      field_simp
      ring
    have hsumsplit :
        (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
          = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            + ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
                  - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
                / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp
    rw [hsumsplit]
    have hL := hOff r
    have heq : (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        = (2 * Sub44Propagation.tau44 τ₁ K (r + 1) - 1)
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
          + ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      ring
    rw [heq]
    linarith

/-! ## §3b. Pair-weighted incidence expansion (analogue of Sub213 §3) -/

/-- **Pair-weighted incidence expansion.** For any threshold sequence
`τ`, `Σ_{y∈good_r} pair_y/|E_y|` equals the sum over pairs
`(a,b)∈S²` with `a+b∈2S` of the weighted count
`Σ_{y∈good_r, a,b∈E_y} 1/|E_y|`.  (Sub213 proves the analogous
`midRep` triple expansion; this is the pair version actually consumed
by `hStepAvg`.)  The weights `1/|E_y|` are essential. -/
theorem sum_pair_div_card_eq_pair_weighted214 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ : ℕ → ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S τ r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ a ∈ S, ∑ b ∈ S,
          (if (∃ z ∈ S, a + b = z + z) then
            ∑ y ∈ (goodPrefixes S τ r).filter
                  (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y),
              (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
           else 0) := by
  classical
  have hexp : ∀ y : Fin r → ZMod N,
      ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ (∃ z ∈ S, a + b = z + z))
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
    intro y
    set E := Sub38ExtensionEnergy.extSet38 S r y with hEdef
    have hsub : E ⊆ S := Sub38ExtensionEnergy.extSet38_subset S r y
    have hpaircast : ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        = ∑ a ∈ E, ∑ b ∈ E,
            (if (∃ z ∈ S, a + b = z + z) then (1 : ℝ) else 0) := by
      have hcast : ((((E ×ˢ E).filter
              (fun p => ∃ z ∈ S, p.1 + p.2 = z + z)).card : ℕ) : ℝ)
          = ∑ p ∈ E ×ˢ E,
              (if (∃ z ∈ S, p.1 + p.2 = z + z) then (1 : ℝ) else 0) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      unfold Sub38ExtensionEnergy.pairEnergy38
      rw [hcast, Finset.sum_product]
    rw [hpaircast, div_eq_inv_mul, Finset.mul_sum]
    have hext : ∀ (f : ZMod N → ℝ),
        (∑ x ∈ E, f x) = ∑ x ∈ S, (if x ∈ E then f x else 0) := by
      intro f
      rw [← Finset.sum_filter]
      have hE2 : S.filter (· ∈ E) = E := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨hsub h, h⟩
      rw [hE2]
    rw [hext (fun a => (((E.card : ℝ))⁻¹) *
      ∑ b ∈ E, (if (∃ z ∈ S, a + b = z + z) then (1 : ℝ) else 0))]
    apply Finset.sum_congr rfl
    intro a haS
    by_cases haE : a ∈ E
    · rw [ite_eq_left haE, Finset.mul_sum]
      rw [hext (fun b => (((E.card : ℝ))⁻¹) *
        (if (∃ z ∈ S, a + b = z + z) then (1 : ℝ) else 0))]
      apply Finset.sum_congr rfl
      intro b hbS
      by_cases hbE : b ∈ E <;> by_cases hex : (∃ z ∈ S, a + b = z + z) <;>
        simp [haE, hbE, hex]
    · rw [ite_eq_right haE]
      symm
      apply Finset.sum_eq_zero
      intro b _
      simp [haE]
  rw [Finset.sum_congr rfl (fun y _ => hexp y)]
  have hswap : (∑ y ∈ goodPrefixes S τ r, ∑ a ∈ S, ∑ b ∈ S,
        (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ (∃ z ∈ S, a + b = z + z))
         then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
         else 0))
      = ∑ a ∈ S, ∑ b ∈ S, ∑ y ∈ goodPrefixes S τ r,
          (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                ∧ (∃ z ∈ S, a + b = z + z))
           then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
           else 0) := by
    calc (∑ y ∈ goodPrefixes S τ r, ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ (∃ z ∈ S, a + b = z + z))
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0))
        = ∑ a ∈ S, ∑ y ∈ goodPrefixes S τ r, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ (∃ z ∈ S, a + b = z + z))
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := Finset.sum_comm
      _ = ∑ a ∈ S, ∑ b ∈ S, ∑ y ∈ goodPrefixes S τ r,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ (∃ z ∈ S, a + b = z + z))
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h4 : (∃ z ∈ S, a + b = z + z)
  · rw [ite_eq_left h4, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : (a ∈ Sub38ExtensionEnergy.extSet38 S r y
        ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y)
    · rw [ite_eq_left ⟨hy.1, hy.2, h4⟩]
      simp [hy]
    · rw [ite_eq_right (fun h => hy ⟨h.1, h.2.1⟩)]
      simp [hy]
  · rw [ite_eq_right h4]
    apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right (fun h => h4 h.2.2)]

/-- **Inner weighted count lower bound.** For a good pair `(a,b)`,
the inner sum in the pair expansion is at least
`#{y∈good_r : a,b∈E_y} / |S|` (since `0<|E_y|≤|S|` on good fibres).
Lower-bounding that count — tuples in `[(2S-a)∩(2S-b)]^r` that are
pairwise-good with `|E_y|≥τ(r)` — is exactly where the remaining
inequality `OffDiagPair214` lives; no bound for it from `hp1` alone
is available (header §2). -/
theorem pair_weighted_inner_ge214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) (r : ℕ)
    (a b : ZMod N) :
    (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
        (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
          ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ)
        / (S.card : ℝ)
      ≤ ∑ y ∈ (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
          (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
            ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y),
        (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hterm : ∀ y ∈ (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
        (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
          ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y),
      ((S.card : ℝ))⁻¹
        ≤ (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹ := by
    intro y hy
    have hygood : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r :=
      (Finset.mem_filter.mp hy).1
    have hEposNat :=
      Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
        hSpos hτ₁pos hK hygood
    have hEpos : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      exact_mod_cast hEposNat
    have hEle : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Sub38ExtensionEnergy.extSet38_subset S r y)
    exact inv_anti₀ hEpos hEle
  have hsum := Finset.sum_le_sum hterm
  have hconst : (∑ _y ∈ (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
        (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
          ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y),
        ((S.card : ℝ))⁻¹)
      = (((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).filter
          (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
            ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y)).card : ℝ)
        / (S.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_comm]
  rw [hconst] at hsum
  exact hsum

/-- **Pair level from midpoint level.** At any level `r`, the
`midRepSum44` weighted bound implies the pair weighted bound
(`midRep ≤ pair` for odd `N`, termwise). -/
theorem avgPair_level_of_avgRep_level214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hNodd : Odd N) (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    (r : ℕ)
    (hAvg_r : (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  refine le_trans hAvg_r (Finset.sum_le_sum (fun y hy => ?_))
  have hEposNat :=
    Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
      hSpos hτ₁pos hK hy
  have hEpos : (0 : ℝ)
      < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    exact_mod_cast hEposNat
  have hmidLe := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := S) hNodd r y
  exact (div_le_div_iff_of_pos_right hEpos).mpr hmidLe

/-- **`AvgRep212` (hence `OffDiagAvg213`, by Sub213's iff) implies
`AvgPair214`/`OffDiagPair214`.** The pair form is a genuine
weakening: `OffDiagPair214` is implied by `OffDiagAvg213`, not
conversely in general. -/
theorem avgPair214_of_avgRep212214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hNodd : Odd N) (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    (hAvg : Sub212HRepDown.AvgRep212 S τ₁ K) :
    AvgPair214 S τ₁ K :=
  fun r => avgPair_level_of_avgRep_level214 hNodd hSpos hτ₁pos hK r (hAvg r)

/-- **Level 0 of the pair form is free** for `τ₁ = tau1Canon S`:
Sub212's level-0 equality for `midRep`, plus `midRep ≤ pair`. -/
theorem avgPair_level_zero214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hNodd : Odd N) (hSpos : 0 < S.card) (K : ℝ) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (0 + 1))
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 0).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 0,
          ((Sub38ExtensionEnergy.pairEnergy38 S 0 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 0 y).card : ℝ) := by
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon S :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos_or : True := trivial
  -- positivity of K is not needed for level 0 in Sub212's proof; the
  -- termwise conversion needs |E| > 0 on the single good 0-prefix.
  have hAvg0 := Sub212HRepDown.avgRep212_zero_of_tau1Canon212 hSpos K
  by_cases hK : (0 : ℝ) < K
  · exact avgPair_level_of_avgRep_level214 hNodd hSpos hτpos hK 0 hAvg0
  · -- K ≤ 0: tau44 τ₁ K 1 = τ₁ regardless of K (exponent 0), and the
    -- conversion at r=0 only needs |E|=|S|>0 on good 0-prefixes.
    have hterm : ∀ y ∈ goodPrefixes S
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 0,
        Sub44Propagation.midRepSum44 (Sub38ExtensionEnergy.extSet38 S 0 y)
            / ((Sub38ExtensionEnergy.extSet38 S 0 y).card : ℝ)
          ≤ ((Sub38ExtensionEnergy.pairEnergy38 S 0 y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S 0 y).card : ℝ) := by
      intro y hy
      rw [Sub38ExtensionEnergy.extSet38_zero] at *
      have hEpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
      have hmidLe := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := S) hNodd 0 y
      rw [Sub38ExtensionEnergy.extSet38_zero] at hmidLe
      exact (div_le_div_iff_of_pos_right hEpos).mpr hmidLe
    exact le_trans hAvg0 (Finset.sum_le_sum hterm)

/-- **Summed step from the pair level bound.** At level `r`:
`(σ_r·N)·#good_r ≤ Σ_{y∈good_r} count_y` with
`σ_r = sigma44 τ₁ K N r`, from the pair-weighted level bound alone.
Proof: Sub212's `sum_goodExtensions_ge_of_avgRep212` proof with
`midRep ≤ pair` replaced by the pair form itself (reverse Markov:
`pair_y ≤ count_y·|E_y| + τ(r+1)·|E_y|`). -/
theorem sum_goodExtensions_ge_of_avgPair_level214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hK : 0 < K) (hτ₁pos : 0 < τ₁) (r : ℕ)
    (hAvg_r : (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :
    (Sub44Propagation.sigma44 τ₁ K N r * (N : ℝ))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ)) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hτnextpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ K (r + 1) :=
    Sub44Propagation.tau44_pos hτ₁pos hK _
  have hper : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        - Sub44Propagation.tau44 τ₁ K (r + 1)
      ≤ (((Finset.univ.filter
          (fun a => Sub31ZModConfig.midpointGoodPred S r y a
            ∧ Fin.snoc y a ∈ goodPrefixes S
                (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ)) := by
    intro y hy
    have hEposNat : 0 < (Sub38ExtensionEnergy.extSet38 S r y).card :=
      Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44 hSpos hτ₁pos hK hy
    have hEpos : (0 : ℝ) < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      exact_mod_cast hEposNat
    have hfilteq := Sub38ExtensionEnergy.filter_goodExtensions_eq_extSet38_filter hy
    have hrev := exists_many_good_extensions_of_avg
      (s := Sub38ExtensionEnergy.extSet38 S r y)
      (ext := fun a => (midpointExtCount S (r + 1) (Fin.snoc y a) : ℝ))
      (T := Sub44Propagation.tau44 τ₁ K (r + 1))
      (M := ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      (fun a _ => by
        exact_mod_cast Sub38ExtensionEnergy.midpointExtCount_snoc_le_card_extSet38 S r y a)
    rw [Sub38ExtensionEnergy.sum_extCount_snoc_cast_eq_pairEnergy38_extSet] at hrev
    have hfiltercard : (((Sub38ExtensionEnergy.extSet38 S r y).filter
          (fun a => Sub44Propagation.tau44 τ₁ K (r + 1)
            ≤ (midpointExtCount S (r + 1) (Fin.snoc y a) : ℝ))).card : ℝ)
        = (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ)) := by
      rw [hfilteq]
    have hmulLe : (((Sub38ExtensionEnergy.extSet38 S r y).filter
          (fun a => Sub44Propagation.tau44 τ₁ K (r + 1)
            ≤ (midpointExtCount S (r + 1) (Fin.snoc y a) : ℝ))).card : ℝ)
          * (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
            - Sub44Propagation.tau44 τ₁ K (r + 1))
        ≤ (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      rw [← hfiltercard]
      exact mul_le_mul_of_nonneg_left (by linarith [hτnextpos.le]) (Nat.cast_nonneg _)
    have hpairLe : ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
        ≤ (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          + Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      linarith [hrev, hmulLe]
    have hdiv : ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ))
          + Sub44Propagation.tau44 τ₁ K (r + 1) := by
      rw [div_le_iff₀ hEpos]
      have heq : ((((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ))
          + Sub44Propagation.tau44 τ₁ K (r + 1))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          + Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by ring
      rw [heq]
      exact hpairLe
    linarith
  have hsumPer := Finset.sum_le_sum hper
  have hsumEq : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          - Sub44Propagation.tau44 τ₁ K (r + 1)))
      = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        - Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hσeq : Sub44Propagation.sigma44 τ₁ K N r * (N : ℝ)
      = Sub44Propagation.tau44 τ₁ K (r + 1) :=
    Sub44Propagation.sigma44_mul_N hNne r
  rw [hσeq]
  linarith [hsumPer, hsumEq.le, hAvg_r]

/-- **Injective configuration from the pair-weighted bound at levels
`< kf`.** Exactly the downstream consumption in `nearAmbient212`,
with `AvgRep212` replaced by its pair-weighted weakening at the
levels actually used. -/
theorem exists_injective_of_avgPair_upto214 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} {kf : ℕ}
    (hSpos : 0 < S.card) (hK : 0 < K) (hτ₁pos : 0 < τ₁)
    (hPair : ∀ r < kf,
      (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
    (hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
      < (∏ r ∈ Finset.range kf, Sub44Propagation.sigma44 τ₁ K N r) * (N : ℝ) ^ kf) :
    ∃ x ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) kf,
      Function.Injective x ∧ (∀ i, x i ∈ S) ∧
      ∀ i j : Fin kf, i < j →
        ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z :=
  Sub212HRepDown.exists_injective_midpoint_config_avg212
    (S := S) (τ := Sub44Propagation.tau44 τ₁ K)
    (σ := Sub44Propagation.sigma44 τ₁ K N) (k := kf)
    (fun r _ => Sub44Propagation.sigma44_nonneg hτ₁pos.le hK r)
    (fun r hr => sum_goodExtensions_ge_of_avgPair_level214 hSpos hK hτ₁pos r (hPair r hr))
    hthresh

/-! ## §4. Produced-tuple data: `hp1` (flagged) and the nontrivial range -/

/-- **`hp1` at a produced tuple, modulo `InitFirstOrWeak196`.**
Verbatim Sub209: assuming the flagged disjunction
`InitFirstOrWeak196` (Sub196) and the packaged produced tuple
`ProducedTuple209`, the level-1 bound
`|S|²/(8·exp(363kf)) ≤ midRepSum44 S` holds at `S = X''.image f`.
This is the *only* extra hypothesis beyond the produced-tuple
package used anywhere in this file's scale statements. -/
theorem hp1_of_producedTuple214 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hFW : Sub196InitCases.InitFirstOrWeak196)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) :=
  Sub209Hp1Prod.hP1prod209 hFW hprod

/-- `τ₁ ≥ |S|/(2K)` from the level-1 bound `hp1`
(`Sub166AssemblyScale.tau1Canon_ge_of_level1_166`, restated). -/
theorem tau1Canon_ge214 {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {K : ℝ}
    (hSpos : 0 < S.card) (hK : 0 < K)
    (hLevel1 : (S.card : ℝ) ^ 2 / K ≤ Sub44Propagation.midRepSum44 S) :
    (S.card : ℝ) / (2 * K) ≤ Sub57FinalAssembly.tau1Canon S :=
  Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hK hLevel1

/-- **Nontrivial range criterion.** If `τ₁ ≥ n/(2K)` (from `hp1`) and
`(2K)^(r+1) < 2n`, then `2τ(r+1) > 1`: level `r` is *not* closed by
the diagonal.  At produced tuples the antecedent holds for all
`r < kf` by the scale computation in the header
(`log|S| ≥ kf^13 - O(kf) > 363·kf·(kf+1) ≥ log((2K)^(r+1))`);
the log-scale inputs (`hlogN` from Sub83, density from the embedding
package, `log Mdbl ≤ 181·kf`) are those already derived inside
`nearAmbient212` (Sub212:810-818) and are not reproved here. -/
theorem one_lt_two_tau44_succ_of214 {τ₁ K n : ℝ} {r : ℕ}
    (hK : 0 < K) (hτ : n / (2 * K) ≤ τ₁)
    (hcard : (2 * K) ^ (r + 1) < 2 * n) :
    (1 : ℝ) < 2 * Sub44Propagation.tau44 τ₁ K (r + 1) := by
  rw [Sub213AvgRep.tau44_succ_eq213]
  have hpowpos : (0 : ℝ) < (2 * K) ^ r := pow_pos (mul_pos (by norm_num) hK) r
  have hstep : n / (2 * K) / (2 * K) ^ r ≤ τ₁ / (2 * K) ^ r :=
    (div_le_div_iff_of_pos_right hpowpos).mpr hτ
  have heq : n / (2 * K) / (2 * K) ^ r = n / (2 * K) ^ (r + 1) := by
    rw [div_div, pow_succ']
  rw [heq] at hstep
  have hpow1 : (0 : ℝ) < (2 * K) ^ (r + 1) := pow_pos (mul_pos (by norm_num) hK) _
  have hgt : (1 : ℝ) < 2 * (n / (2 * K) ^ (r + 1)) := by
    have h2n : (1 : ℝ) < (2 * n) / (2 * K) ^ (r + 1) := (one_lt_div hpow1).mpr hcard
    have heq2 : (2 * n) / (2 * K) ^ (r + 1) = 2 * (n / (2 * K) ^ (r + 1)) := by
      rw [mul_div_assoc]
    rwa [heq2] at h2n
  have h2 : (2 : ℝ) * (n / (2 * K) ^ (r + 1)) ≤ 2 * (τ₁ / (2 * K) ^ r) := by
    linarith [hstep]
  linarith [hgt, h2]

end Erdos787Analytic.Sub214OffDiag

#print axioms Erdos787Analytic.Sub214OffDiag.sigma44_mul_N214
#print axioms Erdos787Analytic.Sub214OffDiag.count_filter214
#print axioms Erdos787Analytic.Sub214OffDiag.card_goodPrefixes_le214
#print axioms Erdos787Analytic.Sub214OffDiag.twoS38_card214
#print axioms Erdos787Analytic.Sub214OffDiag.sum_card_extSet38_univ214
#print axioms Erdos787Analytic.Sub214OffDiag.sum_card_extSet38_univ_cast214
#print axioms Erdos787Analytic.Sub214OffDiag.markov_goodPrefixes214
#print axioms Erdos787Analytic.Sub214OffDiag.sq_card_le_sum_sq214
#print axioms Erdos787Analytic.Sub214OffDiag.sum_sq_card_extSet38_univ214
#print axioms Erdos787Analytic.Sub214OffDiag.pow_sum_le_card_pow_mul_sum_pow214
#print axioms Erdos787Analytic.Sub214OffDiag.sum_sq_card_ge214
#print axioms Erdos787Analytic.Sub214OffDiag.one_le_pair_div_card214
#print axioms Erdos787Analytic.Sub214OffDiag.avgPair_level_of_two_tau_le_one214
#print axioms Erdos787Analytic.Sub214OffDiag.avgPair214_iff_offDiagPair214214
#print axioms Erdos787Analytic.Sub214OffDiag.sum_pair_div_card_eq_pair_weighted214
#print axioms Erdos787Analytic.Sub214OffDiag.pair_weighted_inner_ge214
#print axioms Erdos787Analytic.Sub214OffDiag.avgPair_level_of_avgRep_level214
#print axioms Erdos787Analytic.Sub214OffDiag.avgPair214_of_avgRep212214
#print axioms Erdos787Analytic.Sub214OffDiag.avgPair_level_zero214
#print axioms Erdos787Analytic.Sub214OffDiag.sum_goodExtensions_ge_of_avgPair_level214
#print axioms Erdos787Analytic.Sub214OffDiag.exists_injective_of_avgPair_upto214
#print axioms Erdos787Analytic.Sub214OffDiag.hp1_of_producedTuple214
#print axioms Erdos787Analytic.Sub214OffDiag.tau1Canon_ge214
#print axioms Erdos787Analytic.Sub214OffDiag.one_lt_two_tau44_succ_of214
