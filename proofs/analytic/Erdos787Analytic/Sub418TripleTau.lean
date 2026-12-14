import Erdos787Analytic.Sub370WeightedAt
import Erdos787Analytic.Sub222TripleTau219
import Erdos787Analytic.Sub223AvgPairEighth
import Erdos787Analytic.Sub226CosetClique
import Erdos787Analytic.Sub227ProducedScale

/-!
# Sub416: `AvgPairEighth220 ⇒ WeightedAt` (exact implication), and the
tuple-counting identity for `Σ pair(E_y)` at produced scale

Scratch only: `C:\Temp\opencode\sub416_tripletau.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `lake build`, no `sorry`.
Verify with `lake env lean C:\Temp\opencode\sub416_tripletau.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`.

## Verdict

* **§1 (proved, unconditional implication).**
  `weightedAt416_of_avgPair`: `AvgPairEighth220` at every produced tuple
  (Sub220 form, `(1/8)·α·τ(r)·#good_r ≤ Σ_{good_r} pair_y/|E_y|`,
  `α = |S|/N`, `τ₁ = tau1Canon S`, `K = 8·exp(363·kf)`) implies
  `WeightedAt kf` verbatim (Sub366Bridge form, consequent
  `(2·τ(r+1))·#good_r ≤ Σ_{good_r} pair_y/|E_y|`), under the produced
  margin `αK ≥ 8` (`eight_le_alpha_mul_K216`, Sub216). The comparison is
  exactly `α/8 ≥ 1/K ⇔ αK ≥ 8`, together with `2τ(r+1) = τ(r)/K` for
  `1 ≤ r` (`two_mul_tau44_succ215`), formalized as
  `tau_mul_card_div_K_le_eighth416` + `weightedAtLevel416_of_avgPair`.

* **§2 (proved counting identities, with a correction).**
  - `sum_pair_goodTuples416_eq_card`:
    `Σ_{y∈goodTuples(midpointGoodPred S) r} pairEnergy38 S r y
      = #(goodTuples(midpointGoodPred S) (r+2))`
    (nat equality). Proof: two slices of `card_goodTuples_succ`
    (ConfigurationCount) and `sum_extCount_snoc_eq_pairEnergy38`
    (Sub38), via `sum_goodTuples_succ416`.
  - `card_ext2Finset416_eq_sum_pair416`: for the *filtered* level
    `goodPrefixes S τ r` (the set actually summed in `AvgPairEighth220`),
    `Σ_{y∈goodPrefixes} pair_y = #(ext2Finset416)`, where
    `ext2Finset416` is the set of `(r+2)`-tuples
    `snoc (snoc y a) b` with `y ∈ goodPrefixes r`, `a ∈ E_y`,
    `b ∈ E_{snoc y a}`. And `ext2Finset416 ⊆ goodTuples (r+2)`
    (`ext2Finset416_subset_goodTuples416`), hence
    `Σ_{goodPrefixes} pair ≤ #(goodTuples (r+2))`
    (`sum_pair_goodPrefixes_le_card_goodTuples416`).
    **Correction to the sketch's "`= |goodTuples(r+2)|`":** that equality
    holds for the sum over `goodTuples r`, *not* over
    `goodPrefixes r`; for `goodPrefixes` it is only an inequality (the
    counted `(r+2)`-tuples must have their length-`r` prefix in
    `goodPrefixes`, a genuine threshold condition `τ(r) ≤ |E_y|`).
    So the identity gives an *upper* bound on the `AvgPair` sum, not a
    lower bound; passing from `goodTuples` to `goodPrefixes` is exactly
    Sub223's threshold split, which loses `τ(r)·Σ|E|`.
  - `tau_mul_card_goodPrefixes_le_card_goodTuples_succ416` (proved):
    `τ(r)·#goodPrefixes_r ≤ #(goodTuples (r+1))` for `1 ≤ r`
    (one slice + `τ(r) ≤ |E_y|` on `goodPrefixes`).
    The second slice needed by the Titu route,
    `#goodPrefixes_{r+1} ≥ τ(r+1)·#goodPrefixes_r`, is **not**
    unconditional: it is the `hStep` hypothesis of
    `mul_card_goodPrefixes_le_card_goodPrefixes_succ` (extensions of a
    good prefix landing in the next good level), whose proof in
    Sub36 is conditional on the pair-energy/second-moment input.

* **§3 (proved sufficient density forms; the aggregate form alone does
  not suffice).**
  - `PointwiseDensity416`: `pair(E_y) ≥ (α/8)·|E_y|²` for every
    `y ∈ goodPrefixes_r`, `1 ≤ r < kf`. Proved:
    `avgPairEighth220_of_pointwiseDensity416` (termwise
    `pair/|E| ≥ (α/8)|E|`, then `Σ|E| ≥ τ(r)#good`).
  - `WeightedAvgDensity416`: `(α/8)·Σ_{good}|E_y| ≤ Σ_{good} pair/|E_y|`.
    Proved: `avgPairEighth220_of_weightedAvgDensity416`.
  - `AvgDensity416` (the aggregate form named in the assignment):
    `(α/8)·Σ_{good}|E_y|² ≤ Σ_{good} pair(E_y)`. Proved:
    pointwise ⇒ aggregate (`avgDensity416_of_pointwiseDensity416`).
    **The aggregate form alone does not imply `AvgPairEighth220`** as a
    pure inequality in `(e_y = |E_y|, p_y = pair_y)`: it has no
    control of *where* the pair mass sits among fibres. Abstract
    counterexample (verified numerically): `n = 100` fibres,
    `τ = 100`, `c = α/8 = 1/8`, `e₀ = 5000`, `e_i = 100` (`i ≥ 1`),
    `p_i = e_i` for `i ≥ 1`, `p₀ = c·Σe² − Σ_{i≥1} p_i = 3,238,850`.
    Then `e_i ≥ τ`, `e_i ≤ p_i ≤ e_i²`, `Σ p_i = c·Σ e_i²` (aggregate
    holds with equality), but
    `Σ p_i/e_i = 746.77 < 1250 = c·τ·n` (`AvgPair` fails).
    Any proof of `AvgPair` must therefore use more than the aggregate
    `AvgDensity416` — e.g. the pointwise/weighted form above, or
    genuine geometric input at produced scale.

* **§4 (Titu route, exact remaining hypothesis).**
  `Ext2Count416`: `(1/8)·α·τ(r)·#good_r·|S| ≤ #(ext2Finset416)`
  (equivalently `Σ_{goodPrefixes} pair ≥ target·|S|`, by §2).
  Proved: `avgPairEighth220_of_ext2Count416` (via Sub223
  `sum_pair_div_ge223` with `M = |S|`). This is *stronger* than
  `AvgPairEighth220` by the factor `|S|/avg|E_y|`, and by §2
  `#(ext2) ≤ #(goodTuples (r+2))`, while the only unconditional lower
  bound available for the latter (two propagation slices, granting
  even the missing `hStep`) is `≈ τ(r+1)²·#good_r`; the required bound
  exceeds it by `(α/8)·τ(r)·|S|/τ(r+1)² = (α/8)·|S|·(2K)²/τ(r)`,
  divergent in `r` (since `τ(r+1) = τ(r)/(2K)`). So the Titu +
  propagation route cannot close `Ext2Count416`; the missing step is
  exactly a lower bound on the *threshold-filtered* count
  `#(ext2Finset416)` (equivalently on `Σ_{goodPrefixes} pair(E_y)`),
  which is the `hStep`/pair-density input again.

No `Sub228CosetIneq` pure-coset route is retried (that inequality is
false by a digit counterexample). The produced-scale condition
`4·#(2Xp − 2Xp) < N` (Sub366 `WeightedAt`, via
`Sub209Hp1Prod.ProducedTuple209`) is consumed verbatim in §1; the
Freiman-isomorphism / produced embedding scale is not otherwise used,
because `AvgPairEighth220 ⇒ WeightedAt` needs only `αK ≥ 8`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub220TripleTau
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub418TripleTau

set_option maxRecDepth 8192

/-! ## §1. `AvgPairEighth220` + `αK ≥ 8` ⇒ `WeightedAt` (verbatim) -/

/-- The comparison `1/K ≤ α/8` from `αK ≥ 8` (`K > 0`): this is the
`Fα ≥ 8 ⇔ α/8 ≥ 1/F` step with `F = K`, `α = |S|/N`. -/
theorem inv_K_le_eighth_alpha416 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {K : ℝ} (hKpos : 0 < K)
    (hαK : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K) :
    1 / K ≤ (1 / 8) * ((S.card : ℝ) / (N : ℝ)) := by
  rw [div_le_iff₀ hKpos]
  have heq : ((1 / 8) * ((S.card : ℝ) / (N : ℝ))) * K
      = (((S.card : ℝ) / (N : ℝ)) * K) / 8 := by ring
  rw [heq]
  linarith [hαK]

/-- `τ(r)·#good_r / K ≤ (1/8)·α·τ(r)·#good_r` from `αK ≥ 8`:
the `Σ ≥ ατ|G|/8 ≥ τ|G|/K` comparison in the assignment. -/
theorem tau_mul_card_div_K_le_eighth416 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hαK : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K) :
    Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / K
      ≤ (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
  classical
  have hXnn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r
      * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) :=
    mul_nonneg (Sub44Propagation.tau44_pos hτ₁pos hKpos r).le (Nat.cast_nonneg _)
  have hinv := inv_K_le_eighth_alpha416 (S := S) hKpos hαK
  calc Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / K
      = (Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
          * (1 / K) := by rw [div_eq_mul_one_div]
    _ ≤ (Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
          * ((1 / 8) * ((S.card : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv hXnn
    _ = (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by ring

/-- **Level form of the implication**: the `AvgPairEighth220` level bound
implies the `WeightedAt` level bound
`(2·τ(r+1))·#good_r ≤ Σ_{good_r} pair_y/|E_y|` (using `2τ(r+1) = τ(r)/K`
and `αK ≥ 8`). -/
theorem weightedAtLevel416_of_avgPair {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hαK8 : (8 : ℝ) ≤ ((S.card : ℝ) / (N : ℝ)) * K)
    (hAvg : (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  classical
  have h2eq : (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) / K := by
    rw [two_mul_tau44_succ215 hKpos hr1, div_mul_eq_mul_div]
  rw [h2eq]
  exact le_trans (tau_mul_card_div_K_le_eighth416 hτ₁pos hKpos hαK8) hAvg

/-- **`AvgPairEighth220` at every produced tuple ⇒ `WeightedAt kf`**
(Sub366Bridge `WeightedAt`, verbatim). The produced margin `αK ≥ 8` is
Sub216 `eight_le_alpha_mul_K216` at the produced density; the
produced-scale hypothesis `4·#(2Xp − 2Xp) < N` etc. are consumed
exactly as the `WeightedAt` antecedents (via `ProducedTuple209`). -/
theorem weightedAt416_of_avgPair {kf : ℕ}
    (hAvg : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      AvgPairEighth220 (kf := kf) (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ)))) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  obtain ⟨hk88, hk2⟩ := hk88_of_threshold215 hprod.1
  have hαK8 : (8 : ℝ)
      ≤ (((X''.image f).card : ℝ) / (N : ℝ)) * (8 * Real.exp (363 * (kf : ℝ))) :=
    eight_le_alpha_mul_K216 hk88 hk2 (density_of_produced215 hprod)
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hkpos : 0 < kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hkpos
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf := by linarith [hDd1]
  have hdens := density_of_produced215 hprod
  have hSposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ) < (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hDdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hSposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  exact weightedAtLevel416_of_avgPair hτpos hKpos hr1 hαK8
    (hAvg hprod r hr1 hrkf)

/-! ## §2. Tuple-counting identities for `Σ pair(E_y)` -/

/-- Injectivity of the double snoc in all three components:
from `snoc (snoc y a) b = snoc (snoc y' a') b'` read off `y, a, b`
at the coordinates `castSucc ∘ castSucc`, `castSucc (last)`, `last`. -/
theorem snoc_snoc_inj416 {N : ℕ} [NeZero N] {r : ℕ}
    {y y' : Fin r → ZMod N} {a a' b b' : ZMod N}
    (h : (Fin.snoc (Fin.snoc y a) b : Fin (r + 2) → ZMod N)
      = (Fin.snoc (Fin.snoc y' a') b' : Fin (r + 2) → ZMod N)) :
    y = y' ∧ a = a' ∧ b = b' := by
  have hb : b = b' := by
    have hh := congrFun h (Fin.last (r + 1))
    simpa [Fin.snoc_last] using hh
  have ha : a = a' := by
    have hh := congrFun h (Fin.last r).castSucc
    simpa [Fin.snoc_castSucc, Fin.snoc_last] using hh
  have hy : y = y' := by
    funext i
    have hh := congrFun h i.castSucc.castSucc
    simpa [Fin.snoc_castSucc] using hh
  exact ⟨hy, ha, hb⟩

/-- **One-slice decomposition of sums over `goodTuples (r+1)`**:
`Σ_{w∈good(r+1)} F w = Σ_{y∈good(r)} Σ_{a∈E_y} F (snoc y a)`. -/
theorem sum_goodTuples_succ416 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (F : (Fin (r + 1) → ZMod N) → ℕ) :
    (∑ w ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 1), F w)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y, F (Fin.snoc y a) := by
  classical
  have hdisj : Set.PairwiseDisjoint
      (↑(goodTuples (Sub31ZModConfig.midpointGoodPred S) r))
      (fun y => ((Finset.univ.filter
          (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).image
            (fun a => (Fin.snoc y a : Fin (r + 1) → ZMod N)))) := by
    intro y _ y' _ hyne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a, _, hz⟩ := Finset.mem_image.mp hz
    obtain ⟨a', _, hz'⟩ := Finset.mem_image.mp hz'
    apply hyne
    funext i
    have hh := congrFun (hz.trans hz'.symm) i.castSucc
    simpa [Fin.snoc_castSucc] using hh
  have hinj : ∀ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
      ∀ a ∈ Finset.univ.filter (fun a => Sub31ZModConfig.midpointGoodPred S r y a),
      ∀ a' ∈ Finset.univ.filter (fun a => Sub31ZModConfig.midpointGoodPred S r y a),
      (Fin.snoc y a : Fin (r + 1) → ZMod N)
        = (Fin.snoc y a' : Fin (r + 1) → ZMod N) → a = a' := by
    intro y _ a _ a' _ h
    have hh := congrFun h (Fin.last r)
    simpa [Fin.snoc_last] using hh
  calc (∑ w ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 1), F w)
      = ∑ w ∈ (goodTuples (Sub31ZModConfig.midpointGoodPred S) r).biUnion
          (fun y => ((Finset.univ.filter
              (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).image
                (fun a => (Fin.snoc y a : Fin (r + 1) → ZMod N)))), F w := by
        simp only [goodTuples]
    _ = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ∑ w ∈ (Finset.univ.filter
              (fun a => Sub31ZModConfig.midpointGoodPred S r y a)).image
                (fun a => (Fin.snoc y a : Fin (r + 1) → ZMod N)), F w :=
        Finset.sum_biUnion hdisj
    _ = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ∑ a ∈ Finset.univ.filter
              (fun a => Sub31ZModConfig.midpointGoodPred S r y a), F (Fin.snoc y a) :=
        Finset.sum_congr rfl (fun y hy => Finset.sum_image (hinj y hy))
    _ = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y, F (Fin.snoc y a) := rfl

/-- **Counting identity over `goodTuples`** (nat):
`Σ_{y∈goodTuples(midpointGoodPred S) r} pairEnergy38 S r y
  = #(goodTuples(midpointGoodPred S) (r+2))`.
I.e. the triples `(y, a, b)` with `y` a good `r`-tuple, `a, b ∈ E_y`,
`a + b ∈ 2S` are exactly the good `(r+2)`-tuples
(`snoc (snoc y a) b`, whose new pair `(a, b)` has a midpoint in `S`). -/
theorem sum_pair_goodTuples416_eq_card {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) :
    (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        Sub38ExtensionEnergy.pairEnergy38 S r y)
      = (goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 2)).card := by
  classical
  calc (∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
        Sub38ExtensionEnergy.pairEnergy38 S r y)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y,
            (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).card := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Sub38ExtensionEnergy.sum_extCount_snoc_eq_pairEnergy38]
        exact Finset.sum_congr rfl (fun a _ =>
          Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38 S (r + 1)
            (Fin.snoc y a))
    _ = ∑ w ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 1),
          (Sub38ExtensionEnergy.extSet38 S (r + 1) w).card :=
        (sum_goodTuples_succ416 S r
          (fun w => (Sub38ExtensionEnergy.extSet38 S (r + 1) w).card)).symm
    _ = (goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 2)).card := by
        have h := card_goodTuples_succ (Sub31ZModConfig.midpointGoodPred S) (r + 1)
        exact h.symm

/-- The `(r+2)`-tuples `snoc (snoc y a) b` with `y` ranging over a given
prefix finset `A`, `a ∈ E_y`, `b ∈ E_{snoc y a}`. For
`A = goodPrefixes S τ r` this is the set counted by
`Σ_{y∈goodPrefixes} pair(E_y)`; for `A = goodTuples r` it is
`goodTuples (r+2)` (previous theorem). -/
noncomputable def ext2Finset416 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) {r : ℕ}
    (A : Finset (Fin r → ZMod N)) : Finset (Fin (r + 2) → ZMod N) :=
  A.biUnion (fun y => (Sub38ExtensionEnergy.extSet38 S r y).biUnion
    (fun a => (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).image
      (fun b => (Fin.snoc (Fin.snoc y a) b : Fin (r + 2) → ZMod N))))

/-- **Counting identity over an arbitrary prefix finset** (nat):
`#(ext2Finset416 S A) = Σ_{y∈A} pairEnergy38 S r y`. -/
theorem card_ext2Finset416_eq_sum_pair416 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    {r : ℕ} (A : Finset (Fin r → ZMod N)) :
    (ext2Finset416 S A).card
      = ∑ y ∈ A, Sub38ExtensionEnergy.pairEnergy38 S r y := by
  classical
  have hdisj_outer : Set.PairwiseDisjoint (↑A)
      (fun y => (Sub38ExtensionEnergy.extSet38 S r y).biUnion
        (fun a => (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).image
          (fun b => (Fin.snoc (Fin.snoc y a) b : Fin (r + 2) → ZMod N)))) := by
    intro y _ y' _ hyne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a, _, hzimg⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b, _, hz⟩ := Finset.mem_image.mp hzimg
    obtain ⟨a', _, hz'img⟩ := Finset.mem_biUnion.mp hz'
    obtain ⟨b', _, hz'⟩ := Finset.mem_image.mp hz'img
    exact hyne (snoc_snoc_inj416 (hz.trans hz'.symm)).1
  have hdisj_inner : ∀ y ∈ A, Set.PairwiseDisjoint
      (↑(Sub38ExtensionEnergy.extSet38 S r y))
      (fun a => (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).image
        (fun b => (Fin.snoc (Fin.snoc y a) b : Fin (r + 2) → ZMod N))) := by
    intro y _ a _ a' _ hane
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨b, _, hz⟩ := Finset.mem_image.mp hz
    obtain ⟨b', _, hz'⟩ := Finset.mem_image.mp hz'
    exact hane (snoc_snoc_inj416 (hz.trans hz'.symm)).2.1
  calc (ext2Finset416 S A).card
      = ∑ z ∈ ext2Finset416 S A, (1 : ℕ) := Finset.card_eq_sum_ones _
    _ = ∑ y ∈ A, ∑ z ∈ (Sub38ExtensionEnergy.extSet38 S r y).biUnion
          (fun a => (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).image
            (fun b => (Fin.snoc (Fin.snoc y a) b : Fin (r + 2) → ZMod N))), (1 : ℕ) :=
        Finset.sum_biUnion hdisj_outer
    _ = ∑ y ∈ A, ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y,
          ∑ z ∈ (Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a)).image
            (fun b => (Fin.snoc (Fin.snoc y a) b : Fin (r + 2) → ZMod N)), (1 : ℕ) :=
        Finset.sum_congr rfl (fun y hy => Finset.sum_biUnion (hdisj_inner y hy))
    _ = ∑ y ∈ A, ∑ a ∈ Sub38ExtensionEnergy.extSet38 S r y,
          ∑ b ∈ Sub38ExtensionEnergy.extSet38 S (r + 1) (Fin.snoc y a), (1 : ℕ) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun a _ =>
          Finset.sum_image (fun b _ b' _ h => (snoc_snoc_inj416 h).2.2)))
    _ = ∑ y ∈ A, Sub38ExtensionEnergy.pairEnergy38 S r y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Sub38ExtensionEnergy.sum_extCount_snoc_eq_pairEnergy38]
        apply Finset.sum_congr rfl
        intro a _
        simp [Sub38ExtensionEnergy.midpointExtCount_eq_card_extSet38]

/-- `ext2Finset416` over good prefixes sits inside `goodTuples (r+2)`:
every counted tuple is pairwise-good (both new pairs have midpoints
in `S`), regardless of the threshold condition on its prefix. -/
theorem ext2Finset416_subset_goodTuples416 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) {r : ℕ} {A : Finset (Fin r → ZMod N)}
    (hA : A ⊆ goodTuples (Sub31ZModConfig.midpointGoodPred S) r) :
    ext2Finset416 S A ⊆ goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 2) := by
  classical
  intro z hz
  simp only [ext2Finset416, Finset.mem_biUnion, Finset.mem_image] at hz
  obtain ⟨y, hyA, a, haE, b, hbE, hz⟩ := hz
  rw [← hz]
  exact Sub36Hext.sub36_snoc_mem_goodTuples
    (Sub36Hext.sub36_snoc_mem_goodTuples (hA hyA)
      (Sub38ExtensionEnergy.mem_extSet38_iff.mp haE))
    (Sub38ExtensionEnergy.mem_extSet38_iff.mp hbE)

/-- Hence the `goodPrefixes` pair sum is at most `#(goodTuples (r+2))`
(real form): the counting identity over `goodTuples` is an *upper*
bound for the `AvgPair` sum, not a lower bound. -/
theorem sum_pair_goodPrefixes_le_card_goodTuples416 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ : ℕ → ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S τ r,
        ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ))
      ≤ ((goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 2)).card : ℝ) := by
  classical
  have hle_nat : (∑ y ∈ goodPrefixes S τ r,
        Sub38ExtensionEnergy.pairEnergy38 S r y)
      ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          Sub38ExtensionEnergy.pairEnergy38 S r y :=
    Finset.sum_le_sum_of_subset_of_nonneg (goodPrefixes_subset_goodTuples S τ r)
      (fun y _ _ => Nat.zero_le _)
  rw [sum_pair_goodTuples416_eq_card] at hle_nat
  have hcast : ((∑ y ∈ goodPrefixes S τ r,
        Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
      ≤ (((goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 2)).card : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  push_cast at hcast
  exact hcast

/-- **One unconditional propagation slice**:
`τ(r)·#goodPrefixes_r ≤ #(goodTuples (r+1))` for `1 ≤ r`
(one application of `card_goodTuples_succ`, restricted to the subset
`goodPrefixes_r ⊆ goodTuples_r` where `τ(r) ≤ |E_y|`). -/
theorem tau_mul_card_goodPrefixes_le_card_goodTuples_succ416 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    {r : ℕ} (hr : 1 ≤ r) :
    Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 1)).card : ℝ) := by
  classical
  have hsumEq : ((goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 1)).card : ℝ)
      = ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    rw [card_goodTuples_succ]
    push_cast
    exact Finset.sum_congr rfl (fun y _ => rfl)
  calc Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.tau44 τ₁ K r := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum (fun y hy =>
          Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr hy)
    _ ≤ ∑ y ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (goodPrefixes_subset_goodTuples S (Sub44Propagation.tau44 τ₁ K) r)
          (fun y _ _ => Nat.cast_nonneg _)
    _ = ((goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 1)).card : ℝ) :=
        hsumEq.symm

/-- Second slice, same unconditional form at level `r+1`:
`τ(r+1)·#goodPrefixes_{r+1} ≤ #(goodTuples (r+2))`. Note the left side
involves `#goodPrefixes_{r+1}`, for which no unconditional lower bound
in terms of `#goodPrefixes_r` is available (that is the `hStep`
hypothesis of `mul_card_goodPrefixes_le_card_goodPrefixes_succ`). -/
theorem tau_succ_mul_card_goodPrefixes_succ_le416 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (r : ℕ) :
    Sub44Propagation.tau44 τ₁ K (r + 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (r + 1)).card : ℝ)
      ≤ ((goodTuples (Sub31ZModConfig.midpointGoodPred S) (r + 2)).card : ℝ) :=
  tau_mul_card_goodPrefixes_le_card_goodTuples_succ416 hτ₁pos hKpos
    (show 1 ≤ r + 1 by omega)

/-! ## §3. Density hypotheses: pointwise / weighted / aggregate -/

/-- **Pointwise midpoint density** (`PointwiseDensity416`):
`pair(E_y) ≥ (α/8)·|E_y|²` for every `y ∈ goodPrefixes_r`, `1 ≤ r < kf`.
This is the per-fibre sufficient form (cf. Sub413's
`e_y ≥ |E|²/F` reduction target, with `α/8` in place of `1/F`). -/
def PointwiseDensity416 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) :
    Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (1 / 8) * ((S.card : ℝ) / (N : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)

/-- **Weighted averaged midpoint density** (`WeightedAvgDensity416`):
`(α/8)·Σ_{good}|E_y| ≤ Σ_{good} pair(E_y)/|E_y|`. -/
def WeightedAvgDensity416 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) :
    Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- **Aggregate midpoint density** (`AvgDensity416`, the form named in
the assignment): `(α/8)·Σ_{good}|E_y|² ≤ Σ_{good} pair(E_y)`.
See the header: as a pure inequality in the fibre data
`(e_y, p_y)` this aggregate form does **not** imply
`AvgPairEighth220` (mass can sit on the largest fibres); the
pointwise/weighted forms below are the correct sufficient hypotheses. -/
def AvgDensity416 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)

/-- `WeightedAvgDensity416 ⇒ AvgPairEighth220`:
`(α/8)·τ(r)·#good_r ≤ (α/8)·Σ_{good}|E_y|` (since `τ(r) ≤ |E_y|` on
`goodPrefixes`) `≤ Σ pair/|E_y|`. -/
theorem avgPairEighth220_of_weightedAvgDensity416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hW : WeightedAvgDensity416 (kf := kf) S τ₁ K) :
    AvgPairEighth220 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  have hα8nn : (0 : ℝ) ≤ (1 / 8) * ((S.card : ℝ) / (N : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsumE : Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.tau44 τ₁ K r)
        = Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum (fun y hy =>
      Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr1 hy)
  calc (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ((1 / 8) * ((S.card : ℝ) / (N : ℝ)))
          * (Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    _ ≤ ((1 / 8) * ((S.card : ℝ) / (N : ℝ)))
          * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
              ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumE hα8nn
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        hW r hr1 hrkf

/-- Pointwise density gives the weighted averaged density termwise:
`pair(E_y)/|E_y| ≥ (α/8)·|E_y|` on good fibres (needs `|E_y| > 0`,
from `τ(r) ≤ |E_y|` and `τ(r) > 0`). -/
theorem weightedAvgDensity416_of_pointwiseDensity416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hP : PointwiseDensity416 (kf := kf) S τ₁ K) :
    WeightedAvgDensity416 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  have hτpos : (0 : ℝ) < Sub44Propagation.tau44 τ₁ K r :=
    Sub44Propagation.tau44_pos hτ₁pos hKpos r
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (1 / 8) * ((S.card : ℝ) / (N : ℝ))
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        ≤ ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    have hepos : (0 : ℝ)
        < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτpos
        (Sub44Propagation.tau44_le_card_extSet38_of_mem_goodPrefixes hr1 hy)
    have hp := hP r hr1 hrkf y hy
    rw [le_div_iff₀ hepos]
    convert hp using 1
    ring
  calc (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (1 / 8) * ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum hterm

/-- **Pointwise midpoint density ⇒ `AvgPairEighth220`** (via the
weighted averaged form). -/
theorem avgPairEighth220_of_pointwiseDensity416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ} (hτ₁pos : 0 < τ₁) (hKpos : 0 < K)
    (hP : PointwiseDensity416 (kf := kf) S τ₁ K) :
    AvgPairEighth220 (kf := kf) S τ₁ K :=
  avgPairEighth220_of_weightedAvgDensity416 hτ₁pos hKpos
    (weightedAvgDensity416_of_pointwiseDensity416 hτ₁pos hKpos hP)

/-- Pointwise density ⇒ the aggregate `AvgDensity416` (sum the
per-fibre bound). The converse implication at the level of pure fibre
inequalities is false (header counterexample), so `AvgDensity416`
alone is not used as a sufficient hypothesis here. -/
theorem avgDensity416_of_pointwiseDensity416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hP : PointwiseDensity416 (kf := kf) S τ₁ K) :
    AvgDensity416 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  calc (1 / 8) * ((S.card : ℝ) / (N : ℝ))
        * (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2)
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (1 / 8) * ((S.card : ℝ) / (N : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) :=
        Finset.sum_le_sum (fun y hy => hP r hr1 hrkf y hy)

/-! ## §4. The Titu route and its exact remaining hypothesis -/

/-- **Exact remaining hypothesis of the Titu/`M = |S|` route**
(`Ext2Count416`): `(1/8)·α·τ(r)·#good_r·|S| ≤ #(ext2Finset416)`,
equivalently `Σ_{goodPrefixes} pair(E_y) ≥ target·|S|` (by
`card_ext2Finset416_eq_sum_pair416`). Stronger than
`AvgPairEighth220` by the factor `|S|/avg|E_y|`; see header for why
τ-propagation (`tau_mul_card_goodPrefixes_le_card_goodTuples_succ416`
twice, granting even `hStep`) falls short by `(α/8)·|S|·(2K)²/τ(r)`. -/
def Ext2Count416 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < kf →
    (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
        * (S.card : ℝ)
      ≤ ((ext2Finset416 S (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)).card : ℝ)

/-- `Ext2Count416 ⇒ AvgPairEighth220`, via Sub223
`sum_pair_div_ge223` with the crude fibre bound `M = |S|`:
`Σ pair/|E| ≥ (Σ pair)/|S| = #(ext2)/|S| ≥ target`. -/
theorem avgPairEighth220_of_ext2Count416 {kf N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) {τ₁ K : ℝ}
    (hExt2 : Ext2Count416 (kf := kf) S τ₁ K) :
    AvgPairEighth220 (kf := kf) S τ₁ K := by
  classical
  intro r hr1 hrkf
  have hsposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hMbound : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) ≤ (S.card : ℝ) := by
    intro y _
    exact_mod_cast Finset.card_le_card (Sub38ExtensionEnergy.extSet38_subset S r y)
  have hW := Sub223AvgPairEighth.sum_pair_div_ge223 (S := S) (τ₁ := τ₁) (K := K)
    (r := r) (M := (S.card : ℝ)) hsposR hMbound
  have hcardR : ((ext2Finset416 S
        (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)).card : ℝ)
      = ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ) := by
    have h := card_ext2Finset416_eq_sum_pair416 S
      (goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)
    exact_mod_cast h
  have hHyp := hExt2 r hr1 hrkf
  rw [hcardR] at hHyp
  calc (1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ((1 / 8) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            * (S.card : ℝ)) / (S.card : ℝ) := by
        rw [mul_div_cancel_right₀ _ hsposR.ne']
    _ ≤ (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)) / (S.card : ℝ) :=
        (div_le_div_iff_of_pos_right hsposR).mpr hHyp
    _ ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          ((Sub38ExtensionEnergy.pairEnergy38 S r y : ℕ) : ℝ)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := hW

end Erdos787Analytic.Sub418TripleTau

#print axioms Erdos787Analytic.Sub418TripleTau.inv_K_le_eighth_alpha416
#print axioms Erdos787Analytic.Sub418TripleTau.tau_mul_card_div_K_le_eighth416
#print axioms Erdos787Analytic.Sub418TripleTau.weightedAtLevel416_of_avgPair
#print axioms Erdos787Analytic.Sub418TripleTau.weightedAt416_of_avgPair
#print axioms Erdos787Analytic.Sub418TripleTau.snoc_snoc_inj416
#print axioms Erdos787Analytic.Sub418TripleTau.sum_goodTuples_succ416
#print axioms Erdos787Analytic.Sub418TripleTau.sum_pair_goodTuples416_eq_card
#print axioms Erdos787Analytic.Sub418TripleTau.card_ext2Finset416_eq_sum_pair416
#print axioms Erdos787Analytic.Sub418TripleTau.ext2Finset416_subset_goodTuples416
#print axioms Erdos787Analytic.Sub418TripleTau.sum_pair_goodPrefixes_le_card_goodTuples416
#print axioms Erdos787Analytic.Sub418TripleTau.tau_mul_card_goodPrefixes_le_card_goodTuples_succ416
#print axioms Erdos787Analytic.Sub418TripleTau.tau_succ_mul_card_goodPrefixes_succ_le416
#print axioms Erdos787Analytic.Sub418TripleTau.avgPairEighth220_of_weightedAvgDensity416
#print axioms Erdos787Analytic.Sub418TripleTau.weightedAvgDensity416_of_pointwiseDensity416
#print axioms Erdos787Analytic.Sub418TripleTau.avgPairEighth220_of_pointwiseDensity416
#print axioms Erdos787Analytic.Sub418TripleTau.avgDensity416_of_pointwiseDensity416
#print axioms Erdos787Analytic.Sub418TripleTau.avgPairEighth220_of_ext2Count416
