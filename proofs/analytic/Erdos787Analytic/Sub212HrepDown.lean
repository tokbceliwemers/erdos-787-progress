import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub210HrepProd
import Erdos787Analytic.Sub208NearAmbient

/-!
# Sub212: what `final_interval_bound166` actually consumes from `hRep166`

Scratch only: `C:\Temp\opencode\sub212_hrepdown.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `sorry`/`native_decide`.

## 1. Downstream trace (verbatim consumption)

In `Sub166AssemblyScale.final_interval_bound166` (834-961) and in its
copy `Sub208NearAmbient.nearAmbient208`, `hRep166`/`hRepS` is applied
**once**, at the single produced tuple `S = X''.image f`, giving
`Sub59MidAvgExt.MidAvgExtRep44 S (tau1Canon S) K 1 0` with
`K = 8*exp(363*kf)`.  It is then consumed only through
`Sub59MidAvgExt.exists_tau_sigma_of_midAvgExtRep44`, which produces
per-prefix bounds at every level `r < kf`, for every
`y ∈ goodPrefixes S (tau44 τ₁ K) r`:
`|Ext(y)| * (2 * τ (r+1)) ≤ pairEnergy38 S r y` and the σ-form.
Those feed `hStep_of_pairEnergy_avgHalf_forall`, giving the
**per-prefix** step
`σ r * N ≤ #{a : midpointGoodPred … ∧ snoc y a ∈ goodPrefixes (r+1)}`
for every good `y`, and finally
`exists_injective_midpoint_config_of_good_prefixes`.

The last lemma, however, consumes the per-prefix step only through
`prod_mul_pow_le_card_goodPrefixes`, whose induction step is
`mul_card_goodPrefixes_le_card_goodPrefixes_succ`.  Reading that proof
verbatim (TuranConflict:10176-10256): the per-prefix hypothesis is used
only in the single line `Finset.sum_le_sum hStep` to prove the **summed**
inequality `σ * #good r ≤ Σ_y count_y`, after which
`Σ_y count_y = |A| ≤ #good (r+1)` for the disjoint-union set `A` of good
snoc-extensions.  No other use of uniformity in `y` is made anywhere in
`exists_injective_midpoint_config_of_good_prefixes` (10318-10354): it
only needs `#good k > k²·N^(k-1)` to force an injective tuple.

**Verdict:** per-fibre `MidAvgExtRep44` is *not* genuinely needed for
the counting conclusion.  The exact summed form consumed is
`hStepAvg`: for every `r < kf`,
`(σ r * N) * #good r ≤ Σ_{y ∈ good r} count_y`.
This is the Sub180 lesson (`graph_count_aux171` consumed its pointwise
hypothesis only via `Finset.sum_le_sum`): uniformity over pasts/prefixes
is an artefact of the stated interfaces, not of the induction.
`mul_card_goodPrefixes_le_card_goodPrefixes_succ_avg212`,
`prod_mul_pow_le_card_goodPrefixes_avg212` and
`exists_injective_midpoint_config_of_good_prefixes_avg212` below reprove
that chain from `hStepAvg` alone.  Caveat: this does **not** prove the
uniform per-prefix `hStep`; if a later lemma needed a good extension of
*every* prefix, per-fibre input would be essential there.  In
`final_interval_bound166` no such use occurs.

## 2. The averaged representation form `AvgRep212`

Reverse-Markov at a prefix `y` (`exists_many_good_extensions_of_avg`
with max `|Ext(y)|`, threshold `τ (r+1)`) gives, writing
`count_y = #{a ∈ Ext(y) : τ(r+1) ≤ |Ext(snoc y a)|}`,
`pairEnergy(y) ≤ count_y * |Ext(y)| + τ(r+1) * |Ext(y)|`, i.e.
`count_y ≥ pair_y/|Ext(y)| - τ(r+1)`.  Summing, the summed step
`Σ count_y ≥ τ(r+1) * #good r` follows from the **weighted** averaged
bound `Σ_y pair_y/|Ext(y)| ≥ 2 * τ(r+1) * #good r`.  Since
`midRepSum44 (Ext(y)) ≤ pairEnergy38 S r y` (odd `N`), the weighted
midpoint form below suffices.  This is `AvgRep212 S τ₁ K`:
for every `r`,
`2 * tau44 τ₁ K (r+1) * #good r ≤ Σ_{y ∈ good r} midRep(Ext_r y)/|Ext_r y|`.
Level `r = 0` is an equality from `τ₁ = tau1Canon S` alone
(`avgRep212_zero_of_tau1Canon212`); levels `r ≥ 1` are the new input.
Per-fibre `MidAvgExtRep44` implies it termwise
(`avgRep212_of_midAvgExtRep44_212`), so it is a genuine weakening.

The *unweighted* candidate `Σ |Ext(y)|²/K ≤ Σ midRep(Ext(y))` does
**not** imply the weighted form, nor the summed step, from the available
per-fibre inequalities (`E ≤ midRep ≤ pair ≤ E²`,
`pair ≤ c*E + (E-c)*τnext`): see the abstract countermodel
`unweighted_countermodel212` (10 fibres, `E = (550,200,…,200)`,
`τr = 200`, `K = 10`, `τnext = 10`, counts `c = (99,0,…,0)`, pair sums
`p = (58509,1800,…,1800)`; unweighted sum `66250 ≤ 74709 = Σp`, but
`Σc = 99 < 100 = τnext * 10` and `Σ p/E ≈ 187.4 < 200`).  Concentrating
pair mass on the largest fibre defeats unweighted-to-weighted transfer
(the Cauchy–Schwarz direction in the brief is wrong for this step).

Section 4 below proves the `nearAmbient208`-style assembly from
`AvgRep212`, and Section 5 records exactly what is missing to prove
`AvgRep212` for produced tuples.

## 3. `Hp1Ext211` for produced tuples at large `kf` (Sub209 method)

Sub210's `card_ext_ge210` gives, for good `y` at level `s+1`,
`|Ext(y)| ≥ N / (17 * Mdbl⁴ * (2K)^(s+1))` (the τ-floor).  The Sub209
prime-by-diffset method applied to the preimage `Ty` of `Ext(y)` would
choose `P ∈ (4|2Ty-2Ty|, 8|2Ty-2Ty|]` with
`|2Ty-2Ty| ≤ |2Xp-2Xp| ≤ Dd⁴ * |Xp| ≤ 2 * Dd⁴ * |X''|`, extract
`X''' ⊆ Ty` with `|X'''| ≥ |Ty|/2`, and need the prime density floor
`|X'''|/P ≥ 1/(34 * Mdbl⁴)`.  The density actually guaranteed is only
`≥ 1 / (544 * Dd⁴ * Mdbl⁴ * (2K)^(s+1))`
(`density_ratio_ge212`), which is below the floor by the factor
`16 * Dd⁴ * (2K)^(s+1)` (`prime_density_guaranteed_lt_floor212`):
at `s = 0` already by `32 * K * Dd⁴ ≫ 1`.  Hence the Sub209 method does
**not** prove `Hp1Ext211` for fibres, at any level, even at the
`hkbig` scale.  This is a failure of the method/guarantee, not a
counterexample: no large-`kf` produced tuple violating `Hp1Ext211` is
constructed here (the `kf = 1` spheres of Sub211 are diagonal-closed at
`kf ≳ 2^88` since their fibres are `≪ K = 8*exp(363*kf)`).

## 4/5. Assembly and the exact remaining input

`CountingInputProd212` (produced tuples, `nearAmbient208` shape) with
conclusions `hP1` (the `hp1_prod209` shape; for `S = X''.image f` this
is exactly `hp1_prod209`'s conclusion) **and** `AvgRep212 S (tau1Canon S) K`
gives `nearAmbient212 : False` (`final212_of_countingInputProd212`),
by the averaged chain above.  `AvgRep212` for produced tuples is
**not** proved from `hp1_prod209` + τ-definitions: `hp1_prod209` is the
level-`1` bound for `S` itself (it yields the `τ₁` lower bound used in
the collision threshold, and level `0` of `AvgRep212` is definitional),
but gives nothing about the weighted sums over `good_{s+1}` fibres for
`s ≥ 0`.  The exact extra input needed is therefore `AvgRep212` itself
at produced tuples (equivalently the weighted pair form, or the summed
step `hStepAvg` directly).  A sampler/Gram input of MonoBudget198 /
AvgPerIndex185 type at the constant family `X_i = Ã_i = S` is a
candidate route to the summed step, but it is not discharged here:
`MonoBudget198` is not proved from `sigmaAudit163 ≤ v163` in Sub198
(§198.4-198.5), and its `AvgLastStep185` fibre sum is `Σ|Ext(y)|` over
`prodGoodTuples`, not the weighted `Σ midRep/|Ext|` over
`goodPrefixes`, so the identification + threshold conversion is part of
what such a route would still have to supply.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open scoped Pointwise
open Classical

namespace Erdos787Analytic
namespace Sub212HRepDown

set_option maxRecDepth 8192

/-! ## Part 1: the averaged step suffices for the good-prefix count -/

/-- **Summed one-step count.**  If the summed step
`σ * #good r ≤ Σ_{y ∈ good r} count_y` holds (count_y = good snoc
extensions of `y`), then `σ * #good r ≤ #good (r+1)`.  Proof: the
in-tree `mul_card_goodPrefixes_le_card_goodPrefixes_succ` proof with
its single `Finset.sum_le_sum hStep` replaced by the hypothesis. -/
theorem mul_card_goodPrefixes_le_card_goodPrefixes_succ_avg212
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ : ℕ → ℝ} {r : ℕ} {σ : ℝ}
    (hStepAvg : σ * ((goodPrefixes S τ r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S τ r,
          (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) :
    σ * ((goodPrefixes S τ r).card : ℝ)
      ≤ ((goodPrefixes S τ (r + 1)).card : ℝ) := by
  classical
  set A := (goodPrefixes S τ r).biUnion (fun y =>
    ((Finset.univ.filter
      (fun a => Sub31ZModConfig.midpointGoodPred S r y a
        ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).image
          (fun a => (Fin.snoc y a : Fin (r + 1) → ZMod N)))) with hAdef
  have hsnoc_inj : ∀ y : Fin r → ZMod N,
      Function.Injective (fun a => Fin.snoc y a : ZMod N → (Fin (r + 1) → ZMod N)) := by
    intro y a a' h
    have hlast := congrFun h (Fin.last r)
    simpa [Fin.snoc_last] using hlast
  have hdisj : ∀ y ∈ goodPrefixes S τ r, ∀ y' ∈ goodPrefixes S τ r, y ≠ y' →
      Disjoint
        (((Finset.univ.filter
          (fun a => Sub31ZModConfig.midpointGoodPred S r y a
            ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).image
              (fun a => (Fin.snoc y a : Fin (r + 1) → ZMod N))))
        (((Finset.univ.filter
          (fun a => Sub31ZModConfig.midpointGoodPred S r y' a
            ∧ Fin.snoc y' a ∈ goodPrefixes S τ (r + 1))).image
              (fun a => (Fin.snoc y' a : Fin (r + 1) → ZMod N)))) := by
    intro y _ y' _ hyne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, _, hxa⟩ := Finset.mem_image.mp hx
    obtain ⟨a', _, hxa'⟩ := Finset.mem_image.mp hx'
    apply hyne
    funext i
    have h2 := congrFun (hxa.trans hxa'.symm) i.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h2
    exact h2
  have hAcard : A.card
      = ∑ y ∈ goodPrefixes S τ r,
          (Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card := by
    rw [hAdef, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.card_image_of_injective _ (hsnoc_inj y)
  have hAsub : A ⊆ goodPrefixes S τ (r + 1) := by
    intro x hx
    rw [hAdef, Finset.mem_biUnion] at hx
    obtain ⟨y, _, hximg⟩ := hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hximg
    exact (Finset.mem_filter.mp ha).2.2
  have hAcardR : (A.card : ℝ)
      = ∑ y ∈ goodPrefixes S τ r,
          (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ)) := by
    rw [hAcard]
    push_cast
    rfl
  have hle : (A.card : ℝ) ≤ ((goodPrefixes S τ (r + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hAsub
  rw [← hAcardR] at hStepAvg
  exact le_trans hStepAvg hle

/-- **Product count from the summed step.**  Averaged analogue of
`prod_mul_pow_le_card_goodPrefixes`. -/
theorem prod_mul_pow_le_card_goodPrefixes_avg212
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ σ : ℕ → ℝ} (k : ℕ)
    (hσ : ∀ r < k, 0 ≤ σ r)
    (hStepAvg : ∀ r < k,
      (σ r * (N : ℝ)) * ((goodPrefixes S τ r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes S τ r,
            (((Finset.univ.filter
              (fun a => Sub31ZModConfig.midpointGoodPred S r y a
                ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ))) :
    (∏ r ∈ Finset.range k, σ r) * (N : ℝ) ^ k
      ≤ ((goodPrefixes S τ k).card : ℝ) := by
  induction k with
  | zero =>
      simp [card_goodPrefixes_zero]
  | succ k ih =>
      have ih' := ih (fun r hr => hσ r (by omega))
        (fun r hr => hStepAvg r (by omega))
      have hstep := mul_card_goodPrefixes_le_card_goodPrefixes_succ_avg212
        (S := S) (τ := τ) (r := k) (σ := σ k * (N : ℝ))
        (hStepAvg k (by omega))
      have hk0 : 0 ≤ σ k * (N : ℝ) :=
        mul_nonneg (hσ k (by omega)) (Nat.cast_nonneg _)
      calc (∏ r ∈ Finset.range (k + 1), σ r) * (N : ℝ) ^ (k + 1)
          = (σ k * (N : ℝ)) * ((∏ r ∈ Finset.range k, σ r) * (N : ℝ) ^ k) := by
            rw [Finset.prod_range_succ, pow_succ]
            ring
        _ ≤ (σ k * (N : ℝ)) * ((goodPrefixes S τ k).card : ℝ) :=
            mul_le_mul_of_nonneg_left ih' hk0
        _ ≤ ((goodPrefixes S τ (k + 1)).card : ℝ) := hstep

/-- **Injective configuration from the summed step.**  Averaged
analogue of `exists_injective_midpoint_config_of_good_prefixes`:
identical conclusion, with the per-prefix `hStep` replaced by
`hStepAvg`.  Proof verbatim from the in-tree lemma with
`prod_mul_pow_le_card_goodPrefixes_avg212` in place of the product
count. -/
theorem exists_injective_midpoint_config_avg212
    {N : ℕ} [NeZero N] {S : Finset (ZMod N)} {τ σ : ℕ → ℝ} {k : ℕ}
    (hσ : ∀ r < k, 0 ≤ σ r)
    (hStepAvg : ∀ r < k,
      (σ r * (N : ℝ)) * ((goodPrefixes S τ r).card : ℝ)
        ≤ ∑ y ∈ goodPrefixes S τ r,
            (((Finset.univ.filter
              (fun a => Sub31ZModConfig.midpointGoodPred S r y a
                ∧ Fin.snoc y a ∈ goodPrefixes S τ (r + 1))).card : ℝ)))
    (hthresh : (k : ℝ) * (k : ℝ) * (N : ℝ) ^ (k - 1)
      < (∏ r ∈ Finset.range k, σ r) * (N : ℝ) ^ k) :
    ∃ x ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k,
      Function.Injective x ∧ (∀ i, x i ∈ S) ∧
      ∀ i j : Fin k, i < j →
        ∃ z ∈ S, x i + x j = z + z ∧ x i ≠ z ∧ x j ≠ z := by
  classical
  have hcount := prod_mul_pow_le_card_goodPrefixes_avg212
    (S := S) (τ := τ) (σ := σ) k hσ hStepAvg
  have hgt : k * k * N ^ (k - 1) < (goodPrefixes S τ k).card := by
    have hltR : ((k * k * N ^ (k - 1) : ℕ) : ℝ)
        < (((goodPrefixes S τ k).card : ℝ)) := by
      push_cast
      exact lt_of_lt_of_le hthresh hcount
    exact_mod_cast hltR
  obtain ⟨x, hxgood, hxinj⟩ := exists_injective_of_card_gt (goodPrefixes S τ k)
    (by rw [ZMod.card N]; exact hgt)
  have hxtuples : x ∈ goodTuples (Sub31ZModConfig.midpointGoodPred S) k :=
    goodPrefixes_subset_goodTuples S τ k hxgood
  obtain ⟨hxS, hxPair⟩ :=
    Sub31ZModConfig.mem_goodTuples_midpointGoodPred hxtuples
  refine ⟨x, hxtuples, hxinj, hxS, fun i j hij => ?_⟩
  obtain ⟨z, hzS, hz⟩ := hxPair i j hij
  refine ⟨z, hzS, hz, ?_, ?_⟩
  · intro hiz
    rw [← hiz] at hz
    have hxj : x j = x i := by linear_combination hz
    exact (ne_of_lt hij) (hxinj hxj).symm
  · intro hjz
    rw [← hjz] at hz
    have hxi : x i = x j := by linear_combination hz
    exact (ne_of_lt hij) (hxinj hxi)

/-! ## Part 2: `AvgRep212` and the summed step from it -/

/-- **Averaged representation hypothesis (`AvgRep212`).**  At every
level `r`, the weighted summed midpoint bound over good `r`-prefixes:
`2 * τ (r+1) * #good r ≤ Σ_y midRep(Ext_r y) / |Ext_r y|`, with
`τ = tau44 τ₁ K`.  Level `0` is definitional for `τ₁ = tau1Canon S`
(see `avgRep212_zero_of_tau1Canon212`); levels `≥ 1` are the averaged
replacement for the per-fibre `MidAvgExtRep44`. -/
def AvgRep212 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ,
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- **Level 0 of `AvgRep212` is free** for `τ₁ = tau1Canon S`:
`#good 0 = 1`, `Ext_0 = S`, and `midRep(S)/|S| = 2 * tau1Canon S` by
definition.  No hp1 input is used. -/
theorem avgRep212_zero_of_tau1Canon212 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (K : ℝ) :
    (2 * Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K (0 + 1))
        * ((goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 0).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 0,
          Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S 0 y)
            / ((Sub38ExtensionEnergy.extSet38 S 0 y).card : ℝ) := by
  have hcardpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hsum : (∑ y ∈ goodPrefixes S
        (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S) K) 0,
          Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S 0 y)
            / ((Sub38ExtensionEnergy.extSet38 S 0 y).card : ℝ))
      = Sub44Propagation.midRepSum44 S / (S.card : ℝ) := by
    rw [goodPrefixes_zero]
    simp [Sub38ExtensionEnergy.extSet38_zero]
  rw [hsum, card_goodPrefixes_zero, Sub44Propagation.tau44_one]
  have heq : (2 : ℝ) * Sub57FinalAssembly.tau1Canon S * ((1 : ℕ) : ℝ)
      = Sub44Propagation.midRepSum44 S / (S.card : ℝ) := by
    rw [Sub57FinalAssembly.tau1Canon]
    push_cast
    field_simp
  exact le_of_eq heq

/-- **Per-fibre implies averaged.**  `MidAvgExtRep44 S τ₁ K 1 0` plus
`τ₁ = tau1Canon S` (only used at level `0`) implies `AvgRep212 S τ₁ K`.
Termwise at successor levels: goodness gives `τ (s+1) ≤ |Ext(y)|`, the
per-fibre bound gives `|Ext(y)|/K ≤ midRep(Ext(y))/|Ext(y)|`, and
`τ (s+1)/K = 2 * τ (s+2)`. -/
theorem avgRep212_of_midAvgExtRep44_212 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hK : 0 < K) (hτ₁pos : 0 < τ₁)
    (hτ₁eq : τ₁ = Sub57FinalAssembly.tau1Canon S)
    (hRep : Sub59MidAvgExt.MidAvgExtRep44 S τ₁ K 1 0) :
    AvgRep212 S τ₁ K := by
  intro r
  cases r with
  | zero =>
      rw [hτ₁eq]
      exact avgRep212_zero_of_tau1Canon212 hSpos K
  | succ s =>
      -- Termwise bound at each good (s+1)-prefix.
      have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1),
          2 * Sub44Propagation.tau44 τ₁ K (s + 1 + 1)
            ≤ Sub44Propagation.midRepSum44
                  (Sub38ExtensionEnergy.extSet38 S (s + 1) y)
                / ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
        intro y hy
        have hyτ := Sub44Propagation.tau44_succ_le_card_extSet38_of_mem_goodPrefixes hy
        have hEpos : (0 : ℝ)
            < ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) :=
          lt_of_lt_of_le (Sub44Propagation.tau44_pos hτ₁pos hK _) hyτ
        have hy' : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ (K * 1 ^ 0)) (s + 1) := by
          simpa using hy
        have hmid := hRep s y hy'
        simp only [pow_zero, mul_one] at hmid
        have hrec := Sub44Propagation.two_mul_K_mul_tau44_succ_succ (τ₁ := τ₁) hK s
        have h2τ : 2 * Sub44Propagation.tau44 τ₁ K (s + 1 + 1)
            = Sub44Propagation.tau44 τ₁ K (s + 1) / K := by
          rw [eq_div_iff_mul_eq hK.ne']
          linarith [hrec]
        have hEK : ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) / K
            ≤ Sub44Propagation.midRepSum44
                  (Sub38ExtensionEnergy.extSet38 S (s + 1) y)
                / ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) := by
          rw [div_le_div_iff₀ hK hEpos]
          have hsq : (((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) ^ 2
              ≤ Sub44Propagation.midRepSum44
                    (Sub38ExtensionEnergy.extSet38 S (s + 1) y) * K :=
            (div_le_iff₀ hK).mp hmid
          have heq : ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)
                * ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)
              = (((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) ^ 2 := by
            ring
          rw [heq]
          exact hsq
        have hτK : Sub44Propagation.tau44 τ₁ K (s + 1) / K
            ≤ ((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ) / K :=
          (div_le_div_iff_of_pos_right hK).mpr hyτ
        rw [h2τ]
        exact le_trans hτK hEK
      have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1),
            (2 * Sub44Propagation.tau44 τ₁ K (s + 1 + 1) : ℝ))
          = (2 * Sub44Propagation.tau44 τ₁ K (s + 1 + 1))
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (s + 1)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [← hconst]
      exact Finset.sum_le_sum hterm

/-- **Summed step from `AvgRep212`.**  The exact averaged form consumed
by the product induction: for every `r`,
`(σ r * N) * #good r ≤ Σ_{y ∈ good r} count_y` with
`σ = sigma44 τ₁ K N`.  Proof: per prefix, reverse Markov gives
`pair_y ≤ count_y * |Ext(y)| + τ(r+1) * |Ext(y)|`; with
`midRep ≤ pair` this is `midRep_y/|Ext(y)| - τ(r+1) ≤ count_y`;
summing and using `AvgRep212` gives
`Σ count_y ≥ 2τ(r+1)#good - τ(r+1)#good = τ(r+1)#good = σ r * N * #good`. -/
theorem sum_goodExtensions_ge_of_avgRep212 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hNodd : Odd N) (hSpos : 0 < S.card) (hK : 0 < K) (hτ₁pos : 0 < τ₁)
    (hAvg : AvgRep212 S τ₁ K) (r : ℕ) :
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
  -- Per-prefix bound: midRep/|Ext| - τ(r+1) ≤ count_y (in ℝ).
  have hper : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      Sub44Propagation.midRepSum44 (Sub38ExtensionEnergy.extSet38 S r y)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        - Sub44Propagation.tau44 τ₁ K (r + 1)
      ≤ (((Finset.univ.filter
          (fun a => Sub31ZModConfig.midpointGoodPred S r y a
            ∧ Fin.snoc y a ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ)) := by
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
    have hpairLe : (Sub38ExtensionEnergy.pairEnergy38 S r y : ℝ)
        ≤ (((Finset.univ.filter
            (fun a => Sub31ZModConfig.midpointGoodPred S r y a
              ∧ Fin.snoc y a ∈ goodPrefixes S
                  (Sub44Propagation.tau44 τ₁ K) (r + 1))).card : ℝ))
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          + Sub44Propagation.tau44 τ₁ K (r + 1)
            * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
      linarith [hrev, hmulLe]
    have hmidLe := Sub44Propagation.midRepSum44_le_pairEnergy38 (S := S) hNodd r y
    have hdiv : Sub44Propagation.midRepSum44 (Sub38ExtensionEnergy.extSet38 S r y)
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
      exact le_trans hmidLe hpairLe
    linarith
  have hsumPer := Finset.sum_le_sum hper
  have hsumEq : (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (Sub44Propagation.midRepSum44 (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          - Sub44Propagation.tau44 τ₁ K (r + 1)))
      = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
            Sub44Propagation.midRepSum44 (Sub38ExtensionEnergy.extSet38 S r y)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
        - Sub44Propagation.tau44 τ₁ K (r + 1)
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hAvgR := hAvg r
  have hσeq : Sub44Propagation.sigma44 τ₁ K N r * (N : ℝ)
      = Sub44Propagation.tau44 τ₁ K (r + 1) :=
    Sub44Propagation.sigma44_mul_N hNne r
  rw [hσeq]
  linarith [hsumPer, hsumEq.le, hAvgR]

/-! ## Part 3: the unweighted summed form does not imply the weighted form -/

/-- **Abstract countermodel: unweighted `ΣE²/K ≤ Σp` does not imply
`AvgRep212`'s weighted form, nor the summed step.**  Ten abstract
fibres with `E = (550,200,…,200)`, pair sums `p = (58509,1800,…,1800)`,
good-extension counts `c = (99,0,…,0)`, at `τr = 200`, `K = 10`,
`τnext = τr/(2K) = 10`.  Constraints are exactly those available
per fibre: `τr ≤ E_i`, `E_i ≤ p_i ≤ E_i²` (diagonal pair bound and
trivial bound), `p_i ≤ c_i * E_i + (E_i - c_i) * τnext` (good slots
contribute at most `E_i`, bad slots at most `τnext`).  Then
`ΣE²/K = 66250 ≤ 74709 = Σp`, but `Σc = 99 < 100 = τnext * 10` and
`Σ p_i/E_i ≈ 187.4 < 200 = 2 * τnext * 10`.  So the unweighted summed
inequality (with `midRep ≤ pair` giving `ΣE²/K ≤ Σpair`) cannot be
promoted to `AvgRep212`, nor to the summed step, from these
inequalities alone; the weighted form is strictly stronger as an
abstract hypothesis.  (No geometric realisation is claimed.) -/
theorem unweighted_countermodel212 :
    ∃ E p c : ℕ → ℝ,
      (∀ i ∈ Finset.range 10, (200 : ℝ) ≤ E i) ∧
      (∀ i ∈ Finset.range 10, E i ≤ p i ∧ p i ≤ (E i) ^ 2) ∧
      (∀ i ∈ Finset.range 10, 0 ≤ c i ∧ c i ≤ E i ∧
        p i ≤ c i * E i + (E i - c i) * 10) ∧
      (∑ i ∈ Finset.range 10, (E i) ^ 2) / 10 ≤ ∑ i ∈ Finset.range 10, p i ∧
      (∑ i ∈ Finset.range 10, c i) = 99 ∧
      ¬ ((200 : ℝ) ≤ ∑ i ∈ Finset.range 10, p i / E i) := by
  refine ⟨fun i => if i = 0 then 550 else 200,
    fun i => if i = 0 then 58509 else 1800,
    fun i => if i = 0 then 99 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases h : i = 0 <;> simp [h] <;> norm_num
  · intro i _
    by_cases h : i = 0 <;> simp [h] <;> norm_num
  · intro i _
    by_cases h : i = 0 <;> simp [h] <;> norm_num
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]
  · norm_num [Finset.sum_range_succ]

/-! ## Part 4: Sub209 prime-by-diffset density guarantee for fibres -/

/-- The density lower bound guaranteed by the Sub209 method for an
extension fibre (see `density_ratio_ge212`) is **strictly below** the
prime density floor `1/(34 * Mdbl⁴)`, by the factor
`16 * Dd⁴ * (2K)^(s+1)`. -/
theorem prime_density_guaranteed_lt_floor212 {kf : ℕ} (hk1 : 1 ≤ kf) (s : ℕ) :
    1 / (544 * (Sub69MdblBound.Dd kf) ^ 4 * (Sub69MdblBound.Mdbl kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1))
      < 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4) := by
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Mdbl hk1)
  have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hpow1 : (1 : ℝ) ≤ (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) :=
    one_le_pow₀ (by linarith)
  have hDd4 : (1 : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 4 := one_le_pow₀ hDd1
  have hfactor : (1 : ℝ)
      < 16 * (Sub69MdblBound.Dd kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by
    have hnn : (0 : ℝ)
        < (Sub69MdblBound.Dd kf) ^ 4
          * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by positivity
    nlinarith [hDd4, hpow1, hnn]
  have hlt : 34 * (Sub69MdblBound.Mdbl kf) ^ 4
      < 544 * (Sub69MdblBound.Dd kf) ^ 4 * (Sub69MdblBound.Mdbl kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by
    have heq : 544 * (Sub69MdblBound.Dd kf) ^ 4 * (Sub69MdblBound.Mdbl kf) ^ 4
          * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1)
        = (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
          * (16 * (Sub69MdblBound.Dd kf) ^ 4
            * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1)) := by ring
    rw [heq]
    exact lt_mul_of_one_lt_right (by positivity) hfactor
  exact one_div_lt_one_div_of_lt (by positivity) hlt

/-- **Density guaranteed by the Sub209 method, abstract form.**  Given
the τ-floor `N/(17*Mdbl⁴*Kpow) ≤ E` for a fibre, a halved subset
`E/2 ≤ T`, and a prime modulus bound `P ≤ 16*Dd⁴*X` with `X ≤ N`
(`P ≤ 8*|2Ty-2Ty| ≤ 8*Dd⁴*|Xp| ≤ 16*Dd⁴*|X''|` in the application),
the density `T/P` is at least
`1/(544 * Dd⁴ * Mdbl⁴ * Kpow)`. -/
theorem density_ratio_ge212 {E T P X N Dd Mdbl Kpow : ℝ}
    (hN : 0 < N) (_hXpos : 0 < X) (hXle : X ≤ N)
    (hDdpos : 0 < Dd) (hMdblpos : 0 < Mdbl) (hKpowpos : 0 < Kpow)
    (hE : N / (17 * Mdbl ^ 4 * Kpow) ≤ E)
    (hT : E / 2 ≤ T) (hPpos : 0 < P) (hPle : P ≤ 16 * Dd ^ 4 * X) :
    1 / (544 * Dd ^ 4 * Mdbl ^ 4 * Kpow) ≤ T / P := by
  have hPleN : P ≤ 16 * Dd ^ 4 * N :=
    le_trans hPle (mul_le_mul_of_nonneg_left hXle (by positivity))
  have h1 : (1 / (544 * Dd ^ 4 * Mdbl ^ 4 * Kpow)) * P
      ≤ N / (34 * Mdbl ^ 4 * Kpow) := by
    have hmul := mul_le_mul_of_nonneg_left hPleN
      (show (0 : ℝ) ≤ 1 / (544 * Dd ^ 4 * Mdbl ^ 4 * Kpow) by positivity)
    refine le_trans hmul (le_of_eq ?_)
    field_simp
    ring
  have h2 : N / (34 * Mdbl ^ 4 * Kpow) ≤ T := by
    have heq : N / (34 * Mdbl ^ 4 * Kpow) = (N / (17 * Mdbl ^ 4 * Kpow)) / 2 := by
      field_simp
      ring
    rw [heq]
    exact le_trans ((div_le_div_iff_of_pos_right (by norm_num)).mpr hE) hT
  exact (le_div_iff₀ hPpos).mpr (le_trans h1 h2)

/-- **Sub209 method fails for extension fibres (density form).**
For a good prefix `y` at level `s+1` of a set `S` satisfying the
level-1 bound and the Mdbl-density (so Sub210's `card_ext_ge210`
τ-floor applies), any prime-modulus density `T/P` obtained by the
Sub209 halving/diffset method (`E/2 ≤ T`, `P ≤ 16*Dd⁴*X`, `X ≤ N`) is
guaranteed only up to a bound **strictly below** the required floor
`1/(34*Mdbl⁴)`.  Hence that method cannot discharge the α-floor for
`Hp1Ext211` fibres, at any `s ≥ 0` and any `kf ≥ 1` (in particular at
the `hkbig` scale); the shortfall factor is
`16 * Dd⁴ * (2K)^(s+1)`. -/
theorem ext_prime_density_guarantee212 {kf s N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {y : Fin (s + 1) → ZMod N} {T P X : ℝ}
    (hk1 : 1 ≤ kf) (hSpos : 0 < S.card)
    (hLevel1 : ((S.card : ℝ)) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 S)
    (hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ (S.card : ℝ))
    (hy : y ∈ goodPrefixes S
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S)
        (8 * Real.exp (363 * (kf : ℝ)))) (s + 1))
    (hNposR : (0 : ℝ) < (N : ℝ)) (hXpos : 0 < X) (hXle : X ≤ (N : ℝ))
    (hT : (((Sub38ExtensionEnergy.extSet38 S (s + 1) y).card : ℝ)) / 2 ≤ T)
    (hPpos : 0 < P) (hPle : P ≤ 16 * (Sub69MdblBound.Dd kf) ^ 4 * X) :
    (1 / (544 * (Sub69MdblBound.Dd kf) ^ 4 * (Sub69MdblBound.Mdbl kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1)) ≤ T / P)
    ∧ (1 / (544 * (Sub69MdblBound.Dd kf) ^ 4 * (Sub69MdblBound.Mdbl kf) ^ 4
        * (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1))
      < 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) := by
  have hE := Sub210HRepProd.card_ext_ge210 (kf := kf) (s := s)
    (K := 8 * Real.exp (363 * (kf : ℝ))) hSpos (by positivity) hLevel1 hdensity hy
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd hk1)
  have hMdblpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Mdbl hk1)
  have hKpowpos : (0 : ℝ)
      < (2 * (8 * Real.exp (363 * (kf : ℝ)))) ^ (s + 1) := by positivity
  exact ⟨density_ratio_ge212 hNposR hXpos hXle hDdpos hMdblpos hKpowpos
    hE hT hPpos hPle, prime_density_guaranteed_lt_floor212 hk1 s⟩

/-! ## Part 5: assembly (`nearAmbient208` shape) from `AvgRep212`

This is `Sub208NearAmbient.nearAmbient208` with its counting input's
second component (`MidAvgExtRep44`, per-fibre) replaced by `AvgRep212`
(weighted summed), and with the `exists_tau_sigma_of_midAvgExtRep44` +
per-prefix `hStep` segment replaced by
`sum_goodExtensions_ge_of_avgRep212` +
`exists_injective_midpoint_config_avg212`.  The first component is
exactly the `hp1_prod209` conclusion shape at the produced tuple.
Everything else (host production, density, collision threshold,
Freiman pullback) is verbatim. -/

/-- **Produced-tuple counting input with averaged representation.**
`CountingInputProd208` with `MidAvgExtRep44` replaced by `AvgRep212`:
for every produced tuple (ThresholdData + ssv87 + embedding exports,
verbatim), the level-1 bound `|S|²/(8exp(363kf)) ≤ midRepSum44 S`
(the `hp1_prod209` conclusion) and `AvgRep212 S (tau1Canon S) K`. -/
def CountingInputProd212 (kf : ℕ) : Prop :=
  ∀ (X Y : Finset ℤ) (d : ℕ),
    Sub39FinalAssembly.ThresholdData kf X Y d →
    oneThirteenthThreshold (1 / 1024) kf ≤ (X.card : ℝ) →
    ∀ (Y0 Xp : Finset ℤ),
      Y0 ⊆ Y →
      (∀ y ∈ Y0, y + y ∉ Y) →
      Xp ⊆ Y0 ∩ X →
      ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
      (∀ a ∈ Xp, a + a ∉ Y) →
      Xp.Nonempty →
      oneThirteenthThreshold (1 / 1024) kf
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
          * (Xp.card : ℝ) →
      ∀ (N : ℕ) [NeZero N] (X'' : Finset ℤ) (f : ℤ → ZMod N),
        X'' ⊆ Xp →
        ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
        IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
        4 * (2 • Xp - 2 • Xp).card < N →
        N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 →
        ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1) →
        Odd N →
        (((X''.image f).card : ℝ) ^ 2
          / (8 * Real.exp (363 * (kf : ℝ)))
          ≤ Sub44Propagation.midRepSum44 (X''.image f)) ∧
        AvgRep212 (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ)))

/-- **Near-ambient lemma from the averaged counting input.**
Hypotheses match `nearAmbient208` exactly, with `CountingInputProd212`
in place of `CountingInputProd208`: conclusion `False`.  The only
changed segment is the good-prefix extension/counting segment, which
now consumes `AvgRep212` through the summed step. -/
theorem nearAmbient212 {A : Finset ℤ} {c Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hx : 640000 ≤ Real.log (A.card : ℝ))
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale (Real.log (A.card : ℝ))
      ∧ 1 ≤ Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * (((Nat.floor
        (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ)))))
    (hCountingProd212 : CountingInputProd212
      (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))) :
    False := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  have hk2 : 2 ≤ kf := Nat.le_floor hx61.2.1
  have hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ) := hx61.1
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) := hkbig
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  obtain ⟨_t, i, Sfail, d, _htle, _htgt, _hi0, _hit, _hSsub, _hSfree, _hfail,
    _hDle, _hnearAmb, hdata, hthrX⟩ :=
    Sub203HostPrefix.exists_thresholdData203_host hApos hx hx61 hc0 hc
      hMboundReal hlt
  have hdata2 := hdata
  obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnearX, _hdiff, _hdle,
    _hrawX, _hkbigX⟩ := hdata2
  obtain ⟨Y0, Xp, hY0Y, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne,
    hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
  have havoid : ∀ y ∈ Y0 ∩ Sub203HostPrefix.stageCandidate203
        (Sub203HostPrefix.hostZ203 kf A) i Sfail,
      y + y ∉ Sub203HostPrefix.hostZ203 kf A i :=
    fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
  obtain ⟨N, X'', f, hNodd, hNgt, hNle, hX''sub, hX''card, hf⟩ :=
    exists_odd_N_and_embedding hXpne
  have hNposNat : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  haveI : NeZero N := ⟨hNposNat.ne'⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
  have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
  have hNbound : (N : ℝ)
      ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun
      (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
        = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  obtain ⟨hP1S, hAvgS⟩ := hCountingProd212
    (Sub203HostPrefix.stageCandidate203 (Sub203HostPrefix.hostZ203 kf A) i Sfail)
    (Sub203HostPrefix.hostZ203 kf A i) d hdata hthrX Y0 Xp hY0Y hY0diag
    hXpsub hXpdouble hXpdiag hXpne hthrXp N X'' f hX''sub hX''card hf
    hNgt hNle hNbound hNodd
  obtain ⟨_hNoddPkg, hSpos, _hSne, _hScardPkg, _hXposPkg, _hdoubleS,
    hdensityDd, _Apkg, _τpkg, _hAeq, _hτeq, _hτposPkg, _hAgePkg,
    _hAlePkg, _hAeqsumPkg⟩ :=
    Sub51EmbeddingPackage.embedding_package_of_Nle_real
      hXpne (Sub69MdblBound.one_le_Dd hk1) hXpdouble hNodd hNbound
      hX''sub hX''card hf
  have hDdLeMdbl : Sub69MdblBound.Dd kf ≤ Sub69MdblBound.Mdbl kf := by
    have h1 := Sub69MdblBound.one_le_Dd hk1
    have heq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [heq]
    linarith
  have hdensity : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ) :=
    sub81_density_M_of_density_D (Sub69MdblBound.one_le_Dd hk1)
      hDdLeMdbl hdensityDd
  have hKpos166 : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hKge1 : (1 : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith
  have hτge : (1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ)
        / (2 * (8 * Real.exp (363 * (kf : ℝ))))
      ≤ Sub57FinalAssembly.tau1Canon (X''.image f) :=
    le_trans ((div_le_div_iff_of_pos_right
        (mul_pos (by norm_num) hKpos166)).mpr hdensity)
      (Sub166AssemblyScale.tau1Canon_ge_of_level1_166 hSpos hKpos166 hP1S)
  have hlogN : (kf : ℝ) ^ 13 ≤ Real.log (N : ℝ) :=
    sub83_k_pow13_le_log_N_of_threshold_le_mul_card hk2 hX''sub
      hX''card hf hthrXp
  have hthresh_raw := Sub166AssemblyScale.sigma44_collision166 (k := kf) (Nnat := N)
    (M := Sub69MdblBound.Mdbl kf) (K := 8 * Real.exp (363 * (kf : ℝ)))
    (δ := 1 / (17 * (Sub69MdblBound.Mdbl kf) ^ 4))
    (τ₁ := Sub57FinalAssembly.tau1Canon (X''.image f))
    hk2 hMdbl1 hKge1 hlogMdbl le_rfl hτge hlogN hNposR
    (Sub166AssemblyScale.log_two_mul_eight_exp_le (t := (kf : ℝ)))
  have hthresh : (kf : ℝ) * (kf : ℝ) * (N : ℝ) ^ (kf - 1)
      < (∏ r ∈ Finset.range kf,
          Sub44Propagation.sigma44
            (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ))) N r)
        * (N : ℝ) ^ kf := by
    simpa [pow_two] using hthresh_raw
  classical
  have hτ1pos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hσnn : ∀ r : ℕ, r < kf →
      0 ≤ Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) N r :=
    fun r _ => Sub44Propagation.sigma44_nonneg hτ1pos.le hKpos166 r
  have hStepAvg : ∀ r : ℕ, r < kf →
      (Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) N r * (N : ℝ))
        * ((goodPrefixes (X''.image f)
            (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
          (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
            (8 * Real.exp (363 * (kf : ℝ)))) r,
          (((Finset.univ.filter
            (fun (a : ZMod N) =>
              Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
              ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f)
                  (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
                    (8 * Real.exp (363 * (kf : ℝ)))) (r + 1))).card : ℝ)) :=
    fun r _ => sum_goodExtensions_ge_of_avgRep212 hNodd hSpos hKpos166 hτ1pos hAvgS r
  obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
    exists_injective_midpoint_config_avg212
      (S := X''.image f)
      (τ := Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))))
      (σ := Sub44Propagation.sigma44 (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) N)
      (k := kf) hσnn hStepAvg hthresh
  refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
    (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
  obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
  exact ⟨c0, hc0mem, hcEq⟩

end Sub212HRepDown

end Erdos787Analytic

#print axioms Erdos787Analytic.Sub212HRepDown.mul_card_goodPrefixes_le_card_goodPrefixes_succ_avg212
#print axioms Erdos787Analytic.Sub212HRepDown.prod_mul_pow_le_card_goodPrefixes_avg212
#print axioms Erdos787Analytic.Sub212HRepDown.exists_injective_midpoint_config_avg212
#print axioms Erdos787Analytic.Sub212HRepDown.avgRep212_zero_of_tau1Canon212
#print axioms Erdos787Analytic.Sub212HRepDown.avgRep212_of_midAvgExtRep44_212
#print axioms Erdos787Analytic.Sub212HRepDown.sum_goodExtensions_ge_of_avgRep212
#print axioms Erdos787Analytic.Sub212HRepDown.unweighted_countermodel212
#print axioms Erdos787Analytic.Sub212HRepDown.prime_density_guaranteed_lt_floor212
#print axioms Erdos787Analytic.Sub212HRepDown.density_ratio_ge212
#print axioms Erdos787Analytic.Sub212HRepDown.ext_prime_density_guarantee212
#print axioms Erdos787Analytic.Sub212HRepDown.CountingInputProd212
#print axioms Erdos787Analytic.Sub212HRepDown.nearAmbient212
