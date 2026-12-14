import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub185AvgPerIndex
import Erdos787Analytic.Sub198BonferroniSigma
import Erdos787Analytic.Sub212HrepDown

/-!
# Sub213: `AvgRep212` at produced tuples — identifications, diagonal reduction,
# incidence expansion, and the constant-block sampler obstruction

Scratch only: `C:\Temp\opencode\sub213_avgrep.lean`. No edits to `proofs/`,
`verify_all.py`, `README`. No `sorry`/`native_decide`. No `lake build`.

## Verdict (summary)

`AvgRep212` at produced tuples is **not proved** here. What is proved:

1. **Fibre identification (§1).** Verbatim from `Sub38ExtensionEnergy`:
   `Ext_r(y) = S.filter (fun a => ∀ j, y j + a ∈ twoS38 S)` and
   `twoS38 S = twoMulFinset S`.  Hence at constant blocks
   `X_i = Ã_i = S`, `Ext_r(y) = fiber163` for the `r`-tuple `y`
   (`extSet38_eq_fiber163_const213`).  `goodPrefixes S τ r` is a subset of
   the constant-block `prodGoodTuples (fun _ => S) (fun _ => S)`
   (`goodPrefixes_subset_prodGoodTuples_const213`); the only difference is
   the level-wise threshold `τ(r) ≤ |Ext_r(y)|` in `goodPrefixes` (for
   `r ≥ 1`), which `prodGoodTuples` does not impose.

2. **Diagonal reduction (§2).** `midRepSum44 T ≥ |T|` (in-tree
   `Sub57FinalAssembly.card_le_midRepSum44`), so every summand of
   `AvgRep212` over a good `y` (nonempty fibre) is `≥ 1`.  Therefore the
   level-`r` inequality holds whenever `2 * tau44 τ₁ K (r+1) ≤ 1`
   (`avgRep212_level_of_two_tau_le_one213`), and in general `AvgRep212`
   is *equivalent* to the off-diagonal weighted bound `OffDiagAvg213`
   (`avgRep212_iff_offDiagAvg213`): the `|E_y|` diagonal triples contribute
   exactly `#good_r`, leaving
   `Σ_y (midRep(E_y) - |E_y|)/|E_y| ≥ (2τ(r+1) - 1) * #good_r`.
   That off-diagonal bound is the exact remaining input (verbatim in
   `OffDiagAvg213` below, at `τ₁ = tau1Canon S`, `K = 8*exp(363*kf)`).

3. **Incidence expansion (§3).** The weighted sum expands over midpoint
   triples of `S` with weights `1/|E_y|` (never drop the weights: the
   unweighted form does not imply the weighted one, Sub212 §2
   `unweighted_countermodel212`):
   `Σ_y midRep(E_y)/|E_y| = Σ_{(a,b,z)∈S³, a+b=2z} Σ_{y∈good_r, a,b,z∈E_y} 1/|E_y|`
   (`sum_midRep_div_card_eq_triple_weighted213`).  Diagonal triples
   `a=b=z` contribute `1` per good `y`; everything else is off-diagonal
   incidence, for which no bound from `hp1_prod209` (level 1, for `S`
   alone) is available in-tree.

4. **Sampler obstruction at constant blocks (§4, proved).** The
   Sub185/Sub198 route needs, at constant blocks, either
   `sigmaAudit163 ≤ v163` (`SmallSigmaLastStep185`) or the stronger
   sufficient `MonoBudget198 ≤ 1/2`.  Both fail for interval-parity sets:
   for `S = {0,1} ⊆ ZMod 5` and 3 constant blocks, the centred monomial
   over all three edges is `1` (each `J(x,y) = (-1)^{x+y}` on `S`, each
   vertex appears twice), so `MonoBudget198` is false
   (`not_monoBudget198_const_z5_213`, sum `≥ 1 > 1/2`), and already one
   edge gives `sigmaAudit163 ≥ 1 > v163 3 = 1/12`
   (`v163_lt_sigmaAudit163_const_z5_213`).  The same parity computation
   works for *every* even-length interval `S = [0,L) ⊆ ZMod N`, `N > 2L`
   odd (`x+y ∈ 2S ↔ x,y` same parity, `β = 1/2`, `J(x,y)=ε_xε_y`): the
   triangle monomial is `1`, so `MonoBudget198 ≥ 1` and
   `sigmaAudit163² ≥ C(m,2)` for `m` blocks, at arbitrary density
   `L/N`.  Hence no density floor rescues the sampler discharge at
   constant blocks; `avgLastStep198_of_monoBudget` (Sub198) cannot be
   fed at constant blocks.  (This obstructs the *route*, not
   `AvgLastStep185` itself, which may still hold for these families.)

5. **Provenance of `hRep166`.** Grep of the tree: `hRep166` was never
   derived from the sampler.  In `Sub166AssemblyScale` it is a ∀-tuple
   hypothesis; `Sub181HtHrep` proves it only in stage-or-small form
   (`hRep166_stage181`, hypothesis `ExtStageOrSmall181`), conditional on
   the missing reconciliation `StageProdExp181`, which the `ssv87` /
   embedding exports do not supply (Sub181 header).  The sampler
   `AvgPerIndex180` feeds only the Gram count for `prodGoodTuples`
   (`gram_of_avgPerIndex180` in Sub180), whose conclusion `Σ|Ext(y)|`
   over `prodGoodTuples` is in any case the wrong (unweighted,
   threshold-free) quantity for `AvgRep212`.

## Exact remaining input

`OffDiagAvg213 S (tau1Canon S) (8 * exp (363 * kf))` at produced tuples
`S = X''.image f` (verbatim in §2), equivalently `AvgRep212 S (tau1Canon S) K`
itself by §2's iff.  By §3 it is the weighted off-diagonal triple-incidence
bound; by §4 it cannot be obtained from `MonoBudget198` / `sigmaAudit163 ≤ v163`
at constant blocks, and by Sub212 §2 it cannot be obtained from the unweighted
`Σ|E_y|²/K ≤ Σ midRep(E_y)` either.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub212HRepDown
open scoped Pointwise
open Classical

namespace Erdos787Analytic
namespace Sub213AvgRep

set_option maxRecDepth 8192

/-! ## §1. Fibre identifications at constant blocks -/

/-- `twoS38 S` (Sub38 spelling) is `twoMulFinset S` (Sub91 spelling):
both are `S.image (fun z => z + z)`. -/
theorem twoS38_eq_twoMulFinset213 {N : ℕ} (S : Finset (ZMod N)) :
    Sub38ExtensionEnergy.twoS38 S = Sub91SamplerGlue.twoMulFinset S :=
  rfl

/-- **Ext fibres are sampler fibres at constant blocks.** For
`X = Ã = fun _ => S` over `Fin (r+1)`, `fiber163 X Ã r (r < r+1) y`
equals `extSet38 S r y`: both are
`S.filter (fun a => ∀ j, y j + a ∈ 2S)`. -/
theorem extSet38_eq_fiber163_const213 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (y : Fin r → ZMod N) :
    Sub38ExtensionEnergy.extSet38 S r y =
      Sub163GramDichotomy.fiber163 (fun _ => S) (fun _ => S) r
        (Nat.lt_succ_self r) y := by
  unfold Sub163GramDichotomy.fiber163
  rw [Sub38ExtensionEnergy.extSet38_eq_filter, twoS38_eq_twoMulFinset213]

/-- Membership form: `a ∈ Ext_r(y) ↔ a ∈ S ∧ ∀ j < r, y j + a ∈ 2S`
(restated from `extSet38_eq_filter` for the constant-block reading). -/
theorem mem_extSet38_const213 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {r : ℕ} {y : Fin r → ZMod N} {a : ZMod N} :
    a ∈ Sub38ExtensionEnergy.extSet38 S r y ↔
      a ∈ S ∧ ∀ j : Fin r, y j + a ∈ Sub91SamplerGlue.twoMulFinset S := by
  rw [extSet38_eq_fiber163_const213]
  simp [Sub163GramDichotomy.fiber163]

/-- **Good prefixes sit inside constant-block good tuples.** Every
`y ∈ goodPrefixes S τ r` lies in
`prodGoodTuples (fun _ => S) (fun _ => S)`: coordinates in `S` and
pairwise sums in `2S`.  The extra `goodPrefixes` condition is exactly
the threshold `τ(r) ≤ |Ext_r(y)|` for `r ≥ 1`. -/
theorem goodPrefixes_subset_prodGoodTuples_const213 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ : ℕ → ℝ) (r : ℕ) :
    goodPrefixes S τ r ⊆
      Sub91SamplerGlue.prodGoodTuples (fun _ => S) (fun _ => S) := by
  intro y hy
  have hgood := goodPrefixes_subset_goodTuples S τ r hy
  obtain ⟨hyS, hyPair⟩ := Sub31ZModConfig.mem_goodTuples_midpointGoodPred hgood
  rw [Sub91SamplerGlue.mem_prodGoodTuples]
  refine ⟨fun i => hyS i, fun i j hij => ?_⟩
  obtain ⟨z, hzS, hz⟩ := hyPair i j hij
  exact ⟨z, hzS, hz⟩

/-! ## §2. Diagonal reduction: `AvgRep212` ⇔ off-diagonal weighted bound -/

/-- **Off-diagonal weighted bound (`OffDiagAvg213`), the exact remaining
input.** At every level `r`:
`(2 * tau44 τ₁ K (r+1) - 1) * #good_r
  ≤ Σ_{y ∈ good_r} (midRepSum44 (Ext_r y) - |Ext_r y|) / |Ext_r y|`.
For produced tuples read `S = X''.image f`, `τ₁ = tau1Canon S`,
`K = 8 * Real.exp (363 * kf)`. -/
def OffDiagAvg213 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) : Prop :=
  ∀ r : ℕ,
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1) - 1)
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          (Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            - ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)

/-- Each weighted summand over a good prefix is at least `1`
(the diagonal triples `a = b = z` in `midRepSum44`). -/
theorem one_le_midRep_div_card_of_good213 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K)
    {r : ℕ} {y : Fin r → ZMod N}
    (hy : y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r) :
    (1 : ℝ) ≤ Sub44Propagation.midRepSum44
          (Sub38ExtensionEnergy.extSet38 S r y)
        / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  have hEposNat :=
    Sub59MidAvgExt.card_extSet38_pos_of_mem_goodPrefixes_tau44
      hSpos hτ₁pos hK hy
  have hEpos : (0 : ℝ)
      < ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    exact_mod_cast hEposNat
  rw [one_le_div hEpos]
  exact Sub57FinalAssembly.card_le_midRepSum44

/-- **Levels with `2τ(r+1) ≤ 1` are free** (diagonal only).  In
particular `AvgRep212` at level `r` needs off-diagonal input only when
`2 * tau44 τ₁ K (r+1) > 1`. -/
theorem avgRep212_level_of_two_tau_le_one213 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) (r : ℕ)
    (hτ : 2 * Sub44Propagation.tau44 τ₁ K (r + 1) ≤ 1) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  have hterm : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
      (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ)
        ≤ Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
    intro y hy
    exact le_trans hτ
      (one_le_midRep_div_card_of_good213 hSpos hτ₁pos hK hy)
  have hconst : (∑ _y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        (2 * Sub44Propagation.tau44 τ₁ K (r + 1) : ℝ))
      = (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hconst]
  exact Finset.sum_le_sum hterm

/-- **Equivalence:** under fibre positivity on good prefixes,
`AvgRep212 S τ₁ K` holds iff `[OffDiagAvg213]` holds.  Proof: on good
`y`, `midRep(E)/|E| = 1 + (midRep(E) - |E|)/|E|`, and summing gives
`#good_r` from the diagonal.  Level `0` is included (both sides are the
same inequality after the definition of `tau1Canon`, cf. Sub212). -/
theorem avgRep212_iff_offDiagAvg213 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) :
    Sub212HRepDown.AvgRep212 S τ₁ K ↔ OffDiagAvg213 S τ₁ K := by
  constructor
  · intro hAvg r
    -- termwise split, summed
    have hsplit : ∀ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
        Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          = 1 + (Sub44Propagation.midRepSum44
                (Sub38ExtensionEnergy.extSet38 S r y)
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
            Sub44Propagation.midRepSum44
                (Sub38ExtensionEnergy.extSet38 S r y)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
          = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            + ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                (Sub44Propagation.midRepSum44
                    (Sub38ExtensionEnergy.extSet38 S r y)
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
        Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
          = 1 + (Sub44Propagation.midRepSum44
                (Sub38ExtensionEnergy.extSet38 S r y)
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
            Sub44Propagation.midRepSum44
                (Sub38ExtensionEnergy.extSet38 S r y)
              / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
          = ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
            + ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
                (Sub44Propagation.midRepSum44
                    (Sub38ExtensionEnergy.extSet38 S r y)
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

/-! ## §3. Incidence expansion of the weighted sum -/

/-- Per-fibre expansion: `midRepSum44 E` as an indicator triple sum. -/
theorem midRepSum44_eq_sum_ind213 {N : ℕ} [NeZero N] (E : Finset (ZMod N)) :
    Sub44Propagation.midRepSum44 E =
      ∑ z ∈ E, ∑ a ∈ E, ∑ b ∈ E,
        (if a + b = z + z then (1 : ℝ) else 0) := by
  classical
  unfold Sub44Propagation.midRepSum44 Sub44Propagation.rep44
  apply Finset.sum_congr rfl
  intro z _
  have hcast : ((((E ×ˢ E).filter (fun p => p.1 + p.2 = z + z)).card : ℕ) : ℝ)
      = ∑ p ∈ E ×ˢ E, (if p.1 + p.2 = z + z then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcast, Finset.sum_product]

/-- **Weighted incidence expansion.** For any threshold sequence `τ`,
`Σ_{y∈good_r} midRep(E_y)/|E_y|` equals the sum over midpoint triples
`(a,b,z) ∈ S³`, `a+b=2z`, of the weighted count
`Σ_{y∈good_r, a,b,z∈E_y} 1/|E_y|`.  The weights `1/|E_y|` are essential
(Sub212 §2). -/
theorem sum_midRep_div_card_eq_triple_weighted213 {N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) (τ : ℕ → ℝ) (r : ℕ) :
    (∑ y ∈ goodPrefixes S τ r,
        Sub44Propagation.midRepSum44
            (Sub38ExtensionEnergy.extSet38 S r y)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))
      = ∑ a ∈ S, ∑ b ∈ S, ∑ z ∈ S,
          (if a + b = z + z then
            ∑ y ∈ (goodPrefixes S τ r).filter
                  (fun y => a ∈ Sub38ExtensionEnergy.extSet38 S r y
                    ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                    ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y),
              (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
           else 0) := by
  classical
  -- Step 1: expand each fibre sum over S with membership indicators,
  -- and divide by |E_y|.
  have hexp : ∀ y : Fin r → ZMod N,
      Sub44Propagation.midRepSum44
            (Sub38ExtensionEnergy.extSet38 S r y)
          / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ)
        = ∑ z ∈ S, ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
    intro y
    set E := Sub38ExtensionEnergy.extSet38 S r y with hEdef
    have hsub : E ⊆ S := Sub38ExtensionEnergy.extSet38_subset S r y
    have hmem : ∀ x ∈ S, x ∈ E ↔ x ∈ E := fun x _ => Iff.rfl
    rw [midRepSum44_eq_sum_ind213]
    rw [div_eq_inv_mul]
    rw [Finset.mul_sum]
    -- extend the three E-sums to S-sums with indicators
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
    rw [hext (fun z => (((E.card : ℝ))⁻¹) *
      ∑ a ∈ E, ∑ b ∈ E, (if a + b = z + z then (1 : ℝ) else 0))]
    apply Finset.sum_congr rfl
    intro z hzS
    by_cases hzE : z ∈ E
    · rw [if_pos hzE, Finset.mul_sum]
      rw [hext (fun a => (((E.card : ℝ))⁻¹) *
        ∑ b ∈ E, (if a + b = z + z then (1 : ℝ) else 0))]
      apply Finset.sum_congr rfl
      intro a haS
      by_cases haE : a ∈ E
      · rw [if_pos haE, Finset.mul_sum]
        rw [hext (fun b => (((E.card : ℝ))⁻¹) *
          (if a + b = z + z then (1 : ℝ) else 0))]
        apply Finset.sum_congr rfl
        intro b hbS
        by_cases hbE : b ∈ E <;> by_cases heq : a + b = z + z <;>
          simp [haE, hbE, hzE, heq]
      · rw [if_neg haE]
        symm
        apply Finset.sum_eq_zero
        intro b _
        simp [haE]
    · rw [if_neg hzE]
      symm
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      simp [hzE]
  rw [Finset.sum_congr rfl (fun y _ => hexp y)]
  -- Step 2: swap the order of summation (y,z,a,b) -> (a,b,z,y).
  have hswap : (∑ y ∈ goodPrefixes S τ r, ∑ z ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
              ∧ a + b = z + z)
         then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
         else 0))
      = ∑ a ∈ S, ∑ b ∈ S, ∑ z ∈ S,
          ∑ y ∈ goodPrefixes S τ r,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
    -- four-fold swap by repeated Finset.sum_comm
    calc (∑ y ∈ goodPrefixes S τ r, ∑ z ∈ S, ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0))
        = ∑ z ∈ S, ∑ y ∈ goodPrefixes S τ r, ∑ a ∈ S, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := Finset.sum_comm
      _ = ∑ z ∈ S, ∑ a ∈ S, ∑ y ∈ goodPrefixes S τ r, ∑ b ∈ S,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
          apply Finset.sum_congr rfl
          intro z _
          exact Finset.sum_comm
      _ = ∑ z ∈ S, ∑ a ∈ S, ∑ b ∈ S, ∑ y ∈ goodPrefixes S τ r,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
      _ = ∑ a ∈ S, ∑ z ∈ S, ∑ b ∈ S, ∑ y ∈ goodPrefixes S τ r,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := Finset.sum_comm
      _ = ∑ a ∈ S, ∑ b ∈ S, ∑ z ∈ S, ∑ y ∈ goodPrefixes S τ r,
            (if (a ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y
                  ∧ a + b = z + z)
             then (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
             else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  rw [hswap]
  -- Step 3: inner y-sum is the filtered weighted count, split on a+b=2z.
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h4 : a + b = z + z
  · rw [if_pos h4]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : (a ∈ Sub38ExtensionEnergy.extSet38 S r y
        ∧ b ∈ Sub38ExtensionEnergy.extSet38 S r y
        ∧ z ∈ Sub38ExtensionEnergy.extSet38 S r y)
    · rw [if_pos ⟨hy.1, hy.2.1, hy.2.2, h4⟩]
      simp [hy]
    · rw [if_neg (fun h => hy ⟨h.1, h.2.1, h.2.2.1⟩)]
      simp [hy]
  · rw [if_neg h4]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => h4 h.2.2.2)]

/-! ## §4. Constant-block sampler obstruction: `ZMod 5`, `S = {0,1}` -/

/-- The constant family `X_i = Ã_i = S`, `S = {0,1} ⊆ ZMod 5`, 3 blocks. -/
def constZ5X213 : Fin 3 → Finset (ZMod 5) := fun _ => {0, 1}

theorem constZ5_apply213 (i : Fin 3) :
    constZ5X213 i = ({0, 1} : Finset (ZMod 5)) := rfl

/-- Pair density at constant blocks over `ZMod 5` is `1/2`. -/
theorem pairDensity_constZ5_213 (i j : Fin 3) :
    Sub99SamplerProduct.pairDensity constZ5X213 constZ5X213 i j = 1 / 2 := by
  have hcard : (({0, 1} : Finset (ZMod 5)) ×ˢ ({0, 1} : Finset (ZMod 5))).filter
        (fun p => p.1 + p.2 ∈ Sub91SamplerGlue.twoMulFinset ({0, 1} : Finset (ZMod 5))) =
      {(0, 0), (1, 1)} := by decide
  unfold Sub99SamplerProduct.pairDensity constZ5X213
  rw [hcard]
  have hc1 : ({(0, 0), (1, 1)} : Finset (ZMod 5 × ZMod 5)).card = 2 := by decide
  have hc2 : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  rw [hc1, hc2]
  norm_num

/-- Centred kernel at the `ZMod 5` constant family:
`J(x,y) = 1` if `x = y`, `-1` otherwise, for `x,y ∈ {0,1}`. -/
theorem J163_constZ5_213 (p : CollisionPair 3)
    {x y : ZMod 5} (hx : x ∈ ({0, 1} : Finset (ZMod 5)))
    (hy : y ∈ ({0, 1} : Finset (ZMod 5))) :
    Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p x y =
      (if x = y then (1 : ℝ) else -1) := by
  have hβ : Sub99SamplerProduct.pairDensity constZ5X213 constZ5X213 p.i p.j = 1 / 2 :=
    pairDensity_constZ5_213 p.i p.j
  have hβne : ¬ Sub99SamplerProduct.pairDensity constZ5X213 constZ5X213 p.i p.j = 0 := by
    rw [hβ]; norm_num
  have hx01 : x = 0 ∨ x = 1 := by simpa using hx
  have hy01 : y = 0 ∨ y = 1 := by simpa using hy
  rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
  · have hm : (0 : ZMod 5) + 0 ∈
        Sub91SamplerGlue.twoMulFinset (constZ5X213 p.j) := by
      rw [constZ5_apply213]; decide
    unfold Sub163GramDichotomy.J163
    rw [ite_eq_right hβne, ite_eq_left hm, hβ, if_pos rfl]
    norm_num
  · have hm : ¬ ((0 : ZMod 5) + 1 ∈
        Sub91SamplerGlue.twoMulFinset (constZ5X213 p.j)) := by
      rw [constZ5_apply213]; decide
    unfold Sub163GramDichotomy.J163
    rw [ite_eq_right hβne, ite_eq_right hm, hβ,
      if_neg (by decide : ¬ ((0 : ZMod 5) = 1))]
    norm_num
  · have hm : ¬ ((1 : ZMod 5) + 0 ∈
        Sub91SamplerGlue.twoMulFinset (constZ5X213 p.j)) := by
      rw [constZ5_apply213]; decide
    unfold Sub163GramDichotomy.J163
    rw [ite_eq_right hβne, ite_eq_right hm, hβ,
      if_neg (by decide : ¬ ((1 : ZMod 5) = 0))]
    norm_num
  · have hm : (1 : ZMod 5) + 1 ∈
        Sub91SamplerGlue.twoMulFinset (constZ5X213 p.j) := by
      rw [constZ5_apply213]; decide
    unfold Sub163GramDichotomy.J163
    rw [ite_eq_right hβne, ite_eq_left hm, hβ, if_pos rfl]
    norm_num

/-- The three collision pairs on `Fin 3` exhaust `CollisionPair 3`. -/
theorem univ_collisionPair3_eq213 :
    (Finset.univ : Finset (CollisionPair 3)) =
      {⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩} := by
  decide

/-- Product over all three edges is `1`: each vertex sign appears twice. -/
theorem prod_J163_constZ5_213 (t : Fin 3 → ZMod 5)
    (ht : ∀ i, t i ∈ ({0, 1} : Finset (ZMod 5))) :
    (∏ p : CollisionPair 3,
        Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p (t p.i) (t p.j)) = 1 := by
  have hprod : (∏ p : CollisionPair 3,
        Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p (t p.i) (t p.j))
      = Sub163GramDichotomy.J163 constZ5X213 constZ5X213 ⟨0, 1, by decide⟩ (t 0) (t 1)
        * Sub163GramDichotomy.J163 constZ5X213 constZ5X213 ⟨0, 2, by decide⟩ (t 0) (t 2)
        * Sub163GramDichotomy.J163 constZ5X213 constZ5X213 ⟨1, 2, by decide⟩ (t 1) (t 2) := by
    rw [univ_collisionPair3_eq213]
    simp [Finset.prod_insert, mul_assoc]
  rw [hprod, J163_constZ5_213 ⟨0, 1, by decide⟩ (ht 0) (ht 1),
    J163_constZ5_213 ⟨0, 2, by decide⟩ (ht 0) (ht 2),
    J163_constZ5_213 ⟨1, 2, by decide⟩ (ht 1) (ht 2)]
  have h01 : ¬ ((0 : ZMod 5) = 1) := by decide
  have h10 : ¬ ((1 : ZMod 5) = 0) := by decide
  have h0 : t 0 = 0 ∨ t 0 = 1 := by simpa using ht 0
  have h1 : t 1 = 0 ∨ t 1 = 1 := by simpa using ht 1
  have h2 : t 2 = 0 ∨ t 2 = 1 := by simpa using ht 2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h0, h1, h2] <;> simp [h01, h10]

/-- The full-edge centred monomial at the `ZMod 5` constant family is `1`. -/
theorem mono198_univ_constZ5_213 :
    Sub198BonferroniSigma.mono198 constZ5X213 constZ5X213 Finset.univ = 1 := by
  unfold Sub198BonferroniSigma.mono198
  have hterm : ∀ t ∈ Fintype.piFinset constZ5X213,
      (∏ p ∈ (Finset.univ : Finset (CollisionPair 3)),
        Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p (t p.i) (t p.j)) = 1 := by
    intro t ht
    have hmem : ∀ i, t i ∈ ({0, 1} : Finset (ZMod 5)) := by
      intro i
      have := Fintype.mem_piFinset.mp ht i
      exact this
    exact prod_J163_constZ5_213 t hmem
  rw [Finset.sum_congr rfl hterm]
  have hc2 : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  have hcardpi : (Fintype.piFinset constZ5X213).card = 8 := by
    rw [Fintype.card_piFinset]
    simp [constZ5X213, hc2]
  have hcardS : ∀ i : Fin 3, ((constZ5X213 i).card : ℝ) = 2 := by
    intro i
    have hci : (constZ5X213 i).card = 2 := by
      rw [constZ5_apply213]; decide
    rw [hci]
    norm_num
  have hprodcard : (∏ i : Fin 3, ((constZ5X213 i).card : ℝ)) = 8 := by
    simp [hcardS]
    norm_num
  rw [Finset.sum_const, hcardpi, hprodcard]
  norm_num

/-- **Obstruction:** `MonoBudget198` is false at constant blocks over
`ZMod 5` (`S = {0,1}`): the full-edge monomial alone contributes `1`. -/
theorem not_monoBudget198_constZ5_213 :
    ¬ Sub198BonferroniSigma.MonoBudget198 constZ5X213 constZ5X213 := by
  intro h
  unfold Sub198BonferroniSigma.MonoBudget198 at h
  have hmem : (Finset.univ : Finset (CollisionPair 3)) ∈
      Finset.univ.powerset.filter (fun S => S ≠ ∅) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro hcontra
    have hmem2 : (⟨0, 1, by decide⟩ : CollisionPair 3) ∈
        (Finset.univ : Finset (CollisionPair 3)) := Finset.mem_univ _
    rw [hcontra] at hmem2
    simp at hmem2
  have hsingle := Finset.single_le_sum
    (f := fun S => |Sub198BonferroniSigma.mono198 constZ5X213 constZ5X213 S|)
    (fun S _ => abs_nonneg _) hmem
  rw [mono198_univ_constZ5_213] at hsingle
  simp only [abs_one] at hsingle
  linarith

/-- Sign character on `{0,1} ⊆ ZMod 5`: `ε(x) = (-1)^x`. -/
def epsZ5_213 (x : ZMod 5) : ℝ := if x = 0 then 1 else -1

theorem epsZ5_sq213 {x : ZMod 5} (hx : x ∈ ({0, 1} : Finset (ZMod 5))) :
    (epsZ5_213 x) ^ 2 = 1 := by
  have hx01 : x = 0 ∨ x = 1 := by simpa using hx
  rcases hx01 with rfl | rfl <;> simp [epsZ5_213]

/-- `J(x,y) = ε(x)ε(y)` on `{0,1}` at the constant family. -/
theorem J163_eq_eps_mul213 (p : CollisionPair 3)
    {x y : ZMod 5} (hx : x ∈ ({0, 1} : Finset (ZMod 5)))
    (hy : y ∈ ({0, 1} : Finset (ZMod 5))) :
    Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p x y =
      epsZ5_213 x * epsZ5_213 y := by
  rw [J163_constZ5_213 p hx hy]
  have h01 : ¬ ((0 : ZMod 5) = 1) := by decide
  have h10 : ¬ ((1 : ZMod 5) = 0) := by decide
  have hx01 : x = 0 ∨ x = 1 := by simpa using hx
  have hy01 : y = 0 ∨ y = 1 := by simpa using hy
  rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl <;>
    simp [epsZ5_213, h01, h10]

/-- Gram kernel at constant blocks: `K_p(x,x')² = 1` for `x,x' ∈ {0,1}`
(since `K_p(x,x') = ε(x)ε(x')`). -/
theorem K163_sq_constZ5_213 (p : CollisionPair 3)
    {x x' : ZMod 5} (hx : x ∈ ({0, 1} : Finset (ZMod 5)))
    (hx' : x' ∈ ({0, 1} : Finset (ZMod 5))) :
    (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 p x x') ^ 2 = 1 := by
  have hK : Sub163GramDichotomy.K163 constZ5X213 constZ5X213 p x x' =
      epsZ5_213 x * epsZ5_213 x' := by
    unfold Sub163GramDichotomy.K163
    have hsum : (∑ y ∈ constZ5X213 p.j,
          Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p x y
            * Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p x' y)
        = (epsZ5_213 x * epsZ5_213 x') * 2 := by
      have hterm : ∀ y ∈ constZ5X213 p.j,
          Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p x y
              * Sub163GramDichotomy.J163 constZ5X213 constZ5X213 p x' y
            = (epsZ5_213 x * epsZ5_213 x') * (epsZ5_213 y) ^ 2 := by
        intro y hy
        have hy01 : y ∈ ({0, 1} : Finset (ZMod 5)) := hy
        rw [J163_eq_eps_mul213 p hx hy01, J163_eq_eps_mul213 p hx' hy01]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum2 : (∑ y ∈ constZ5X213 p.j, (epsZ5_213 y) ^ 2) = 2 := by
        have h1 : ∀ y ∈ constZ5X213 p.j, (epsZ5_213 y) ^ 2 = 1 := by
          intro y hy
          exact epsZ5_sq213 hy
        rw [Finset.sum_congr rfl h1]
        have hc2 : (constZ5X213 p.j).card = 2 := by
          rw [constZ5_apply213]; decide
        rw [Finset.sum_const, hc2]
        norm_num
      rw [hsum2]
    rw [hsum]
    have hcard : ((constZ5X213 p.j).card : ℝ) = 2 := by
      have hc2 : (constZ5X213 p.j).card = 2 := by
        rw [constZ5_apply213]; decide
      rw [hc2]
      norm_num
    rw [hcard]
    field_simp
  rw [hK, mul_pow, epsZ5_sq213 hx, epsZ5_sq213 hx']
  norm_num

theorem v163_three213 : Sub163GramDichotomy.v163 3 = 1 / 12 := by
  unfold Sub163GramDichotomy.v163
  norm_num

/-- **Obstruction:** `sigmaAudit163 ≥ 1 > v163 3` at the `ZMod 5`
constant family (a single edge already contributes `1` to `σ²`). -/
theorem v163_lt_sigmaAudit163_constZ5_213 :
    Sub163GramDichotomy.v163 3 <
      Sub163GramDichotomy.sigmaAudit163 constZ5X213 constZ5X213 := by
  set p : CollisionPair 3 := ⟨0, 1, by decide⟩ with hpdef
  have hXpi : constZ5X213 p.i = ({0, 1} : Finset (ZMod 5)) := rfl
  have hXi_card : (constZ5X213 p.i).card = 2 := by decide
  have hterm : (∑ x ∈ constZ5X213 p.i, ∑ x' ∈ constZ5X213 p.i,
        (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 p x x') ^ 2) /
      (((constZ5X213 p.i).card : ℝ) * ((constZ5X213 p.i).card : ℝ)) = 1 := by
    have hsum : (∑ x ∈ constZ5X213 p.i, ∑ x' ∈ constZ5X213 p.i,
          (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 p x x') ^ 2) = 4 := by
      have h1 : ∀ x ∈ constZ5X213 p.i, ∀ x' ∈ constZ5X213 p.i,
          (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 p x x') ^ 2 = 1 := by
        intro x hx x' hx'
        exact K163_sq_constZ5_213 p hx hx'
      rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (h1 x hx))]
      simp [hXi_card]
      norm_num
    rw [hsum, hXi_card]
    norm_num
  have htermnn : ∀ q : CollisionPair 3,
      0 ≤ (∑ x ∈ constZ5X213 q.i, ∑ x' ∈ constZ5X213 q.i,
          (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 q x x') ^ 2) /
        (((constZ5X213 q.i).card : ℝ) * ((constZ5X213 q.i).card : ℝ)) := by
    intro q
    apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => sq_nonneg _
  have hσsq : (1 : ℝ) ≤
      (Sub163GramDichotomy.sigmaAudit163 constZ5X213 constZ5X213) ^ 2 := by
    have hsumge : (∑ x ∈ constZ5X213 p.i, ∑ x' ∈ constZ5X213 p.i,
          (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 p x x') ^ 2) /
        (((constZ5X213 p.i).card : ℝ) * ((constZ5X213 p.i).card : ℝ)) ≤
        ∑ q : CollisionPair 3, (∑ x ∈ constZ5X213 q.i, ∑ x' ∈ constZ5X213 q.i,
          (Sub163GramDichotomy.K163 constZ5X213 constZ5X213 q x x') ^ 2) /
        (((constZ5X213 q.i).card : ℝ) * ((constZ5X213 q.i).card : ℝ)) :=
      Finset.single_le_sum (fun q _ => htermnn q) (Finset.mem_univ p)
    rw [hterm] at hsumge
    unfold Sub163GramDichotomy.sigmaAudit163
    rw [Real.sq_sqrt (Finset.sum_nonneg fun q _ => htermnn q)]
    exact hsumge
  rw [v163_three213]
  by_contra hnot
  push Not at hnot
  have hσnn := Sub163GramDichotomy.sigmaAudit163_nonneg constZ5X213 constZ5X213
  have hsqle : (Sub163GramDichotomy.sigmaAudit163 constZ5X213 constZ5X213) ^ 2
      ≤ (1 / 12 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hσnn hnot 2
  norm_num at hsqle
  linarith

/-- Combined sampler-hypothesis obstruction at constant blocks:
neither `MonoBudget198` nor `sigmaAudit163 ≤ v163` is available. -/
theorem constZ5_sampler_hyps_false213 :
    ¬ Sub198BonferroniSigma.MonoBudget198 constZ5X213 constZ5X213 ∧
    ¬ (Sub163GramDichotomy.sigmaAudit163 constZ5X213 constZ5X213 ≤
        Sub163GramDichotomy.v163 3) :=
  ⟨not_monoBudget198_constZ5_213,
    not_le_of_gt v163_lt_sigmaAudit163_constZ5_213⟩

/-- Specialisation to the canonical threshold: at produced tuples
`S = X''.image f`, `OffDiagAvg213 S (tau1Canon S) K` (with `0 < K`)
implies `AvgRep212 S (tau1Canon S) K`, and conversely.  This is the
exact remaining input in the `CountingInputProd212` shape. -/
theorem avgRep212_iff_offDiagAvg213_at_tau1Canon213 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {K : ℝ}
    (hSpos : 0 < S.card) (hK : 0 < K) :
    Sub212HRepDown.AvgRep212 S (Sub57FinalAssembly.tau1Canon S) K ↔
      OffDiagAvg213 S (Sub57FinalAssembly.tau1Canon S) K :=
  avgRep212_iff_offDiagAvg213 hSpos
    (Sub57FinalAssembly.tau1Canon_pos hSpos) hK

/-- Closed form `tau44 τ₁ K (r+1) = τ₁ / (2K)^r`. -/
theorem tau44_succ_eq213 (τ₁ K : ℝ) (r : ℕ) :
    Sub44Propagation.tau44 τ₁ K (r + 1) = τ₁ / (2 * K) ^ r := by
  simp [Sub44Propagation.tau44]

/-- Diagonal-only levels in closed form: if `τ₁ ≤ (2K)^r / 2`
(equivalently `2 * tau44 τ₁ K (r+1) ≤ 1` when `(2K)^r > 0`), level `r`
of `AvgRep212` holds with no off-diagonal input. -/
theorem avgRep212_level_of_tau1_le213 {N : ℕ} [NeZero N]
    {S : Finset (ZMod N)} {τ₁ K : ℝ}
    (hSpos : 0 < S.card) (hτ₁pos : 0 < τ₁) (hK : 0 < K) (r : ℕ)
    (hτ : τ₁ ≤ (2 * K) ^ r / 2) :
    (2 * Sub44Propagation.tau44 τ₁ K (r + 1))
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          Sub44Propagation.midRepSum44
              (Sub38ExtensionEnergy.extSet38 S r y)
            / ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
  apply avgRep212_level_of_two_tau_le_one213 hSpos hτ₁pos hK r
  rw [tau44_succ_eq213]
  have hpow : (0 : ℝ) < (2 * K) ^ r := pow_pos (mul_pos (by norm_num) hK) r
  rw [← mul_div_assoc, div_le_iff₀ hpow]
  linarith

end Sub213AvgRep
end Erdos787Analytic

#print axioms Erdos787Analytic.Sub213AvgRep.twoS38_eq_twoMulFinset213
#print axioms Erdos787Analytic.Sub213AvgRep.extSet38_eq_fiber163_const213
#print axioms Erdos787Analytic.Sub213AvgRep.mem_extSet38_const213
#print axioms Erdos787Analytic.Sub213AvgRep.goodPrefixes_subset_prodGoodTuples_const213
#print axioms Erdos787Analytic.Sub213AvgRep.one_le_midRep_div_card_of_good213
#print axioms Erdos787Analytic.Sub213AvgRep.avgRep212_level_of_two_tau_le_one213
#print axioms Erdos787Analytic.Sub213AvgRep.avgRep212_iff_offDiagAvg213
#print axioms Erdos787Analytic.Sub213AvgRep.midRepSum44_eq_sum_ind213
#print axioms Erdos787Analytic.Sub213AvgRep.sum_midRep_div_card_eq_triple_weighted213
#print axioms Erdos787Analytic.Sub213AvgRep.pairDensity_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.J163_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.univ_collisionPair3_eq213
#print axioms Erdos787Analytic.Sub213AvgRep.prod_J163_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.mono198_univ_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.not_monoBudget198_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.J163_eq_eps_mul213
#print axioms Erdos787Analytic.Sub213AvgRep.K163_sq_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.v163_lt_sigmaAudit163_constZ5_213
#print axioms Erdos787Analytic.Sub213AvgRep.constZ5_sampler_hyps_false213
#print axioms Erdos787Analytic.Sub213AvgRep.avgRep212_iff_offDiagAvg213_at_tau1Canon213
#print axioms Erdos787Analytic.Sub213AvgRep.tau44_succ_eq213
#print axioms Erdos787Analytic.Sub213AvgRep.avgRep212_level_of_tau1_le213
