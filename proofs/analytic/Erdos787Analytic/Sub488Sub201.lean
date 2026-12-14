import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub401Endpoint
import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub201FinalG
import Erdos787Analytic.Sub203HostPrefix

/-!
# Sub483: trace of `Sub201FinalG.final_lower_bound201` and the arbitrary-host skeleton

Scratch only. No edits under `proofs/`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub483_sub201.lean`
from `proofs\analytic` (retry once on olean-sharing errors).

## Findings (details in the companion `.md`)

* `Sub201FinalG.final_lower_bound201` is a thin wrapper: it consumes only
  `Sub200Close.scaled_transfer_closed200` at `x = Real.log n`
  (`Sub201FinalG.lean:118-137`). No `hp1`, no KM, no `WeightedAt`, no greedy
  lemma is consumed *in Sub201 itself*.
* The chain is `Sub201 → Sub200Close.scaled_transfer_closed200 →
  Sub195Compose.scaled_transfer_produced195 → Sub184StageProd.final_conditional_produced184_exp`,
  whose only counting inputs are `hP1prod184` (level-0 / `hp1` shape) and
  `hRepprod184` (`MidAvgExtRep44`, all levels) at `ProducedTuple184` tuples.
  Both are discharged in Sub194 by vacuity: `ProducedTuple184` is inconsistent
  (`false_of_produced194`). The inconsistency proof uses the interval host
  essentially (`a + a ∈ Icc 1 ⌊exp x⌋₊` + upward closure of the prefix family),
  so it does not transfer to arbitrary positive hosts via Sub203.
* For arbitrary hosts the exact remaining counting input in the Sub233/Sub366
  assembly is `CountingInputProd233 kf = hp1 (level 0) ∧ AvgPairWeak231
  (levels 1 ≤ r < kf)` at produced tuples. Level 0 is now unconditional
  (Sub412's `KMInput230le265` + Sub366 `hp1_restricted` + budget); levels
  `r ≥ 1` are exactly `WeightedAt kf` (Sub366) `= ∀ kf, WeightedFibreBound233`
  (Sub233) `= AvgPairWeak231` at produced tuples (Sub231/Sub370).
  `FibreUniformInt255` (Sub255) is a strictly stronger per-fibre sufficient
  condition for the same conclusion, not a weaker one.
* Caveat: the literal `KMInput233`/`KMInput230` of Sub233/Sub230 is false for
  every `C` (Sub302 `not_kmInput230265`); the usable unconditional KM is the
  restricted `KMInput230le265` (`T.card ≤ M`) proved by Sub412. The skeleton
  below therefore routes KM through Sub366/Sub401, not through Sub233's
  literal `KMInput233`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub488Sub201

set_option maxRecDepth 8192

/-! ## §1. Sub201's exact counting input, quoted, and its vacuous discharge -/

/-- **Sub201's exact counting input** (`CountingInput201483 x`): the two
hypotheses of `Sub184StageProd.final_conditional_produced184_exp`
(`Sub184StageProd.lean:1995-2006`, consumed by Sub195 at
`Sub195Compose.lean:74-85` and fed by Sub200 at
`Sub200Close.lean:167-186`), verbatim shapes:
`hP1prod184` (level-0 `hp1` bound at every `ProducedTuple184` tuple) and
`hRepprod184` (`MidAvgExtRep44` at every `ProducedTuple184` tuple). -/
def CountingInput201483 (x : ℝ) : Prop :=
  (∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
    Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f →
    (((X''.image f).card : ℝ) ^ 2
      / (8 * Real.exp (363
          * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f)))
  ∧
  (∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
    Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f →
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363
          * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0)

/-- **The counting input holds unconditionally on the interval host** —
but only vacuously: it is Sub200's bridge from Sub194's
`hP1prod194`/`hRepprod194`, both proved by `False.elim` from
`false_of_produced194`. No KM input, no `hp1` proof, no fibre bound is
consumed. -/
theorem countingInput201483_uncond (x : ℝ) : CountingInput201483 x :=
  ⟨Sub200Close.hP1prod184_of_194, Sub200Close.hRepprod184_of_194⟩

/-- **`ProducedTuple184` is empty** (Sub194 `false_of_produced194`,
transported across Sub200's definitional bridge
`producedTuple184_iff_194`). The two contradictory components are
`|Xp| < kf` (interval upward closure: `a ∈ Xp` forces `⌊exp x⌋₊ < a + a`,
then `ThresholdData.hno` is contradicted — `Sub194HrepP1prod.lean:297-329`)
and `kf < |Xp|` (the `hkbig` threshold export — ibid. `:191-287`). The
first component has no analogue for a sparse arbitrary host `A`, where
`a + a ∈ A` may fail; see the companion report. -/
theorem false_of_producedTuple184_483 {x : ℝ} {N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (h : Erdos787Analytic.Sub184StageProd.ProducedTuple184 (x := x) Xp X'' f) :
    False :=
  Sub194HrepP1prod.false_of_produced194
    (Sub200Close.producedTuple184_iff_194.mp h)

/-- The interval bound itself, as consumed from Sub201 (alias check that
the import chain `Sub201 → Sub200 → Sub195 → Sub184` is the one above). -/
theorem interval_bound201_483 :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℕ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ) :=
  Sub201FinalG.final_lower_bound201

/-! ## §2. KM: literal form false, restricted form unconditional -/

/-- The literal `KMInput233` (verbatim `KMInput230`, Sub230/Sub233) is
unsatisfiable: at `M = 1`, `T = {0, 1}` the left side is `4` and
`midRepInt T = 2` (Sub302 `not_kmInput230265`). Hence Sub233's
`countingInputProd233_of`/`g787_lower_bound233`, which assume the literal
form, are vacuous as stated; the live KM consumer is Sub366's restricted
form. -/
theorem not_kmInput233_483 (C : ℝ) : ¬ Sub233Assembly.KMInput233 C :=
  Sub302KmAssembly.not_kmInput230265 C

/-- **Unconditional KM** (restricted form, Sub412): `∃ C > 0,
KMInput230le265 C`, with `KMInput230le265` requiring `T.card ≤ M`
(Sub302KmAssembly.lean:83-88) — exactly the range of the representative
sets in the `hp1` application. -/
theorem km_uncond483 :
    ∃ C : ℝ, 0 < C ∧ Sub302KmAssembly.KMInput230le265 C :=
  Sub412KMFinal.exists_KMInput412

/-! ## §3. `WeightedFibreBound233` ≡ `∀ kf, WeightedAt kf` ≡ `AvgPairWeak231` -/

/-- **Identification**: Sub233's `WeightedFibreBound233` (the fibre input of
`g787_lower_bound233`, `Sub233Assembly.lean:414-449`) is definitionally
`∀ kf, Sub366Bridge.WeightedAt kf` (Sub366Bridge.lean:122-157): same
produced-tuple antecedents, same `AvgPairWeak231` level bound
`2τ(r+1)·#good_r ≤ Σ_{y∈good_r} pair(E_y)/|E_y|` at `1 ≤ r < kf`
(Sub231WeakFibre.lean:127-133; the identification with `AvgPairWeak231` is
Sub370 `avgPairWeak231_of_weightedAt279`). -/
theorem weightedFibreBound233_iff_weightedAt483 :
    Sub233Assembly.WeightedFibreBound233 ↔
      ∀ kf : ℕ, Sub366Bridge.WeightedAt kf := by
  constructor
  · intro h kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
      hXpne hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
    haveI := instN
    exact h kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
      hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  · intro h kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
      hXpne hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
    haveI := instN
    exact h kf X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
      hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf

/-- `FibreUniformInt255` at produced tuples ⇒ `WeightedAt kf`: Sub255's
`fibreUniform_supplies_hp1_and_avg` gives the level bound
`2τ(r+1)·#good_r ≤ Σ pair/|E_y|` *termwise* from the per-fibre hypothesis
`|E_y|² ≤ K·pair(S, E_y)` (plus the self bound `|S|² ≤ K·pair(S,S)`, which
also yields `hp1`), hence in particular the averaged `WeightedAt`
consequent. This is a strictly stronger sufficient route (no averaging),
not a weakening of `WeightedAt`. -/
theorem weightedAt_of_fibreUniform483 {kf : ℕ}
    (hu : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp Xpp : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) X Y Y0 Xp Xpp d f →
        Sub255FibreUniform.FibreUniformInt255 Xpp f
          (8 * Real.exp (363 * (kf : ℝ)))) :
    Sub366Bridge.WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  exact (Sub255FibreUniform.countingInput_of_produced_fibreUniform kf hu
    X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne hthrXp
    N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd).2 r hr1 hrkf

/-! ## §4. Sub203 host prefixes: the greedy/ThresholdData half is unconditional -/

/-- **Arbitrary-host greedy package** (Sub203
`exists_thresholdData203_host`, Sub203HostPrefix.lean:1003-1105): for a
positive host `A` at or above the scale threshold, with `Mr` below the
`c·kf·(log|A|/log log|A|)` cutoff, greedy stage selection over the
canonical top sets `hostZ203 kf A` must fail at some stage, yielding
`ThresholdData kf (stageCandidate203 …) (hostZ203 … i) d`. This is the
half of Sub201's `produced_package184` that *does* transfer (via
`Sub42PrefixBridge.greedy_or_stageFailure`, TuranConflict.lean:13396);
the counting half (`hP1`/`hRep` at the produced tuple) is §1/§3 above. -/
theorem exists_thresholdData203_483 {A : Finset ℤ} {c Mr : ℝ}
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
      * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ))))) :
    ∃ (t i : ℕ) (Sfail : Finset ℤ) (d : ℕ),
      Sub39FinalAssembly.ThresholdData
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        (Sub203HostPrefix.stageCandidate203
          (Sub203HostPrefix.hostZ203
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i Sfail)
        (Sub203HostPrefix.hostZ203
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i) d := by
  obtain ⟨_t, _i, _Sfail, d, _htle, _htgt, _hi0, _hit, _hSsub, _hSfree, _hfail,
    _hDle, _hnear, hdata, _hthr⟩ :=
    Sub203HostPrefix.exists_thresholdData203_host hApos hx hx61 hc0 hc
      hMboundReal hlt
  exact ⟨_t, _i, _Sfail, d, hdata⟩

/-! ## §5. Arbitrary-host skeleton: unconditional KM + Sub203 prefixes,
modulo exactly the named counting input `WeightedAt` -/

/-- **Counting input from unconditional KM + `WeightedAt`** (Sub366
`eventual_count`/`counting_restricted`): level 0 (`hp1`) is supplied by
`KMInput230le265` from Sub412 plus the eventual budget; levels `r ≥ 1`
are exactly `WeightedAt`. Conclusion: `∃ K0, ∀ kf ≥ K0,
CountingInputProd233 kf`. -/
theorem counting_of_km_weighted483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ K0 : ℕ, ∀ kf ≥ K0, Sub233Assembly.CountingInputProd233 kf := by
  obtain ⟨C, hC, hKM⟩ := km_uncond483
  exact Sub366Bridge.eventual_count hC hKM hW

/-- **Arbitrary integer hosts, modulo only `WeightedAt`** (Sub401
`forall_int_host_bound287` fed with Sub412's KM): the `B287` bound
`(1/204800)·(log n)^{14/13}·(log log n)^{-22/13}` of Sub201/Sub366 holds
for *every* integer host `A` of card `n`, eventually in `n`. The proof
route inside Sub401/Sub366 is: Sub203 host prefixes (`nearAmbient233` →
`exists_thresholdData203_host`, §4) + `CountingInputProd233` (§5, first
theorem) + Sub206 real→integer transfer. No other hypothesis remains. -/
theorem forall_int_host_bound483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℤ, A.card = n →
      Sub401Endpoint.B287 n
        ≤ ((Sub200Close.hostMaxOfHost200 A : ℕ) : ℝ) := by
  obtain ⟨C, hC, hKM⟩ := km_uncond483
  exact Sub401Endpoint.forall_int_host_bound287 hC hKM hW

/-- **Arbitrary real hosts, modulo only `WeightedAt`** (Sub401
`forall_real_host_bound287` fed with Sub412's KM). -/
theorem forall_real_host_bound483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ A : Finset ℝ, A.card = n →
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.hostMaxReal A : ℕ) : ℝ) := by
  obtain ⟨C, hC, hKM⟩ := km_uncond483
  exact Sub401Endpoint.forall_real_host_bound287 hC hKM hW

/-- **Minimiser form, modulo only `WeightedAt`** (Sub401
`g787_lower_bound287` fed with Sub412's KM): the same `B287` bound for
`Sub205Gdef.g787 n`, with the explicit constant `1/204800`. -/
theorem g787_lower_bound483
    (hW : ∃ W : ℕ, ∀ kf ≥ W, Sub366Bridge.WeightedAt kf) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      Sub401Endpoint.B287 n ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) := by
  obtain ⟨C, hC, hKM⟩ := km_uncond483
  exact Sub401Endpoint.g787_lower_bound287 hC hKM hW

end Erdos787Analytic.Sub488Sub201

#print axioms Erdos787Analytic.Sub488Sub201.countingInput201483_uncond
#print axioms Erdos787Analytic.Sub488Sub201.false_of_producedTuple184_483
#print axioms Erdos787Analytic.Sub488Sub201.interval_bound201_483
#print axioms Erdos787Analytic.Sub488Sub201.not_kmInput233_483
#print axioms Erdos787Analytic.Sub488Sub201.km_uncond483
#print axioms Erdos787Analytic.Sub488Sub201.weightedFibreBound233_iff_weightedAt483
#print axioms Erdos787Analytic.Sub488Sub201.weightedAt_of_fibreUniform483
#print axioms Erdos787Analytic.Sub488Sub201.exists_thresholdData203_483
#print axioms Erdos787Analytic.Sub488Sub201.counting_of_km_weighted483
#print axioms Erdos787Analytic.Sub488Sub201.forall_int_host_bound483
#print axioms Erdos787Analytic.Sub488Sub201.forall_real_host_bound483
#print axioms Erdos787Analytic.Sub488Sub201.g787_lower_bound483
