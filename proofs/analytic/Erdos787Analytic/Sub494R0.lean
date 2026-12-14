import Erdos787Analytic.Sub412KMFinal
import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub233Assembly
import Erdos787Analytic.Sub203HostPrefix
import Erdos787Analytic.Sub421AvgPair1

/-!
# Sub484 (scratch): does level-0 `hp1` replace `WeightedAt` (levels `r ≥ 1`)?

Scratch only: `C:\Temp\opencode\sub484_r0.lean` (+ `.md`). No edits under
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub484_r0.lean` (retry once). No `sorry`.

## Verdict: NO (in-tree). Levels `1 ≤ r < kf` are essential to the only
route that consumes the greedy failure output; level 0 is exactly the
`T = S` instance and is already free/not the consumed piece.

Trace (full citations in the `.md`):

* `greedy_or_stageFailure` (`TuranConflict:13396-13425`) invokes **no**
  counting at any level `r`: hypotheses are only `hApos`, `PrefixFamily`,
  `t`. Its failure branch is `¬StageBlockExists Z k i S` for the greedily
  built `S ⊆ Z (i-1)`, `SumFreeWrt S A`.
* `Sub203HostPrefix.exists_thresholdData203_host` (unconditional for
  arbitrary positive `A`, given the contradiction bound `hMboundReal` and
  `Mr < c·kf·(x/log x)`) packages that failure as `ThresholdData203`:
  `X = stageCandidate203 Z i Sfail`, `Y = Z i`, near-ambient, `D63 ≤ |X|`,
  and `hno`. The `|stageCandidate|` lower bound (A2) is proved by pure
  cardinal translation `|removed| ≤ (1+|S|)|Z (i-1)|` + `|S| ≤ Mr`
  (`stageCandidate203_A2_pair_of_Mr_lt`) — **no pair counts at any `r`**,
  and crucially not by `Sub184→Sub194` vacuity (that used `A = Icc 1 n`
  closure `a+a ∈ Icc ⇒ a+a ∈ Z i`; false for sparse arbitrary `A`, and
  unnecessary: `hno` is *exported* by failure, §1 below).
* The levels `r` live downstream, in `nearAmbient233`
  (`Sub233Assembly:519-666`), which derives `False` from
  `ThresholdData203` + `CountingInputProd233`. There:
  - `hP1S` (level-0 `hp1`, `T = S`) is consumed **once**, to lower-bound
    `τ₁ = tau1Canon S` for the threshold product
    (`tau1Canon_ge_of_level1_166`, Sub233:603-608);
  - `hPairS r` (the `WeightedFibreBound233`/`AvgPairWeak231` conjunct) is
    consumed at **every** `1 ≤ r < kf` in `hStepAvg` (Sub233:647-653;
    `r = 0` is the free `avgPair_level_zero214`, *not* hp1);
  - `hStepAvg` at all `r < kf` feeds
    `exists_injective_midpoint_config_avg212` (Sub212:253-293), whose
    product induction `prod_mul_pow_le_card_goodPrefixes_avg212` steps
    through every level `< kf` to reach `#good_kf > kf²·N^(kf-1)`.
    Only then does `hno` get contradicted (Sub233:662-666).
  Missing any `1 ≤ r < kf` breaks both the product induction and the
  injective `kf`-configuration; `hno` alone (every `kf`-subset of `X`
  has a distinct pair summing into `Y`) is the *target*, not a counting
  input that produces the configuration.
* `MidAvgExtRep44` (Sub59, `TuranConflict:16685-16689`) quantifies over
  successor levels only: `∀ s, ∀ y ∈ goodPrefixes S (tau44 τ₁ (C*M^a)) (s+1)`,
  i.e. `r = s+1 ≥ 1`, at the fibres `T = Ext(y)`. Its docstring: "No
  separate `T = S` / level-0 instance is included or needed." Level 0 of
  the pairEnergy form is supplied separately from the level-1 average
  `A ≤ Σ midpointExt1`, `τ₁ = A/(2|S|)` (`midAvgExt44_of_midAvgExtRep44_of_levelOneAvg`,
  :16767-16782). So hp1 (`T = S`, `r`-level `0` in the sequential sense /
  `MidAvg44` at `r = 1`, `T = S`) does **not** instantiate
  `MidAvgExtRep44` at `s = 0` (`r = 1`, `T = Ext(y)`, `y` a good 1-prefix):
  §3 gives a concrete finite counterexample.

What is proved below:

* §1: greedy dichotomy + `hno` export + Sub203 threshold package, as
  wrappers with their exact (counting-free) hypothesis lists.
* §2: `CountingInputProd233R0_484` (the hp1 conjunct of
  `CountingInputProd233` alone) is available eventually/unconditionally
  from KM (`Sub412KMFinal.exists_KMInput412` + `Sub366Bridge.hp1_restricted`
  + budget); `CountingInputProd233 ↔ R0 ∧ Fibre484` definitionally, where
  `Fibre484` is exactly the `1 ≤ r < kf` conjunct; `nearAmbient233` is
  recovered modulo exactly `WeightedAt` (= `Fibre484`) on top of R0.
* §3 (modular obstruction): `S = {0,1,2} ⊆ ZMod 7`, `K = 9/5`,
  `τ₁ = tau1Canon S = 5/6`: level-0 hp1 holds (equality), the 1-prefix
  `y ≡ 0` is good (`|Ext(y)| = 2 ≥ τ₁`), but `MidAvgExtRep44` fails at
  `s = 0`: `|Ext(y)|²/K = 20/9 > 2 = midRepSum44 (Ext(y))`.
* §4 (integer greedy stall): finite positive host `A = {1,…,10}`,
  prefix family `Z 0 = {9,10}`, `Z (i≥1) = {8,9,10}`, `Sfail = {9,10}`
  sum-free wrt `A`: `stageCandidate Z 1 Sfail = {8}`, so
  `¬StageBlockExists Z 2 1 Sfail`, and `hno` holds (vacuously, no
  2-subset). Greedy failure + `hno` alone therefore do not yield a
  usable `ThresholdData` (here `3·2 ≤ |X| = 1` and near-ambient both
  fail); Sub203's A2 (via the `Mr` bound + growth) is the essential
  extra input at this step — still with no pair counts.

Honest scope note: §3 refutes `hp1(T=S) ⇒ MidAvgExtRep44(s=0)` (per-fibre,
the Sub59 route). The averaged `AvgPairWeak231` at `r = 1` is strictly
weaker; exhaustive python search (all subsets of `ZMod N`, `N ≤ 19` odd,
at `K = Kmin(S)`) found no averaged `r = 1` counterexample, so a new
averaged-r1-from-hp1 argument is not ruled out — but no such lemma is
in-tree (Sub215/Sub421 prove `r = 1` modulo a signed Chang main term;
Sub414 shows the diagonal sufficient condition `τ(r) ≤ K` is false at
produced scale; Sub490 §5 shows level-0 KM does not close the `G_sq`
induction). And `r ≥ 2` is used at every level `< kf` in
`nearAmbient233` regardless. Details in the `.md`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub494R0

set_option maxRecDepth 8192

/-! ## §1. Greedy dichotomy and threshold package: no level-`r` input -/

/-- **Greedy step, exact hypothesis list** (`TuranConflict:13396`):
only positivity of the host and `PrefixFamily`. No `MidAvg`, no `hp1`,
no `WeightedAt`, no pair counts at any sequential level `r`. -/
theorem greedy_dichotomy_484 {A : Finset ℤ} {Z : ℕ → Finset ℤ} {k t : ℕ}
    (hApos : ∀ a ∈ A, 0 < a) (hZ : Sub42PrefixBridge.PrefixFamily A Z) :
    (∃ S : Finset ℤ, S.card = k * t ∧ Sub42PrefixBridge.SumFreeWrt S A ∧
      S ⊆ Z t) ∨
    (∃ i S, 0 < i ∧ i ≤ t ∧ S ⊆ Z (i - 1) ∧ Sub42PrefixBridge.SumFreeWrt S A ∧
      ¬ Sub42PrefixBridge.StageBlockExists Z k i S) :=
  Sub42PrefixBridge.greedy_or_stageFailure hApos hZ t

/-- **Failure exports `hno`** (`TuranConflict:13381-13390`): if no stage
block exists at `(i, S)`, every `k`-subset of `stageCandidate Z i S` has
a distinct pair summing into `Z i`. This is a pure contrapositive of
`StageBlockExists`; no counting is invoked. -/
theorem stageFailure_hno_484 {Z : ℕ → Finset ℤ} {k i : ℕ} {S : Finset ℤ}
    (hfail : ¬ Sub42PrefixBridge.StageBlockExists Z k i S) :
    ∀ K ⊆ Sub42PrefixBridge.stageCandidate Z i S, K.card = k →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z i :=
  Sub42PrefixBridge.exists_conflict_pair_of_not_stageBlockExists hfail

/-- **Sub203 threshold package for arbitrary positive hosts**
(`Sub203HostPrefix:1003-1047`), hypothesis list verbatim: scale package
at `x = log |A|`, `0 < c ≤ 1/800`, the contradiction bound
`hMboundReal`, and `Mr < c·kf·(x/log x)`. No `hp1`, no fibre/weighted
input, no sequential level `r` of `Sub44Propagation` occurs. The
conclusion retains the stage link (`i`, `Sfail`, `¬StageBlockExists203`)
and exports `ThresholdData` with `hno` at `X = stageCandidate203 Z i Sfail`,
`Y = Z i`. -/
theorem thresholdData203_484 {A : Finset ℤ} {c Mr : ℝ}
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
    ∃ t i Sfail d,
      2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
          * (Sub63QDChoice.Q63
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
            (Real.log (A.card : ℝ))) ^ t ≤ A.card ∧
      A.card < 2 * Sub63QDChoice.D63
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
          * (Sub63QDChoice.Q63
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
            (Real.log (A.card : ℝ))) ^ (t + 1) ∧
      0 < i ∧ i ≤ t ∧
      Sfail ⊆ Sub203HostPrefix.hostZ203
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A (i - 1) ∧
      Sub42PrefixBridge.SumFreeWrt Sfail A ∧
      ¬ Sub203HostPrefix.StageBlockExists203
        (Sub203HostPrefix.hostZ203
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A)
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) i Sfail ∧
      Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        ≤ (Sub203HostPrefix.stageCandidate203
          (Sub203HostPrefix.hostZ203
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A)
          i Sfail).card ∧
      ((Sub203HostPrefix.hostZ203
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i).card : ℝ) ≤
        (1 + 1 / (((Nat.floor
          (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)) ^ 29) *
          ((Sub203HostPrefix.stageCandidate203
            (Sub203HostPrefix.hostZ203
              (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A)
            i Sfail).card : ℝ) ∧
      Sub39FinalAssembly.ThresholdData
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        (Sub203HostPrefix.stageCandidate203
          (Sub203HostPrefix.hostZ203
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A)
          i Sfail)
        (Sub203HostPrefix.hostZ203
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i) d ∧
      oneThirteenthThreshold (1 / 1024)
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
      ≤ ((Sub203HostPrefix.stageCandidate203
          (Sub203HostPrefix.hostZ203
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A)
          i Sfail).card : ℝ) :=
  Sub203HostPrefix.exists_thresholdData203_host hApos hx hx61 hc0 hc
    hMboundReal hlt

/-! ## §2. Level-0 counting (`hp1` only) vs the `1 ≤ r < kf` conjunct -/

/-- **Level-0-only counting input**: the first conjunct of
`CountingInputProd233` (`Sub233Assembly:475-477`) alone — `hp1` at
`T = X''.image f` (the level-0/`T = S` instance) at every produced
tuple. No `AvgPairWeak231` at any `1 ≤ r ≤ kf` is assumed. -/
def CountingInputProd233R0_484 (kf : ℕ) : Prop :=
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
          ≤ Sub44Propagation.midRepSum44 (X''.image f))

/-- **The weighted fibre conjunct alone**: the second conjunct of
`CountingInputProd233` (`Sub233Assembly:478-491`) — `AvgPairWeak231`
at **every** `1 ≤ r < kf` at every produced tuple. This is verbatim
the consequent of `Sub366Bridge.WeightedAt` (Sub366Bridge:144-157). -/
def Fibre484 (kf : ℕ) : Prop :=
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
        ∀ r : ℕ, 1 ≤ r → r < kf →
          (2 * Sub44Propagation.tau44
              (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ))) (r + 1))
            * ((goodPrefixes (X''.image f)
                (Sub44Propagation.tau44
                  (Sub57FinalAssembly.tau1Canon (X''.image f))
                  (8 * Real.exp (363 * (kf : ℝ)))) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes (X''.image f)
              (Sub44Propagation.tau44
                (Sub57FinalAssembly.tau1Canon (X''.image f))
                (8 * Real.exp (363 * (kf : ℝ)))) r,
              ((Sub38ExtensionEnergy.pairEnergy38 (X''.image f) r y : ℕ) : ℝ)
                / ((Sub38ExtensionEnergy.extSet38 (X''.image f) r y).card : ℝ)

/-- **Exact split of `CountingInputProd233`** (definitional): hp1
(level 0) ∧ fibre (`1 ≤ r < kf`). The level-0 conjunct is the *only*
piece the r0-counting supplies; the fibre conjunct is consumed in
`nearAmbient233` at every `1 ≤ r < kf` (Sub233:647-653). -/
theorem countingInputProd233_iff_484 {kf : ℕ} :
    Sub233Assembly.CountingInputProd233 kf ↔
      CountingInputProd233R0_484 kf ∧ Fibre484 kf := by
  constructor
  · intro h
    constructor
    · intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
        hXpne hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
      haveI := instN
      exact (h X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
        hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd).1
    · intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
        hXpne hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
      haveI := instN
      exact (h X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
        hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd).2
  · intro h X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
      hXpne hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
    haveI := instN
    exact ⟨h.1 X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
        hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd,
      h.2 X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
        hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd⟩

/-- **`WeightedAt kf` is `Fibre484 kf`** (definitional identification;
cf. `Sub402WeightedAt.weightedAt287_of_counting287`). -/
theorem fibre484_of_weightedAt_484 {kf : ℕ}
    (hW : Sub366Bridge.WeightedAt kf) : Fibre484 kf := hW

/-- **Level-0 counting from KM** (the `hp1` half of
`Sub366Bridge.counting_restricted`, Sub366Bridge:159-174, with the
fibre half dropped): `KMInput230le265 C` + budget ⇒
`CountingInputProd233R0_484 kf`. -/
theorem countingInputProd233R0_of_KM484 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Sub302KmAssembly.KMInput230le265 C230) {kf : ℕ}
    (hbudget : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ)) :
    CountingInputProd233R0_484 kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd
  haveI := instN
  have hk2 : 2 ≤ kf := (Sub215FourierPair.hk88_of_threshold215 hdata).2
  have hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f :=
    ⟨hdata, hthrX, hY0Y, hY0diag, hXpsub, hdouble, hXpdiag, hXpne, hthrXp,
      hXsub, hhalf, hf, hNgt, hNle, hNbound, hNodd⟩
  exact Sub366Bridge.hp1_restricted hC hKM hk2 hbudget hprod

/-- **Level-0 counting is eventually unconditional**: KM is
unconditional (`Sub412KMFinal.exists_KMInput412`) and the budget is
eventual (`Sub233Assembly.exists_kf0_km233`). So the r0 input alone
costs nothing at large scales — the entire remaining content of
`CountingInputProd233` is `Fibre484` at `1 ≤ r < kf`. -/
theorem exists_countingInputProd233R0_eventual484 :
    ∃ K0 : ℕ, ∀ kf ≥ K0, CountingInputProd233R0_484 kf := by
  obtain ⟨C, hC, hKM⟩ := Sub412KMFinal.exists_KMInput412
  obtain ⟨U, hu⟩ := Sub233Assembly.exists_kf0_km233 hC
  exact ⟨U, fun kf hkf => countingInputProd233R0_of_KM484 hC hKM (hu kf hkf)⟩

/-- **`nearAmbient233` modulo exactly the fibre conjunct**: with
`hp1` supplied by KM+budget (level 0) the remaining hypothesis for
the `ThresholdData203 → False` step is exactly `WeightedAt kf`
(= `Fibre484 kf`, levels `1 ≤ r < kf`). This is
`Sub366Bridge.counting_restricted` fed to `Sub233Assembly.nearAmbient233`;
inside the latter, the fibre is consumed at every `1 ≤ r < kf` via
`hPairS` in `hStepAvg` (Sub233:647-653), while `r = 0` uses the free
`avgPair_level_zero214` and hp1 is used only for the `τ₁` lower bound
in the threshold product (Sub233:603-608). -/
theorem nearAmbient233_of_r0_and_weighted484 {C230 : ℝ} (hC : 0 < C230)
    (hKM : Sub302KmAssembly.KMInput230le265 C230) {kf : ℕ}
    (hW : Sub366Bridge.WeightedAt kf)
    (hbudget : C230 * (1000 * Real.log (kf : ℝ) + 3000) ^ 12 + 3
      ≤ 363 * (kf : ℝ))
    {A : Finset ℤ} {c Mr : ℝ}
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
    (hkf : kf = Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) :
    False := by
  subst hkf
  exact Sub233Assembly.nearAmbient233 hApos hx hx61 hc0 hc hMboundReal hlt
    (Sub366Bridge.counting_restricted hC hKM hW hbudget)

/-! ## §3. Modular obstruction: hp1 (`T = S`) holds, `MidAvgExtRep44` at `s = 0` fails -/

/-- The concrete set `S = {0,1,2} ⊆ ZMod 7`. -/
def S484 : Finset (ZMod 7) := {0, 1, 2}

theorem card_S484 : S484.card = 3 := by decide

theorem mem_S484 {a : ZMod 7} : a ∈ S484 ↔ a = 0 ∨ a = 1 ∨ a = 2 := by
  simp [S484]

theorem rep44_S484_zero :
    Sub44Propagation.rep44 ({0, 1, 2} : Finset (ZMod 7)) 0 = 1 := by decide
theorem rep44_S484_one :
    Sub44Propagation.rep44 ({0, 1, 2} : Finset (ZMod 7)) 2 = 3 := by decide
theorem rep44_S484_two :
    Sub44Propagation.rep44 ({0, 1, 2} : Finset (ZMod 7)) 4 = 1 := by decide

/-- `midRepSum44 {0,1,2} = 5` in `ZMod 7` (representation counts
`1 + 3 + 1`: sums `0,2,4` are hit by `(0,0)`; `(0,2),(1,1),(2,0)`;
`(2,2)`). -/
theorem midRep_S484 : Sub44Propagation.midRepSum44 S484 = 5 := by
  show Sub44Propagation.midRepSum44 ({0, 1, 2} : Finset (ZMod 7)) = 5
  unfold Sub44Propagation.midRepSum44
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [rep44_S484_zero, rep44_S484_one, rep44_S484_two]

/-- `τ₁ = tau1Canon S = 5/6`. -/
theorem tau1Canon_S484 : Sub57FinalAssembly.tau1Canon S484 = 5 / 6 := by
  unfold Sub57FinalAssembly.tau1Canon
  rw [midRep_S484, card_S484]
  norm_num

/-- **Level-0 hp1 holds** (with equality) at `K = 9/5`:
`|S|²/K = 9/(9/5) = 5 = midRepSum44 S`. This is the `T = S` instance
of `MidAvg44` (at `r = 1`: `τ₁ = 5/6 ≤ |S| = 3` and the displayed
bound), i.e. exactly what `hp1_restricted` produces at `T = S`. -/
theorem hp1_level0_484 :
    ((S484.card : ℝ)) ^ 2 / (9 / 5 : ℝ)
      ≤ Sub44Propagation.midRepSum44 S484 := by
  rw [card_S484, midRep_S484]
  norm_num

/-- The level-1 extension set at the constant prefix `y ≡ 0`:
`Ext(y) = {a ∈ S : a ∈ 2S} = {0, 2}` (since `2S = {0,2,4}`). -/
theorem ext_S484 :
    Sub38ExtensionEnergy.extSet38 S484 1 (fun _ => (0 : ZMod 7)) = {0, 2} := by
  ext a
  rw [Sub421AvgPair1.extSet38_one419]
  have htwo : ∀ x : ZMod 7, x ∈ Sub38ExtensionEnergy.twoS38 S484 ↔
      x = 0 ∨ x = 2 ∨ x = 4 := by decide
  rw [htwo]
  have hall : ∀ x : ZMod 7,
      (x ∈ S484 ∧ ((0 : ZMod 7) + x = 0 ∨ (0 : ZMod 7) + x = 2 ∨
        (0 : ZMod 7) + x = 4)) ↔ x ∈ ({0, 2} : Finset (ZMod 7)) := by decide
  exact hall a

theorem card_ext_S484 :
    (Sub38ExtensionEnergy.extSet38 S484 1 (fun _ => (0 : ZMod 7))).card = 2 := by
  rw [ext_S484]
  decide

/-- The constant `0` 1-prefix is **good** at `τ₁ = 5/6`, `K = 9/5`:
`0 ∈ S` and `τ₁ ≤ |Ext(y)| = 2` (`Sub421AvgPair1.mem_goodPrefixes_one419`). -/
theorem good1_S484 :
    (fun _ => (0 : ZMod 7)) ∈ goodPrefixes S484
      (Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S484)
        ((9 / 5 : ℝ) * 1 ^ 0)) (0 + 1) := by
  have h := (Sub421AvgPair1.mem_goodPrefixes_one419
    (S := S484) (τ₁ := Sub57FinalAssembly.tau1Canon S484)
    (K := (9 / 5 : ℝ) * 1 ^ 0) (y := fun _ => (0 : ZMod 7))).mpr
  refine h ⟨by simp [S484], ?_⟩
  rw [card_ext_S484, tau1Canon_S484]
  norm_num

/-- `midRepSum44 {0,2} = 2` (only diagonal pairs `(0,0)`, `(2,2)`
represent `2·0`, `2·2` inside `Ext(y)`). -/
theorem rep44_ext_zero :
    Sub44Propagation.rep44 ({0, 2} : Finset (ZMod 7)) 0 = 1 := by decide
theorem rep44_ext_two :
    Sub44Propagation.rep44 ({0, 2} : Finset (ZMod 7)) 4 = 1 := by decide

theorem midRep_ext_S484 :
    Sub44Propagation.midRepSum44
      (Sub38ExtensionEnergy.extSet38 S484 1 (fun _ => (0 : ZMod 7))) = 2 := by
  rw [ext_S484]
  unfold Sub44Propagation.midRepSum44
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [rep44_ext_zero, rep44_ext_two]

/-- **Obstruction**: `MidAvgExtRep44` fails at `s = 0` (sequential
level `r = 1`) although level-0 `hp1` holds (`hp1_level0_484`):
`|Ext(y)|²/K = 4/(9/5) = 20/9 > 2 = midRepSum44 (Ext(y))` at the good
prefix `y ≡ 0`. Hence no implication
`hp1 at T = S ⇒ MidAvgExtRep44 S τ₁ K 1 0` exists for arbitrary
`S, K` (here `τ₁` is the canonical `tau1Canon S`); the per-fibre
inputs at levels `r = s+1 ≥ 1` in `MidAvgExtRep44`
(`TuranConflict:16685-16689`) are strictly stronger than the level-0
instance. -/
theorem not_midAvgExtRep44_484 :
    ¬ Sub59MidAvgExt.MidAvgExtRep44 S484
        (Sub57FinalAssembly.tau1Canon S484) (9 / 5 : ℝ) 1 0 := by
  intro h
  have hmid := h 0 (fun _ => (0 : ZMod 7)) good1_S484
  rw [card_ext_S484, midRep_ext_S484] at hmid
  norm_num at hmid

/-! ## §4. Integer greedy stall: failure + `hno` with empty usable candidate -/

/-- Positive finite host `A = {1,…,10}`. -/
def A484 : Finset ℤ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- Prefix family: `Z 0 = {9,10}`, `Z (i ≥ 1) = {8,9,10}` (no growth
factor `Q`; this is a `PrefixFamily` in the sense of
`TuranConflict:13251-13254`, not a `hostZ203` family). -/
def Z484 : ℕ → Finset ℤ := fun i => if i = 0 then {9, 10} else {8, 9, 10}

theorem Z484_zero : Z484 0 = {9, 10} := rfl
theorem Z484_one : Z484 1 = {8, 9, 10} := by
  simp [Z484]

theorem Z484_succ (i : ℕ) : Z484 (i + 1) = {8, 9, 10} := by
  simp [Z484]

theorem prefixFamily484 : Sub42PrefixBridge.PrefixFamily A484 Z484 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => rw [Z484_zero]; decide
    | succ i => rw [Z484_succ]; decide
  · intro i
    cases i with
    | zero =>
      simp only [Z484_zero, Z484_succ]
      decide
    | succ i =>
      simp only [Z484_succ]
      decide
  · intro i t ht y hy hle
    cases i with
    | zero =>
      rw [Z484_zero] at ht ⊢
      have hfin : ∀ t ∈ ({9, 10} : Finset ℤ), ∀ y ∈ A484, t ≤ y →
          y ∈ ({9, 10} : Finset ℤ) := by decide
      exact hfin t ht y hy hle
    | succ i =>
      rw [Z484_succ] at ht ⊢
      have hfin : ∀ t ∈ ({8, 9, 10} : Finset ℤ), ∀ y ∈ A484, t ≤ y →
          y ∈ ({8, 9, 10} : Finset ℤ) := by decide
      exact hfin t ht y hy hle

/-- The previously selected set `Sfail = {9,10} ⊆ Z 0`. -/
def Sfail484 : Finset ℤ := {9, 10}

theorem Sfail484_subset : Sfail484 ⊆ Z484 (1 - 1) := by
  decide

/-- `Sfail` is sum-free wrt `A` (the only distinct pair sums to `19 ∉ A`). -/
theorem Sfail484_sumFree : Sub42PrefixBridge.SumFreeWrt Sfail484 A484 := by
  intro a ha b hb hab hsum
  simp only [Sfail484, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab rfl
  · simp [A484] at hsum
  · simp [A484] at hsum
  · exact hab rfl

/-- `stageCandidate Z 1 Sfail = {8}`: `Z 1 ∖ (Z 0 ∪ (Z 0 - Sfail))`
with `Z 0 - Sfail = {-1,0,1}` (pointwise), so only `8` survives. -/
theorem stageCandidate484_eq :
    Sub42PrefixBridge.stageCandidate Z484 1 Sfail484 = {8} := by
  ext x
  simp only [Sub42PrefixBridge.mem_stageCandidate, Z484_one,
    show Z484 (1 - 1) = ({9, 10} : Finset ℤ) from Z484_zero,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hx0, -⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx0
    rcases hx with rfl | rfl | rfl
    · rfl
    · simp at hx0
    · simp at hx0
  · intro hx
    subst hx
    exact ⟨by decide, by decide, by decide⟩

theorem stageCandidate484_card :
    (Sub42PrefixBridge.stageCandidate Z484 1 Sfail484).card = 1 := by
  rw [stageCandidate484_eq]
  rfl

/-- **Greedy stalls**: no block of card `2` inside the candidate
`{8}` exists, so `StageBlockExists Z 2 1 Sfail` fails. -/
theorem not_stageBlockExists484 :
    ¬ Sub42PrefixBridge.StageBlockExists Z484 2 1 Sfail484 := by
  rintro ⟨B, hBcard, hBsub, -⟩
  rw [stageCandidate484_eq] at hBsub
  have hle : B.card ≤ 1 :=
    (Finset.card_le_card hBsub).trans_eq (by rfl)
  omega

/-- **`hno` holds** at this stall (vacuously: there is no 2-subset of
`{8}`), via `stageFailure_hno_484`. So greedy failure + `hno` alone do
not produce a contradiction or a usable `ThresholdData`: here
`3·2 ≤ |stageCandidate| = 1` and near-ambient
`|Z 1| ≤ (1+2⁻²⁹)·|stageCandidate|` both fail. Sub203's A2 (growth
`Q` in `hostZ203` + `|removed| ≤ (1+|S|)|Z (i-1)|` + `|S| ≤ Mr`) is
what excludes such stalls in the real argument — with no pair counts. -/
theorem hno_stall484 :
    ∀ K ⊆ Sub42PrefixBridge.stageCandidate Z484 1 Sfail484, K.card = 2 →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z484 1 := by
  intro K hKsub hKcard
  rw [stageCandidate484_eq] at hKsub
  have hle : K.card ≤ 1 :=
    (Finset.card_le_card hKsub).trans_eq (by rfl)
  omega

/-- Package of the stall. -/
theorem greedy_stall484 :
    Sub42PrefixBridge.PrefixFamily A484 Z484 ∧
    Sfail484 ⊆ Z484 (1 - 1) ∧
    Sub42PrefixBridge.SumFreeWrt Sfail484 A484 ∧
    ¬ Sub42PrefixBridge.StageBlockExists Z484 2 1 Sfail484 ∧
    (Sub42PrefixBridge.stageCandidate Z484 1 Sfail484).card = 1 :=
  ⟨prefixFamily484, Sfail484_subset, Sfail484_sumFree,
    not_stageBlockExists484, stageCandidate484_card⟩

end Erdos787Analytic.Sub494R0

#print axioms Erdos787Analytic.Sub494R0.greedy_dichotomy_484
#print axioms Erdos787Analytic.Sub494R0.thresholdData203_484
#print axioms Erdos787Analytic.Sub494R0.countingInputProd233_iff_484
#print axioms Erdos787Analytic.Sub494R0.exists_countingInputProd233R0_eventual484
#print axioms Erdos787Analytic.Sub494R0.nearAmbient233_of_r0_and_weighted484
#print axioms Erdos787Analytic.Sub494R0.hp1_level0_484
#print axioms Erdos787Analytic.Sub494R0.not_midAvgExtRep44_484
#print axioms Erdos787Analytic.Sub494R0.greedy_stall484
