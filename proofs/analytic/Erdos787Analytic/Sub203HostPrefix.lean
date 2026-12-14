import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub181HtHrep

/-!
# Sub203: stage-prefix machinery for an arbitrary positive finite host

Scratch only: `C:\Temp\opencode\sub203_hostprefix.lean`. No `sorry` /
`native_decide`. No edits to `proofs/`, `verify_all.py`, `README`.

## In-tree statements read verbatim

* `Sub42PrefixBridge.PrefixFamily (A : Finset ℤ) (Z : ℕ → Finset ℤ) : Prop`
  (`TuranConflict.lean:13251-13254`) is already generic over `A`:
  `(∀ i, Z i ⊆ A) ∧ (∀ i, Z i ⊆ Z (i + 1)) ∧
   (∀ i, ∀ t ∈ Z i, ∀ y ∈ A, t ≤ y → y ∈ Z i)`.
  Note the nesting direction is `Z i ⊆ Z (i+1)` (sizes grow by `Q`);
  the task text's `Z (i+1) ⊆ Z i` contradicts this field and is not used.
* `Sub42PrefixBridge.stageCandidate Z i S := Z i \ (Z (i-1) ∪ (Z (i-1) - S))`
  (`:13258-13259`, pointwise `-`).
* `Sub80HHostDischarge.sub80_hhost_discharge_interval` (`:24003-24163`):
  at `A = Icc 1 ⌊exp x⌋₊`, `kf = ⌊oneThirteenthScale x⌋₊`,
  `D = Sub63QDChoice.D63 kf`, `Q = Sub63QDChoice.Q63 kf x`, it exports
  `PrefixFamily A Z`, `(Z i).card = 2 * D * Q ^ i` for `0 < i ≤ t`,
  `Z (i-1) ⊆ Z i` for `0 < i ≤ t`, and the A2 pair (near-ambient bound
  `(Z i).card ≤ (1 + 1/(kf:ℝ)^29) * |stageCandidate Z i S|` and
  `D ≤ |stageCandidate Z i S|`) for `S ⊆ Z (i-1)`, `SumFreeWrt S A`.
* `Sub63QDChoice.D63 k = ⌈oneThirteenthThreshold (1/1024) k⌉₊` (`:18019`),
  `Sub63QDChoice.Q63 k x = ⌈4 * k^29 * (k * ⌈x⌉₊ + 1)⌉₊` (`:18014`);
  `one_le_D63`, `two_le_Q63 (hk : 1 ≤ k)`, `four_mul_pow_le_Q63 (hk : 1 ≤ k)`,
  `threshold_le_D63` are in-tree.

## What is proved here

* `HostPrefixFamily203 kf A Z t`: the four fields above with `A` arbitrary,
  plus `(Z i).card = 2 * D63 kf * (Q63 kf (Real.log (A.card:ℝ)))^i` for
  `i ≤ t` (hence in particular Sub80's `0 < i ≤ t` shape). `kf` is an
  explicit parameter because `D63`/`Q63` depend on it.
* Existence (`hostPrefixFamily203_hostZ203`, `exists_hostPrefixFamily203`):
  for `1 ≤ kf` and `2 * D63 kf * (Q63 kf (Real.log A.card))^t ≤ A.card`,
  the canonical family `hostZ203 kf A i = hostTop203 A (min A.card
  (2 * D63 kf * (Q63 kf (Real.log A.card))^i))`, where `hostTop203` is the
  top-`m` set via `Finset.orderEmbOfFin` (identical to
  `Sub48SortedPrefixes.topSet`), satisfies `HostPrefixFamily203`.
  Positivity of `A` is not needed for the construction (kept in the
  existence signature as `_hApos`, per the task statement).
* `stageCandidate203`, `StageBlockExists203` (same formulas as in-tree),
  `stageCandidate203 ⊆ Z i`, and the A2 pair under the explicit
  removed-bound hypothesis `RemovedBound203`.
* `thresholdData203_of_stageFailure`: from an explicit failure stage
  (`¬StageBlockExists203`) plus the near-ambient and `D63 kf ≤ |·|`
  bounds at that stage, `∃ d, ThresholdData kf (stageCandidate203 Z i S)
  (Z i) d` (via Sub47 glue; `hDthr` is discharged by
  `Sub63QDChoice.threshold_le_D63`).
* `exists_thresholdData203_of_Mr_lt` (Sub80-downstream analogue):
  greedy dichotomy + A2 pair + `Mr < T < kf * t` gives
  `∃ i Sfail d, 0 < i ∧ i ≤ t ∧ Sfail ⊆ Z (i-1) ∧ SumFreeWrt Sfail A ∧
   ¬StageBlockExists203 Z kf i Sfail ∧ D63 kf ≤ |stageCandidate203 Z i Sfail|
   ∧ near-ambient ∧ ThresholdData kf (stageCandidate203 Z i Sfail) (Z i) d`,
  assuming `RemovedBound203 Z t` explicitly. Canonical-host corollary
  `exists_thresholdData203_canonical` for `Z = hostZ203 kf A`.

## Remaining gap (verbatim)

The only hypothesis not discharged for arbitrary positive `A` is
`RemovedBound203 Z t`:

  `∀ i, 0 < i → i ≤ t → ∀ S ⊆ Z (i-1),
   (Z i ∩ (Z (i-1) ∪ (Z (i-1) - S))).card ≤ 2 * (Z (i-1)).card`

In-tree, this is `Sub49StageCardinals.removed_le_two_mul_of_Icc`
(`TuranConflict.lean:15330-15370`), whose proof uses `A = Icc 1 n` to show
`x + σ ∈ A` (from `1 ≤ x + σ ≤ n`) and then upward closure. For arbitrary
positive finite `A`, `x + σ` need not lie in `A`, so the translation into
`Z (i-1)` does not apply. No proof of `RemovedBound203` for arbitrary `A`
is claimed here; it is an explicit hypothesis of
`stageCandidate203_A2_pair`, `exists_thresholdData203_of_Mr_lt`, and
`exists_thresholdData203_canonical`. (Superseded for the A2 component by
Part 5 below: `RemovedBound203` itself — removed `≤ 2|Z (i-1)|` — is the
exact component that fails for arbitrary `A`: Sub171's
`abs_sub_lt_card171` proof needs the integer interval between two elements
of an upward-closed `T` to lie in `T`, false for sparse `A` (formalized
counterexample `not_abs_sub_lt_card_of_upwardClosed_host203` below); the
`|removed| ≤ 2|T|` bound is likewise false abstractly, e.g. marks
`{0,1,10,11,20,21}` shifted by `1000` with difference set
`{1,9,10,11,19,20,21}` plus fillers `{30,40,50,60,70}` in `A`:
`|Z 1 ∩ (Z 0 ∪ (Z 0 - Z 0))| = 13 > 12 = 2|Z 0|`. A2 is instead proved in
Part 5 via `|removed| ≤ (1+|S|)|Z (i-1)|` (per-`s` translation counting)
and `|S| ≤ Mr < c·kf·(x/log x)`.) The `hkbig` scale hypothesis
`115200 * C₁² ≤ (kf:ℝ)` is likewise kept explicit (in Sub80 it comes from
the sub61 scale package at `x`).
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub203HostPrefix

/-! ## Part 1: top sets via `orderEmbOfFin`, canonical host prefixes -/

/-- The top `m` elements of `A` via `Finset.orderEmbOfFin`: image of the
indices `i ≥ A.card - m` under the increasing enumeration. Identical to
`Sub48SortedPrefixes.topSet`. -/
def hostTop203 (A : Finset ℤ) (m : ℕ) : Finset ℤ :=
  ((Finset.univ : Finset (Fin A.card)).filter
    (fun i : Fin A.card => A.card - m ≤ i.val)).image
    (A.orderEmbOfFin rfl)

theorem hostTop203_eq_topSet (A : Finset ℤ) (m : ℕ) :
    hostTop203 A m = Sub48SortedPrefixes.topSet A m := rfl

theorem hostTop203_subset (A : Finset ℤ) (m : ℕ) : hostTop203 A m ⊆ A :=
  Sub48SortedPrefixes.topSet_subset A m

theorem hostTop203_mono {A : Finset ℤ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    hostTop203 A m₁ ⊆ hostTop203 A m₂ :=
  Sub48SortedPrefixes.topSet_mono h

theorem hostTop203_upwardClosed {A : Finset ℤ} {m : ℕ} :
    ∀ t ∈ hostTop203 A m, ∀ y ∈ A, t ≤ y → y ∈ hostTop203 A m :=
  Sub48SortedPrefixes.upwardClosed_topSet

theorem hostTop203_card (A : Finset ℤ) (m : ℕ) :
    (hostTop203 A m).card = min m A.card :=
  Sub48SortedPrefixes.card_topSet A m

/-- Prescribed (capped) stage size at `kf` for host `A`:
`min A.card (2 * D63 kf * (Q63 kf (Real.log A.card))^i)`. -/
noncomputable def hostSize203 (kf : ℕ) (A : Finset ℤ) (i : ℕ) : ℕ :=
  min A.card (2 * Sub63QDChoice.D63 kf
    * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i)

/-- Canonical prefix family: `Z i` = largest `hostSize203 kf A i`
elements of `A` (via `orderEmbOfFin`). -/
noncomputable def hostZ203 (kf : ℕ) (A : Finset ℤ) : ℕ → Finset ℤ :=
  fun i => hostTop203 A (hostSize203 kf A i)

/-- Monotonicity of the capped sizes (`Q63 ≥ 2` for `1 ≤ kf`). -/
theorem hostSize203_mono {kf : ℕ} (A : Finset ℤ) (hk : 1 ≤ kf) :
    Monotone (hostSize203 kf A) := by
  intro i j hij
  have hQ : 2 ≤ Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) :=
    Sub63QDChoice.two_le_Q63 (k := kf) (x := Real.log (A.card : ℝ)) hk
  have hpow : (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i
      ≤ (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ j :=
    Nat.pow_le_pow_right (by omega) hij
  unfold hostSize203
  exact min_le_min le_rfl (Nat.mul_le_mul_left _ hpow)

/-- Cardinal of the canonical prefix: the capped size. -/
theorem card_hostZ203 (kf : ℕ) (A : Finset ℤ) (i : ℕ) :
    (hostZ203 kf A i).card = hostSize203 kf A i := by
  have h := hostTop203_card A (hostSize203 kf A i)
  show (hostTop203 A (hostSize203 kf A i)).card = hostSize203 kf A i
  rw [h]
  exact min_eq_left (min_le_left _ _)

/-- Uncapped cardinal for `i ≤ t` under
`2 * D63 kf * (Q63 kf (Real.log A.card))^t ≤ A.card`. -/
theorem card_hostZ203_of_pow_le {kf t : ℕ} (A : Finset ℤ) (hk : 1 ≤ kf)
    (htle : 2 * Sub63QDChoice.D63 kf
      * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ t ≤ A.card)
    {i : ℕ} (hi : i ≤ t) :
    (hostZ203 kf A i).card = 2 * Sub63QDChoice.D63 kf
      * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i := by
  have hQ : 2 ≤ Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) :=
    Sub63QDChoice.two_le_Q63 (k := kf) (x := Real.log (A.card : ℝ)) hk
  have hpow : (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i
      ≤ (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ t :=
    Nat.pow_le_pow_right (by omega) hi
  have hle : 2 * Sub63QDChoice.D63 kf
        * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i ≤ A.card :=
    le_trans (Nat.mul_le_mul_left _ hpow) htle
  rw [card_hostZ203]
  unfold hostSize203
  exact min_eq_right hle

/-! ## Part 2: the host prefix family predicate -/

/-- **Arbitrary-host prefix family at scale `kf`, through stage `t`.**
Fields: `Z i ⊆ A` for all `i`; nesting `Z i ⊆ Z (i+1)` for all `i`
(the actual `PrefixFamily` field direction); upward closure in `A`;
exact cards `(Z i).card = 2 * D63 kf * (Q63 kf (Real.log A.card))^i`
for `i ≤ t`. The first three fields are exactly
`Sub42PrefixBridge.PrefixFamily A Z`. -/
def HostPrefixFamily203 (kf : ℕ) (A : Finset ℤ) (Z : ℕ → Finset ℤ)
    (t : ℕ) : Prop :=
  (∀ i, Z i ⊆ A) ∧
  (∀ i, Z i ⊆ Z (i + 1)) ∧
  (∀ i, ∀ a ∈ Z i, ∀ b ∈ A, a ≤ b → b ∈ Z i) ∧
  (∀ i, i ≤ t → (Z i).card = 2 * Sub63QDChoice.D63 kf
    * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i)

/-- A `HostPrefixFamily203` is a `PrefixFamily` (first three fields). -/
theorem hostPrefixFamily203_toPrefixFamily {kf : ℕ} {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {t : ℕ} (h : HostPrefixFamily203 kf A Z t) :
    Sub42PrefixBridge.PrefixFamily A Z :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Step inclusion in Sub80 shape: `Z (i-1) ⊆ Z i` for `0 < i ≤ t`. -/
theorem hostPrefixFamily203_step {kf : ℕ} {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {t i : ℕ} (h : HostPrefixFamily203 kf A Z t)
    (hi0 : 0 < i) (_hit : i ≤ t) : Z (i - 1) ⊆ Z i := by
  have hstep := h.2.1 (i - 1)
  rwa [Nat.sub_add_cancel hi0] at hstep

/-- Nesting at all distances: `Z i ⊆ Z j` for `i ≤ j`. -/
theorem hostPrefixFamily203_mono {kf : ℕ} {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {t i j : ℕ} (h : HostPrefixFamily203 kf A Z t)
    (hij : i ≤ j) : Z i ⊆ Z j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact fun _ hx => hx
  | succ d ih =>
      have hstep := h.2.1 (i + d)
      rw [show i + (d + 1) = i + d + 1 by ring]
      exact ih.trans hstep

/-- Cardinal formula in Sub80 shape (`0 < i ≤ t`). -/
theorem hostPrefixFamily203_card_of_pos {kf : ℕ} {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {t i : ℕ} (h : HostPrefixFamily203 kf A Z t)
    (_hi0 : 0 < i) (hit : i ≤ t) :
    (Z i).card = 2 * Sub63QDChoice.D63 kf
      * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i :=
  h.2.2.2 i hit

/-- **Core construction.** The canonical family `hostZ203 kf A`
(largest `2 * D63 kf * (Q63 kf (Real.log A.card))^i` elements of `A`
for `i ≤ t`) is a `HostPrefixFamily203`. -/
theorem hostPrefixFamily203_hostZ203 {kf t : ℕ} (A : Finset ℤ)
    (hk : 1 ≤ kf)
    (htle : 2 * Sub63QDChoice.D63 kf
      * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ t ≤ A.card) :
    HostPrefixFamily203 kf A (hostZ203 kf A) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact hostTop203_subset A _
  · intro i
    exact hostTop203_mono (hostSize203_mono A hk (Nat.le_succ i))
  · intro i
    exact hostTop203_upwardClosed
  · intro i hi
    exact card_hostZ203_of_pow_le A hk htle hi

/-- **Existence for an arbitrary host.** For every positive finite
`A : Finset ℤ`, `1 ≤ kf`, and `t` with
`2 * D63 kf * (Q63 kf (Real.log A.card))^t ≤ A.card`, some `Z` carries
`HostPrefixFamily203 kf A Z t`. (Positivity is unused: the construction
needs only `1 ≤ kf` for `Q63 ≥ 2`.) -/
theorem exists_hostPrefixFamily203 {A : Finset ℤ}
    (_hApos : ∀ a ∈ A, 0 < a) {kf t : ℕ} (hk : 1 ≤ kf)
    (htle : 2 * Sub63QDChoice.D63 kf
      * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ t ≤ A.card) :
    ∃ Z : ℕ → Finset ℤ, HostPrefixFamily203 kf A Z t :=
  ⟨hostZ203 kf A, hostPrefixFamily203_hostZ203 A hk htle⟩

/-- Maximal stage count version (Sub80's `t`-existence shape): from
`2 * D63 kf ≤ A.card` get `t` with
`2 * D63 kf * Q^t ≤ A.card < 2 * D63 kf * Q^(t+1)` and the canonical
host family through stage `t`. -/
theorem exists_stageCount_and_hostPrefixFamily203 {A : Finset ℤ}
    (_hApos : ∀ a ∈ A, 0 < a) {kf : ℕ} (hk : 1 ≤ kf)
    (hge : 2 * Sub63QDChoice.D63 kf ≤ A.card) :
    ∃ t : ℕ, 2 * Sub63QDChoice.D63 kf
        * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ t ≤ A.card ∧
      A.card < 2 * Sub63QDChoice.D63 kf
        * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ (t + 1) ∧
      HostPrefixFamily203 kf A (hostZ203 kf A) t := by
  obtain ⟨t, htle, htgt⟩ := exists_stageCount_bounds
    (Sub63QDChoice.one_le_D63 kf)
    (Sub63QDChoice.two_le_Q63 (k := kf) (x := Real.log (A.card : ℝ)) hk) hge
  exact ⟨t, htle, htgt, hostPrefixFamily203_hostZ203 A hk htle⟩

/-! ## Part 3: stage candidate, removed bound, A2 pair -/

/-- Stage candidate at `i` given previously selected `S`: same formula
as `Sub42PrefixBridge.stageCandidate`. -/
def stageCandidate203 (Z : ℕ → Finset ℤ) (i : ℕ) (S : Finset ℤ) :
    Finset ℤ :=
  Z i \ (Z (i - 1) ∪ (Z (i - 1) - S))

theorem stageCandidate203_eq (Z : ℕ → Finset ℤ) (i : ℕ) (S : Finset ℤ) :
    stageCandidate203 Z i S = Sub42PrefixBridge.stageCandidate Z i S := rfl

theorem mem_stageCandidate203 {Z : ℕ → Finset ℤ} {i : ℕ} {S : Finset ℤ}
    {x : ℤ} :
    x ∈ stageCandidate203 Z i S ↔
      x ∈ Z i ∧ x ∉ Z (i - 1) ∧ x ∉ Z (i - 1) - S := by
  simp [stageCandidate203]

/-- `stageCandidate203 Z i S ⊆ Z i` (finset difference inside `Z i`). -/
theorem stageCandidate203_subset {Z : ℕ → Finset ℤ} {i : ℕ}
    {S : Finset ℤ} : stageCandidate203 Z i S ⊆ Z i :=
  Finset.sdiff_subset

/-- Successful stage-`i` block, `203` form (same formula in-tree). -/
def StageBlockExists203 (Z : ℕ → Finset ℤ) (k i : ℕ) (S : Finset ℤ) :
    Prop :=
  ∃ B : Finset ℤ, B.card = k ∧ B ⊆ stageCandidate203 Z i S ∧
    Sub42PrefixBridge.SumFreeWrt B (Z i)

theorem stageBlockExists203_eq {Z : ℕ → Finset ℤ} {k i : ℕ}
    {S : Finset ℤ} :
    StageBlockExists203 Z k i S ↔
      Sub42PrefixBridge.StageBlockExists Z k i S := Iff.rfl

/-- **Removed bound (explicit hypothesis; see the gap note in the file
header).** In-tree for `A = Icc 1 n` this is
`Sub49StageCardinals.removed_le_two_mul_of_Icc`; for arbitrary positive
`A` it is assumed here, not proved. -/
def RemovedBound203 (Z : ℕ → Finset ℤ) (t : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
    (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))).card ≤ 2 * (Z (i - 1)).card

/-- **A2 pair for a host prefix family.** Under `RemovedBound203`,
the near-ambient bound and `D63 kf ≤ |stageCandidate203 Z i S|` hold
at every `0 < i ≤ t`, `S ⊆ Z (i-1)` sum-free w.r.t. `A` — Sub80's A2
second component with `D := D63 kf`, `Q := Q63 kf (Real.log A.card)`
(the `4 * kf^29 ≤ Q` input is `Sub63QDChoice.four_mul_pow_le_Q63`). -/
theorem stageCandidate203_A2_pair {kf t : ℕ} {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} (hk : 1 ≤ kf)
    (hZ : HostPrefixFamily203 kf A Z t) (hrem : RemovedBound203 Z t) :
    (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        ((Z i).card : ℝ) ≤
          (1 + 1 / (kf : ℝ) ^ 29) *
            ((stageCandidate203 Z i S).card : ℝ)) ∧
      (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        Sub63QDChoice.D63 kf ≤ (stageCandidate203 Z i S).card) := by
  have hQ : 2 ≤ Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) :=
    Sub63QDChoice.two_le_Q63 (k := kf) (x := Real.log (A.card : ℝ)) hk
  have hQk : 4 * (kf : ℝ) ^ 29
      ≤ (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) : ℝ) :=
    Sub63QDChoice.four_mul_pow_le_Q63 (k := kf)
      (x := Real.log (A.card : ℝ)) hk
  exact Sub49StageCardinals.stageCandidate_A2_of_card_eq_pow hk hQ hQk
    (fun i hi => hZ.2.2.2 i hi)
    (fun i hi0 hit => hostPrefixFamily203_step hZ hi0 hit) hrem

/-! ## Part 4: ThresholdData from a failure stage, and the greedy package -/

/-- **ThresholdData from an explicit failure stage.** Given positivity
of `A`, a host prefix family, `hkbig`, a stage `i > 0` with
`Sfail ⊆ Z (i-1)` sum-free w.r.t. `A`, the near-ambient bound and
`D63 kf ≤ |stageCandidate203 Z i Sfail|` at that stage, and failure of
stage selection (`¬StageBlockExists203`), there is `d` with
`ThresholdData kf (stageCandidate203 Z i Sfail) (Z i) d`. The
threshold hypothesis of Sub47's glue is discharged by
`Sub63QDChoice.threshold_le_D63`. -/
theorem thresholdData203_of_stageFailure {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {kf t i : ℕ} {Sfail : Finset ℤ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hZ : HostPrefixFamily203 kf A Z t)
    (hkbig : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
      ≤ (kf : ℝ))
    (_hi0 : 0 < i) (_hSsub : Sfail ⊆ Z (i - 1))
    (_hSfree : Sub42PrefixBridge.SumFreeWrt Sfail A)
    (hnear : ((Z i).card : ℝ) ≤
      (1 + 1 / (kf : ℝ) ^ 29) * ((stageCandidate203 Z i Sfail).card : ℝ))
    (hDle : Sub63QDChoice.D63 kf ≤ (stageCandidate203 Z i Sfail).card)
    (hfail : ¬ StageBlockExists203 Z kf i Sfail) :
    ∃ d, Sub39FinalAssembly.ThresholdData kf
      (stageCandidate203 Z i Sfail) (Z i) d := by
  have hZpref := hostPrefixFamily203_toPrefixFamily hZ
  have hDthr := Sub63QDChoice.threshold_le_D63 kf
  have hno : ∀ K ⊆ stageCandidate203 Z i Sfail, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z i :=
    Sub42PrefixBridge.exists_conflict_pair_of_not_stageBlockExists hfail
  exact Sub47StageToThreshold.sub47_exists_thresholdData_of_stageData
    hApos (hZpref.1 i) hkbig hDthr rfl rfl hDle hnear hno

/-- **Sub80-analogue package for an arbitrary positive host.**
Under positivity, `HostPrefixFamily203`, `1 ≤ kf`, `hkbig`, the real
sum-free bound `hMboundReal`, `A1 : T < kf * t`, `Mr < T`, and the
explicit `RemovedBound203 Z t`, greedy selection must fail at some
stage `i ≤ t`, and at the failure stage `Sfail`:
`ThresholdData kf (stageCandidate203 Z i Sfail) (Z i) d` holds for
some `d`, with `D63 kf ≤ |stageCandidate203 Z i Sfail|` and the
near-ambient bound retained. -/
theorem exists_thresholdData203_of_Mr_lt {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {kf t : ℕ} {T Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hZ : HostPrefixFamily203 kf A Z t) (hk : 1 ≤ kf)
    (hkbig : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
      ≤ (kf : ℝ))
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (A1 : T < ((kf * t : ℕ) : ℝ))
    (hrem : RemovedBound203 Z t) (hlt : Mr < T) :
    ∃ i Sfail d, 0 < i ∧ i ≤ t ∧ Sfail ⊆ Z (i - 1) ∧
      Sub42PrefixBridge.SumFreeWrt Sfail A ∧
      ¬ StageBlockExists203 Z kf i Sfail ∧
      Sub63QDChoice.D63 kf ≤ (stageCandidate203 Z i Sfail).card ∧
      ((Z i).card : ℝ) ≤
        (1 + 1 / (kf : ℝ) ^ 29) *
          ((stageCandidate203 Z i Sfail).card : ℝ) ∧
      Sub39FinalAssembly.ThresholdData kf
        (stageCandidate203 Z i Sfail) (Z i) d := by
  have hZpref := hostPrefixFamily203_toPrefixFamily hZ
  obtain ⟨hA2near, hA2D⟩ := stageCandidate203_A2_pair hk hZ hrem
  have hfree_empty : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ) A := by
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  have hMr_nonneg : (0 : ℝ) ≤ Mr := by
    have h0 := hMboundReal ∅ (Finset.empty_subset A) hfree_empty
    simpa using h0
  set Mnat : ℕ := Nat.floor Mr with hMnat
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → S.card ≤ Mnat := by
    intro S hS hfree
    rw [hMnat]
    exact Nat.le_floor (hMboundReal S hS hfree)
  have hMnat_le_Mr : (Mnat : ℝ) ≤ Mr := by
    rw [hMnat]
    exact Nat.floor_le hMr_nonneg
  have hlt_nat : (Mnat : ℝ) < T := lt_of_le_of_lt hMnat_le_Mr hlt
  rcases Sub42PrefixBridge.greedy_or_stageFailure hApos hZpref t with
    ⟨S, hScard, hSfree, hSsub⟩ |
    ⟨i, Sfail, hi0, hit, hSsub, hSfree, hfail⟩
  · exfalso
    have hsubA : S ⊆ A := hSsub.trans (hZpref.1 t)
    have hle : S.card ≤ Mnat := hMbound S hsubA hSfree
    rw [hScard] at hle
    have hleR : ((kf * t : ℕ) : ℝ) ≤ (Mnat : ℝ) := by exact_mod_cast hle
    linarith
  · obtain ⟨d, hd⟩ := thresholdData203_of_stageFailure hApos hZ hkbig hi0
      hSsub hSfree (hA2near i hi0 hit Sfail hSsub hSfree)
      (hA2D i hi0 hit Sfail hSsub hSfree) hfail
    exact ⟨i, Sfail, d, hi0, hit, hSsub, hSfree, hfail,
      hA2D i hi0 hit Sfail hSsub hSfree,
      hA2near i hi0 hit Sfail hSsub hSfree, hd⟩

/-- **Canonical-host package.** For the constructed family
`Z = hostZ203 kf A` (under
`2 * D63 kf * (Q63 kf (Real.log A.card))^t ≤ A.card`), the same
conclusion as `exists_thresholdData203_of_Mr_lt`, with
`RemovedBound203 (hostZ203 kf A) t` as the explicit remaining
hypothesis. -/
theorem exists_thresholdData203_canonical {A : Finset ℤ} {kf t : ℕ}
    {T Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a) (hk : 1 ≤ kf)
    (hkbig : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
      ≤ (kf : ℝ))
    (htle : 2 * Sub63QDChoice.D63 kf
      * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ t ≤ A.card)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (A1 : T < ((kf * t : ℕ) : ℝ))
    (hrem : RemovedBound203 (hostZ203 kf A) t) (hlt : Mr < T) :
    ∃ i Sfail d, 0 < i ∧ i ≤ t ∧ Sfail ⊆ hostZ203 kf A (i - 1) ∧
      Sub42PrefixBridge.SumFreeWrt Sfail A ∧
      ¬ StageBlockExists203 (hostZ203 kf A) kf i Sfail ∧
      Sub63QDChoice.D63 kf
        ≤ (stageCandidate203 (hostZ203 kf A) i Sfail).card ∧
      ((hostZ203 kf A i).card : ℝ) ≤
        (1 + 1 / (kf : ℝ) ^ 29) *
          ((stageCandidate203 (hostZ203 kf A) i Sfail).card : ℝ) ∧
      Sub39FinalAssembly.ThresholdData kf
        (stageCandidate203 (hostZ203 kf A) i Sfail) (hostZ203 kf A i) d :=
  exists_thresholdData203_of_Mr_lt hApos
    (hostPrefixFamily203_hostZ203 A hk htle) hk hkbig hMboundReal A1
    hrem hlt

/-! ## Part 5: arbitrary-host A1 + A2 at `kf = ⌊oneThirteenthScale (log |A|)⌋₊`

The Sub171 difference-interval argument (`abs_sub_lt_card171`) does **not**
port to arbitrary `A`: two elements of an upward-closed `T ⊆ A` can differ
by more than `|T|` (the integers between them need not lie in `A`). A2 is
proved instead by per-`s` translation counting:
`|Z i ∩ (Z (i-1) ∪ (Z (i-1) - S))| ≤ (1 + |S|) * |Z (i-1)|`, since for fixed
`s`, `z ↦ z + s` injects `(T - s) ∩ Z i` into `T`. With
`|S| ≤ Mr < c * kf * (x / log x)` and `Q63 kf x ≥ 4 * kf^29 * (kf * x + 1)`,
this gives the near-ambient bound and `D63 kf ≤ |stageCandidate|`. -/

/-- Sub171's `abs_sub_lt_card171` does not port to arbitrary hosts:
`T = A = {0, 100}` is upward-closed in `A`, but `|0 - 100| = 100 ≮ 2 = |T|`. -/
theorem not_abs_sub_lt_card_of_upwardClosed_host203 :
    ¬ ∀ (A T : Finset ℤ), T ⊆ A →
      (∀ t ∈ T, ∀ y ∈ A, t ≤ y → y ∈ T) →
      ∀ a ∈ T, ∀ b ∈ T, |a - b| < ((T.card : ℕ) : ℤ) := by
  intro h
  have hup : ∀ t ∈ ({0, 100} : Finset ℤ), ∀ y ∈ ({0, 100} : Finset ℤ),
      t ≤ y → y ∈ ({0, 100} : Finset ℤ) := by
    intro t _ y hy _
    exact hy
  have h2 := h ({0, 100} : Finset ℤ) ({0, 100} : Finset ℤ)
    (by intro x hx; exact hx) hup 0 (by simp) 100 (by simp)
  have hcard : ({0, 100} : Finset ℤ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  rw [hcard] at h2
  norm_num at h2

/-- **Translation counting (the portable removed bound).**
`|Z i ∩ (Z (i-1) ∪ (Z (i-1) - S))| ≤ (1 + |S|) * |Z (i-1)|` for arbitrary
`Z`, `S`: the `(T - S) ∩ Z i` piece is covered by the `|S|` translates of
`T`, each of card `≤ |T|` via injectivity of `b ↦ b - s`. -/
theorem card_removed_le_mul203 {Z : ℕ → Finset ℤ} {i : ℕ} {S : Finset ℤ} :
    (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))).card
      ≤ (1 + S.card) * (Z (i - 1)).card := by
  classical
  have hsub : Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S)) ⊆
      Z (i - 1) ∪
        (S.biUnion (fun s => ((Z (i - 1)).image (fun b => b - s)) ∩ Z i)) := by
    intro y hy
    rw [Finset.mem_inter] at hy
    rcases Finset.mem_union.mp hy.2 with hyT | hyD
    · exact Finset.mem_union_left _ hyT
    · obtain ⟨b, hb, s, hs, hbs⟩ := Finset.mem_sub.mp hyD
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩)
      rw [Finset.mem_inter]
      exact ⟨Finset.mem_image.mpr ⟨b, hb, hbs⟩, hy.1⟩
  have hpiece : ∀ s : ℤ,
      (((Z (i - 1)).image (fun b => b - s)) ∩ Z i).card
        ≤ (Z (i - 1)).card := by
    intro s
    calc (((Z (i - 1)).image (fun b => b - s)) ∩ Z i).card
        ≤ ((Z (i - 1)).image (fun b => b - s)).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = (Z (i - 1)).card :=
          Finset.card_image_of_injective _ (fun a b hab => by
            have h : a - s = b - s := hab
            linarith)
  calc (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))).card
      ≤ (Z (i - 1) ∪
          (S.biUnion (fun s => ((Z (i - 1)).image (fun b => b - s)) ∩ Z i))).card :=
        Finset.card_le_card hsub
    _ ≤ (Z (i - 1)).card +
          (S.biUnion (fun s => ((Z (i - 1)).image (fun b => b - s)) ∩ Z i)).card :=
        Finset.card_union_le _ _
    _ ≤ (Z (i - 1)).card + S.card * (Z (i - 1)).card :=
        Nat.add_le_add_left
          (Finset.card_biUnion_le_card_mul S _ _ (fun s _ => hpiece s)) _
    _ = (1 + S.card) * (Z (i - 1)).card := by ring

/-- Cover form: `|Z i| ≤ |stageCandidate203 Z i S| + |removed|`. -/
theorem card_le_card_stageCandidate203_add_removed {Z : ℕ → Finset ℤ}
    {i : ℕ} {S : Finset ℤ} :
    (Z i).card ≤ (stageCandidate203 Z i S).card +
      (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))).card := by
  have hcover : Z i ⊆ stageCandidate203 Z i S ∪
      (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S))) := by
    intro x hx
    by_cases hx2 : x ∈ Z (i - 1) ∪ (Z (i - 1) - S)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩)
    · refine Finset.mem_union_left _ (mem_stageCandidate203.mpr ⟨hx, ?_, ?_⟩)
      · exact fun h => hx2 (Finset.mem_union_left _ h)
      · exact fun h => hx2 (Finset.mem_union_right _ h)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (stageCandidate203 Z i S)
    (Z i ∩ (Z (i - 1) ∪ (Z (i - 1) - S)))
  omega

/-- **A2 pair for a host prefix family, via the `|S|` bound.**
Under `|S| ≤ Mr < c * kf * (log|A| / log log|A|)` for sum-free `S ⊆ A`
(from `hMboundReal`), `c ≤ 1`, `0 < log|A|`, `1 ≤ log log|A|`: at every
`0 < i ≤ t`, `S ⊆ Z (i-1)` sum-free w.r.t. `A`, the near-ambient bound
`|Z i| ≤ (1 + kf^-29) |stageCandidate203 Z i S|` and
`D63 kf ≤ |stageCandidate203 Z i S|` hold. No `RemovedBound203`
(`≤ 2|Z (i-1)|`) is assumed — that bound is false for arbitrary hosts;
the proof uses `card_removed_le_mul203` and
`Q63 kf x ≥ 4 * kf^29 * (kf * x + 1)`. -/
theorem stageCandidate203_A2_pair_of_Mr_lt {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {kf t : ℕ} {c Mr : ℝ} (hk : 1 ≤ kf)
    (hZ : HostPrefixFamily203 kf A Z t) (hc : c ≤ 1)
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * ((kf : ℝ) *
      (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ)))))
    (hypos : 0 < Real.log (A.card : ℝ))
    (hlogy1 : 1 ≤ Real.log (Real.log (A.card : ℝ))) :
    (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        ((Z i).card : ℝ) ≤
          (1 + 1 / (kf : ℝ) ^ 29) *
            ((stageCandidate203 Z i S).card : ℝ)) ∧
      (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
        Sub42PrefixBridge.SumFreeWrt S A →
        Sub63QDChoice.D63 kf ≤ (stageCandidate203 Z i S).card) := by
  have hD1 : 1 ≤ Sub63QDChoice.D63 kf := Sub63QDChoice.one_le_D63 kf
  have hQ2 : 2 ≤ Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) :=
    Sub63QDChoice.two_le_Q63 (k := kf) (x := Real.log (A.card : ℝ)) hk
  have hK1 : (1 : ℝ) ≤ (kf : ℝ) ^ 29 := one_le_pow₀ (by exact_mod_cast hk)
  have hKpos : (0 : ℝ) < (kf : ℝ) ^ 29 := lt_of_lt_of_le zero_lt_one hK1
  have hlogypos : (0 : ℝ) < Real.log (Real.log (A.card : ℝ)) :=
    lt_of_lt_of_le zero_lt_one hlogy1
  have hQge : 4 * (kf : ℝ) ^ 29 * ((kf : ℝ) * Real.log (A.card : ℝ) + 1)
      ≤ (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) : ℝ) := by
    have hceil : (kf : ℝ) * Real.log (A.card : ℝ)
        ≤ (kf : ℝ) * (Nat.ceil (Real.log (A.card : ℝ)) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
    have h1 : 4 * (kf : ℝ) ^ 29 * ((kf : ℝ) * Real.log (A.card : ℝ) + 1)
        ≤ 4 * (kf : ℝ) ^ 29 *
          ((kf : ℝ) * (Nat.ceil (Real.log (A.card : ℝ)) : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hceil]
    have h2 : 4 * (kf : ℝ) ^ 29 *
          ((kf : ℝ) * (Nat.ceil (Real.log (A.card : ℝ)) : ℝ) + 1)
        ≤ (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) : ℝ) := by
      unfold Sub63QDChoice.Q63
      exact Nat.le_ceil _
    exact le_trans h1 h2
  have hstage : ∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ, S ⊆ Z (i - 1) →
      Sub42PrefixBridge.SumFreeWrt S A →
      (((Z i).card : ℝ) ≤
        (1 + 1 / (kf : ℝ) ^ 29) *
          ((stageCandidate203 Z i S).card : ℝ)) ∧
        (Sub63QDChoice.D63 kf ≤ (stageCandidate203 Z i S).card) := by
    intro i hi0 hit S hSsub hSfree
    have ha : (Z i).card = 2 * Sub63QDChoice.D63 kf *
        (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i :=
      hZ.2.2.2 i hit
    have hb : (Z (i - 1)).card = 2 * Sub63QDChoice.D63 kf *
        (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ (i - 1) :=
      hZ.2.2.2 (i - 1) (by omega)
    have haQ : (Z i).card =
        (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) * (Z (i - 1)).card := by
      rw [ha, hb]
      have hpow : (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ i
          = (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)))
            * (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ))) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ']
      rw [hpow]
      ring
    have hbposN : 0 < (Z (i - 1)).card := by
      rw [hb]
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
        (Nat.pow_pos (by omega))
    have hSle : (S.card : ℝ) ≤ Mr :=
      hMboundReal S (hSsub.trans (hZ.1 _)) hSfree
    have hdivle : Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ))
        ≤ Real.log (A.card : ℝ) := by
      rw [div_le_iff₀ hlogypos]
      exact le_mul_of_one_le_right hypos.le hlogy1
    have hSlt : (S.card : ℝ) < (kf : ℝ) * Real.log (A.card : ℝ) := by
      have h1 : c * ((kf : ℝ) *
            (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ))))
          ≤ (kf : ℝ) * Real.log (A.card : ℝ) := by
        calc c * ((kf : ℝ) *
              (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ))))
            ≤ 1 * ((kf : ℝ) * Real.log (A.card : ℝ)) :=
              mul_le_mul hc
                (mul_le_mul_of_nonneg_left hdivle (Nat.cast_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _)
                  (div_nonneg hypos.le hlogypos.le)) zero_le_one
          _ = (kf : ℝ) * Real.log (A.card : ℝ) := one_mul _
      exact lt_of_le_of_lt hSle (lt_of_lt_of_le hlt h1)
    have hrK : (1 + (S.card : ℝ)) * ((kf : ℝ) ^ 29 + 1)
        ≤ (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) : ℝ) := by
      have hkfy_nn : (0 : ℝ) ≤ (kf : ℝ) * Real.log (A.card : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) hypos.le
      have hstep1 : (1 + (S.card : ℝ)) * ((kf : ℝ) ^ 29 + 1)
          ≤ (2 * ((kf : ℝ) * Real.log (A.card : ℝ) + 1)) *
            ((kf : ℝ) ^ 29 + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [hSlt.le, hkfy_nn]
      have hstep2 : (2 * ((kf : ℝ) * Real.log (A.card : ℝ) + 1)) *
            ((kf : ℝ) ^ 29 + 1)
          ≤ 4 * (kf : ℝ) ^ 29 * ((kf : ℝ) * Real.log (A.card : ℝ) + 1) := by
        have e1 : (2 * ((kf : ℝ) * Real.log (A.card : ℝ) + 1)) *
              ((kf : ℝ) ^ 29 + 1)
            = ((kf : ℝ) * Real.log (A.card : ℝ) + 1) *
              (2 * ((kf : ℝ) ^ 29 + 1)) := by ring
        have e2 : (4 * (kf : ℝ) ^ 29 *
              ((kf : ℝ) * Real.log (A.card : ℝ) + 1))
            = ((kf : ℝ) * Real.log (A.card : ℝ) + 1) *
              (4 * (kf : ℝ) ^ 29) := by ring
        rw [e1, e2]
        apply mul_le_mul_of_nonneg_left _ (by linarith [hkfy_nn])
        linarith [hK1]
      exact le_trans hstep1 (le_trans hstep2 hQge)
    have hcoverR : ((Z i).card : ℝ)
        ≤ ((stageCandidate203 Z i S).card : ℝ)
          + (1 + (S.card : ℝ)) * ((Z (i - 1)).card : ℝ) := by
      have hnat := card_le_card_stageCandidate203_add_removed
        (Z := Z) (i := i) (S := S)
      have hrem := card_removed_le_mul203 (Z := Z) (i := i) (S := S)
      have hnat2 : (Z i).card ≤ (stageCandidate203 Z i S).card +
          (1 + S.card) * (Z (i - 1)).card :=
        le_trans hnat (Nat.add_le_add_left hrem _)
      have hcast : (((Z i).card : ℕ) : ℝ)
          ≤ (((stageCandidate203 Z i S).card +
            (1 + S.card) * (Z (i - 1)).card : ℕ) : ℝ) := by
        exact_mod_cast hnat2
      push_cast at hcast
      exact hcast
    have haR : ((Z i).card : ℝ) =
        (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) : ℝ) *
          ((Z (i - 1)).card : ℝ) := by
      exact_mod_cast haQ
    have hbposR : (0 : ℝ) < ((Z (i - 1)).card : ℝ) := by exact_mod_cast hbposN
    set b : ℝ := ((Z (i - 1)).card : ℝ) with hbdef
    set cc : ℝ := ((stageCandidate203 Z i S).card : ℝ) with hcdef
    set Qr : ℝ := (Sub63QDChoice.Q63 kf (Real.log (A.card : ℝ)) : ℝ) with hQrdef
    set K : ℝ := (kf : ℝ) ^ 29 with hKdef
    set r : ℝ := 1 + (S.card : ℝ) with hrdef
    have hrnn : (0 : ℝ) ≤ r := by
      show (0 : ℝ) ≤ 1 + (S.card : ℝ)
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
    have hK1' : (1 : ℝ) ≤ K := hK1
    have hKpos' : (0 : ℝ) < K := hKpos
    have hrK' : r * (K + 1) ≤ Qr := hrK
    have hQr2 : (2 : ℝ) ≤ Qr := by
      rw [hQrdef]
      exact_mod_cast hQ2
    have hQr_rnn : (0 : ℝ) ≤ Qr - r := by
      have h1 : r ≤ r * (K + 1) :=
        le_mul_of_one_le_right hrnn (by linarith [hK1'])
      linarith [hrK', h1]
    have hQr_r1 : (1 : ℝ) ≤ Qr - r := by
      have h2r : 2 * r ≤ r * (K + 1) := by
        rw [mul_comm 2 r]
        exact mul_le_mul_of_nonneg_left (by linarith [hK1'] : (2 : ℝ) ≤ K + 1) hrnn
      linarith [hrK', h2r, hQr2]
    have hcand_ge : (Qr - r) * b ≤ cc := by
      have e : (Qr - r) * b = Qr * b - r * b := by ring
      linarith [hcoverR, haR, e]
    have hkey : Qr ≤ (1 + 1 / K) * (Qr - r) := by
      have hdiv_eq : (1 + 1 / K : ℝ) = (K + 1) / K := by
        rw [show (K + 1) / K = 1 + 1 / K by
          rw [add_div, div_self hKpos'.ne']]
      rw [hdiv_eq, div_mul_eq_mul_div, le_div_iff₀ hKpos']
      have e1 : (K + 1) * (Qr - r) = (K + 1) * Qr - (K + 1) * r := by ring
      have e2 : (K + 1) * Qr = Qr * K + Qr := by ring
      have hrK2 : (K + 1) * r ≤ Qr := by
        rw [mul_comm]
        exact hrK'
      linarith [e1, e2, hrK2]
    refine ⟨?_, ?_⟩
    · calc ((Z i).card : ℝ) = Qr * b := haR
        _ ≤ (1 + 1 / K) * (Qr - r) * b :=
            mul_le_mul_of_nonneg_right hkey hbposR.le
        _ = (1 + 1 / K) * ((Qr - r) * b) := by ring
        _ ≤ (1 + 1 / K) * cc := by
            apply mul_le_mul_of_nonneg_left hcand_ge
            have hnn : (0 : ℝ) ≤ 1 / K := div_nonneg zero_le_one hKpos'.le
            linarith
    · have hbD : (2 : ℝ) * (Sub63QDChoice.D63 kf : ℝ) ≤ b := by
        have hnat : 2 * Sub63QDChoice.D63 kf ≤ (Z (i - 1)).card := by
          rw [hb]
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        have hcast : ((2 * Sub63QDChoice.D63 kf : ℕ) : ℝ)
            ≤ ((Z (i - 1)).card : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        exact hcast
      have hDnn : (0 : ℝ) ≤ (Sub63QDChoice.D63 kf : ℝ) := Nat.cast_nonneg _
      have hcc : ((Sub63QDChoice.D63 kf : ℕ) : ℝ) ≤ cc := by
        calc ((Sub63QDChoice.D63 kf : ℕ) : ℝ) ≤ b := by
              show ((Sub63QDChoice.D63 kf : ℕ) : ℝ) ≤ ((Z (i - 1)).card : ℝ)
              linarith [hbD, hDnn]
          _ ≤ (Qr - r) * b := le_mul_of_one_le_left hbposR.le hQr_r1
          _ ≤ cc := hcand_ge
      have hcc' : ((Sub63QDChoice.D63 kf : ℕ) : ℝ)
          ≤ ((stageCandidate203 Z i S).card : ℝ) := hcc
      exact_mod_cast hcc'
  exact ⟨fun i hi0 hit S hs hf => (hstage i hi0 hit S hs hf).1,
    fun i hi0 hit S hs hf => (hstage i hi0 hit S hs hf).2⟩

/-- **Maximal stage count at the host scale.** For
`640000 ≤ log |A|` and the Sub61 scale package at `x = log |A|`,
`kf = ⌊oneThirteenthScale x⌋₊`, `D = D63 kf`, `Q = Q63 kf x`: the
maximal `t` with `2 * D * Q^t ≤ |A|` satisfies `|A| < 2 * D * Q^(t+1)`,
`kf ≤ t` (Sub181's `kf_le_t_of_stage181` with `log |A| = x`), and
`(t : ℝ) ≤ kf^300`. -/
theorem exists_stageCount203_host {A : Finset ℤ}
    (hx : 640000 ≤ Real.log (A.card : ℝ))
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale (Real.log (A.card : ℝ))
      ∧ 1 ≤ Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) :
    ∃ t : ℕ, 2 * Sub63QDChoice.D63
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        * (Sub63QDChoice.Q63
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
          (Real.log (A.card : ℝ))) ^ t ≤ A.card ∧
      A.card < 2 * Sub63QDChoice.D63
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        * (Sub63QDChoice.Q63
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
          (Real.log (A.card : ℝ))) ^ (t + 1) ∧
      Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) ≤ t ∧
      (t : ℝ) ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ) ^ 300 ∧
      2 ≤ t := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  obtain ⟨_hkbig, hscale2, _hk1'⟩ := hx61
  have hk2 : 2 ≤ kf := Nat.le_floor hscale2
  have hxpos : (0 : ℝ) < x := by linarith [hx]
  have hlogx2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  have hn : 0 < A.card := by
    by_contra hcon
    have h0 : A.card = 0 := by omega
    rw [h0] at hxdef
    simp at hxdef
    linarith [hx, hxdef]
  have hnR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hn
  have hk_le_scale : (kf : ℝ) ≤ oneThirteenthScale x :=
    Nat.floor_le (oneThirteenthScale_nonneg hxpos hlogxpos.le)
  have hk_le_x : (kf : ℝ) ≤ x :=
    le_trans hk_le_scale (oneThirteenthScale_le_x (by linarith) (by linarith))
  have hthr : oneThirteenthThreshold (1 / 1024) kf ≤ Real.sqrt (Real.exp x) :=
    oneThirteenthThreshold_le_sqrt (C := 1 / 1024) (by norm_num) le_rfl
      hxpos hlogx2 hk1 hk_le_x hk_le_scale
  obtain ⟨_hDthr_q, hD1, hlog2D, hQk29, hQ2, hlogQ100⟩ :=
    Sub63QDChoice.qd63_all hk1 hlogx2 hk_le_x hthr
  have hthr_exp : oneThirteenthThreshold (1 / 1024) kf ≤ Real.exp (x / 2) := by
    rw [Real.exp_half]
    exact hthr
  have h2Dcard : 2 * Sub63QDChoice.D63 kf ≤ A.card := by
    have h := Sub80HHostDischarge.two_mul_D63_le_floor_exp hx hthr_exp
    rw [hxdef, Real.exp_log hnR] at h
    simpa using h
  obtain ⟨t, htle, htgt⟩ := exists_stageCount_bounds hD1 hQ2 h2Dcard
  have hkf13 : (kf : ℝ) ^ 13 * (Real.log x) ^ 9 ≤ x :=
    thirteen_power_mul_le hxpos hk_le_scale hlogxpos
  have hkf_le_t : kf ≤ t :=
    Sub181HtHrep.kf_le_t_of_stage181 hk2 hlogx2 hD1 hQ2 hn
      (by rw [hxdef]; linarith) hlog2D hlogQ100 htgt hkf13
  have hQposR : (0 : ℝ) < (Sub63QDChoice.Q63 kf x : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Sub63QDChoice.Q63 kf x : ℝ) := by
      have hkf29 : (1 : ℝ) ≤ (kf : ℝ) ^ 29 :=
        one_le_pow₀ (by exact_mod_cast hk1)
      linarith [hQk29, hkf29]
    linarith
  have hlogQge1 : (1 : ℝ) ≤ Real.log (Sub63QDChoice.Q63 kf x : ℝ) := by
    rw [Real.le_log_iff_exp_le hQposR]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hkf29 : (1 : ℝ) ≤ (kf : ℝ) ^ 29 :=
      one_le_pow₀ (by exact_mod_cast hk1)
    linarith [hexp1.le, hQk29, hkf29]
  have ht_le_x : (t : ℝ) ≤ x :=
    Sub181HtHrep.t_real_le_of_stage181 hD1 (by omega) hn htle
      (by rw [hxdef, Real.exp_log hnR]) hlogQge1
  have hx300 : x ≤ (kf : ℝ) ^ 300 :=
    Sub181HtHrep.x_le_kf_pow300_181 hxpos hlogxpos hscale2
  exact ⟨t, htle, htgt, hkf_le_t, le_trans ht_le_x hx300,
    le_trans hk2 hkf_le_t⟩

/-- **A1 at the host scale.** For `640000 ≤ log |A|`, the Sub61 scale
package at `x = log |A|`, `0 < c ≤ 1/800`, and `t` with
`|A| < 2 * D63 kf * (Q63 kf x)^(t+1)`: `c * (kf * (x / log x)) < kf * t`
(Sub80's A1 form, via `stageCount_A1_refined` at `c = 1/400` since
`log |A| = x` exactly). -/
theorem host_A1_203 {A : Finset ℤ} {c : ℝ} {t : ℕ}
    (hx : 640000 ≤ Real.log (A.card : ℝ))
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale (Real.log (A.card : ℝ))
      ∧ 1 ≤ Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (htgt : A.card < 2 * Sub63QDChoice.D63
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
      * (Sub63QDChoice.Q63
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        (Real.log (A.card : ℝ))) ^ (t + 1)) :
    c * (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
        * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ))))
      < (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) * t : ℕ)) : ℝ) := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  have hxpos : (0 : ℝ) < x := by linarith [hx]
  have hlogx2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  have hn : 0 < A.card := by
    by_contra hcon
    have h0 : A.card = 0 := by omega
    rw [h0] at hxdef
    simp at hxdef
    linarith [hx, hxdef]
  have hk_le_scale : (kf : ℝ) ≤ oneThirteenthScale x :=
    Nat.floor_le (oneThirteenthScale_nonneg hxpos hlogxpos.le)
  have hk_le_x : (kf : ℝ) ≤ x :=
    le_trans hk_le_scale (oneThirteenthScale_le_x (by linarith) (by linarith))
  have hthr : oneThirteenthThreshold (1 / 1024) kf ≤ Real.sqrt (Real.exp x) :=
    oneThirteenthThreshold_le_sqrt (C := 1 / 1024) (by norm_num) le_rfl
      hxpos hlogx2 hk1 hk_le_x hk_le_scale
  obtain ⟨_hDthr_q, hD1, hlog2D, _hQk29, hQ2, hlogQ100⟩ :=
    Sub63QDChoice.qd63_all hk1 hlogx2 hk_le_x hthr
  have hxlarge : 400 * Real.log x + 8 < x := by
    have h9 := Sub80HHostDischarge.four_hundred_log_add_nine_lt hx
    linarith
  have h400 := stageCount_A1_refined
    (D := Sub63QDChoice.D63 kf) (Q := Sub63QDChoice.Q63 kf x)
    (n := A.card) (t := t) (k := kf) (x := x) (c := (1 / 400 : ℝ))
    hD1 hQ2 hn htgt hxdef.symm hk1 hlogx2 hlogQ100 hlog2D hxlarge
    (by norm_num) le_rfl
  have hfacnn : (0 : ℝ) ≤ (kf : ℝ) * (x / Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hxpos.le hlogxpos.le)
  have hcle := mul_le_mul_of_nonneg_right
    (show c ≤ 1 / 400 by linarith [hc]) hfacnn
  linarith [h400, hcle]

/-- **Arbitrary-host discharge of the `hHost` bundle (Sub80 analogue).**
For positive finite `A` with `640000 ≤ log |A|`, the Sub61 scale package
at `x = log |A|`, `kf = ⌊oneThirteenthScale x⌋₊`, `0 < c ≤ 1/800`, the
real sum-free bound `hMboundReal` over `A`, and `Mr < c * kf * (x/log x)`:
there is a maximal stage count `t` and `Z = hostZ203 kf A` (largest
`2 * D63 kf * (Q63 kf x)^i` elements of `A`) carrying `PrefixFamily A Z`,
the card formula, step inclusions, A1, the A2 pair (near-ambient and
`D63 kf ≤ |stageCandidate Z i S|`, in-tree `stageCandidate` form),
`hkbig`, the threshold bound, `2 ≤ kf`, `htle`/`htgt`, `kf ≤ t`,
`(t : ℝ) ≤ kf^300`, and `2 ≤ t`. -/
theorem sub203_hhost_discharge_host {A : Finset ℤ} {c Mr : ℝ}
    (_hApos : ∀ a ∈ A, 0 < a)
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
    ∃ t : ℕ,
      Sub42PrefixBridge.PrefixFamily A
          (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) ∧
        (∀ i, 0 < i → i ≤ t →
          (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i).card
            = 2 * Sub63QDChoice.D63
                (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
              * (Sub63QDChoice.Q63
                (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
                (Real.log (A.card : ℝ))) ^ i) ∧
        (∀ i, 0 < i → i ≤ t →
          hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A (i - 1)
            ⊆ hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i) ∧
        (c * (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
            * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ))))
          < (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) * t : ℕ)) : ℝ)) ∧
        ((∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ,
            S ⊆ hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            ((hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i).card : ℝ) ≤
              (1 + 1 / (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)) ^ 29) *
                ((Sub42PrefixBridge.stageCandidate
                  (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i S).card : ℝ)) ∧
          (∀ i, 0 < i → i ≤ t → ∀ S : Finset ℤ,
            S ⊆ hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A (i - 1) →
            Sub42PrefixBridge.SumFreeWrt S A →
            Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
              ≤ (Sub42PrefixBridge.stageCandidate
                  (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i S).card)) ∧
        ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)) ∧
        (oneThirteenthThreshold (1 / 1024)
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
          ≤ ((Sub63QDChoice.D63
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) : ℕ) : ℝ)) ∧
        (2 ≤ Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) ∧
        (2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
            * (Sub63QDChoice.Q63
              (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
              (Real.log (A.card : ℝ))) ^ t ≤ A.card) ∧
        (A.card < 2 * Sub63QDChoice.D63
            (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
            * (Sub63QDChoice.Q63
              (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
              (Real.log (A.card : ℝ))) ^ (t + 1)) ∧
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) ≤ t) ∧
        ((t : ℝ) ≤ ((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ) ^ 300) ∧
        (2 ≤ t) := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  have hk2 : 2 ≤ kf := Nat.le_floor hx61.2.1
  have hxpos : (0 : ℝ) < x := by linarith [hx]
  have hlogx2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  obtain ⟨t, htle, htgt, hkf_le_t, ht300, ht2⟩ :=
    exists_stageCount203_host hx hx61
  have hHost := hostPrefixFamily203_hostZ203 A hk1 htle
  have hA1 := host_A1_203 hx hx61 hc0 hc htgt
  have hypos : (0 : ℝ) < Real.log (A.card : ℝ) := by
    rw [← hxdef]
    exact hxpos
  have hlogy1 : 1 ≤ Real.log (Real.log (A.card : ℝ)) := by
    rw [← hxdef]
    linarith [hlogx2]
  have hA2203 := stageCandidate203_A2_pair_of_Mr_lt hk1 hHost
    (le_trans hc (by norm_num : (1 / 800 : ℝ) ≤ 1)) hMboundReal hlt
    hypos hlogy1
  refine ⟨t, hostPrefixFamily203_toPrefixFamily hHost,
    fun i hi0 hit => hostPrefixFamily203_card_of_pos hHost hi0 hit,
    fun i hi0 hit => hostPrefixFamily203_step hHost hi0 hit, hA1, ?_,
    hx61.1, Sub63QDChoice.threshold_le_D63 _, hk2, htle, htgt, hkf_le_t,
    ht300, ht2⟩
  exact hA2203

/-- **ThresholdData at the host scale, with the stage link retained.**
Same hypotheses as `sub203_hhost_discharge_host`: for the maximal `t`
and `Z = hostZ203 kf A`, greedy selection fails at some stage
`i ≤ t` with `Sfail`, giving
`ThresholdData kf (stageCandidate203 Z i Sfail) (Z i) d`,
`D63 kf ≤ |stageCandidate203 Z i Sfail|`, the near-ambient bound, and
`oneThirteenthThreshold (1/1024) kf ≤ |stageCandidate203 Z i Sfail|`. -/
theorem exists_thresholdData203_host {A : Finset ℤ} {c Mr : ℝ}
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
      Sfail ⊆ hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A (i - 1) ∧
      Sub42PrefixBridge.SumFreeWrt Sfail A ∧
      ¬ StageBlockExists203
        (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A)
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) i Sfail ∧
      Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        ≤ (stageCandidate203
          (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i Sfail).card ∧
      ((hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i).card : ℝ) ≤
        (1 + 1 / (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)) ^ 29) *
          ((stageCandidate203
            (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i Sfail).card : ℝ) ∧
      Sub39FinalAssembly.ThresholdData
        (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        (stageCandidate203
          (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i Sfail)
        (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A i) d ∧
      oneThirteenthThreshold (1 / 1024)
          (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))))
        ≤ ((stageCandidate203
          (hostZ203 (Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ)))) A) i Sfail).card : ℝ) := by
  set x : ℝ := Real.log (A.card : ℝ) with hxdef
  set kf : ℕ := Nat.floor (oneThirteenthScale x) with hkfdef
  have hk1 : 1 ≤ kf := hx61.2.2
  have hxpos : (0 : ℝ) < x := by linarith [hx]
  have hlogx2 : 2 ≤ Real.log x := a1_two_le_log_of_640000_le hx
  obtain ⟨t, htle, htgt, _hkf_le_t, _ht300, _ht2⟩ :=
    exists_stageCount203_host hx hx61
  have hHost := hostPrefixFamily203_hostZ203 A hk1 htle
  have hZpref := hostPrefixFamily203_toPrefixFamily hHost
  have hA1 := host_A1_203 hx hx61 hc0 hc htgt
  have hypos : (0 : ℝ) < Real.log (A.card : ℝ) := by
    rw [← hxdef]
    exact hxpos
  have hlogy1 : 1 ≤ Real.log (Real.log (A.card : ℝ)) := by
    rw [← hxdef]
    linarith [hlogx2]
  obtain ⟨hA2near, hA2D⟩ := stageCandidate203_A2_pair_of_Mr_lt hk1 hHost
    (le_trans hc (by norm_num : (1 / 800 : ℝ) ≤ 1)) hMboundReal hlt
    hypos hlogy1
  have hfree_empty : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ) A := by
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  have hMr_nonneg : (0 : ℝ) ≤ Mr := by
    have h0 := hMboundReal ∅ (Finset.empty_subset A) hfree_empty
    simpa using h0
  set Mnat : ℕ := Nat.floor Mr with hMnat
  have hMbound : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → S.card ≤ Mnat := by
    intro S hS hfree
    rw [hMnat]
    exact Nat.le_floor (hMboundReal S hS hfree)
  have hMnat_le_Mr : (Mnat : ℝ) ≤ Mr := by
    rw [hMnat]
    exact Nat.floor_le hMr_nonneg
  have hlt_nat : (Mnat : ℝ) <
      c * (((Nat.floor (oneThirteenthScale (Real.log (A.card : ℝ))) : ℕ) : ℝ)
        * (Real.log (A.card : ℝ) / Real.log (Real.log (A.card : ℝ)))) :=
    lt_of_le_of_lt hMnat_le_Mr hlt
  rcases Sub42PrefixBridge.greedy_or_stageFailure
      (Z := hostZ203 kf A) (k := kf) hApos hZpref t with
    ⟨S, hScard, hSfree, hSsub⟩ |
    ⟨i, Sfail, hi0, hit, hSsub, hSfree, hfail⟩
  · exfalso
    have hsubA : S ⊆ A := hSsub.trans (hZpref.1 t)
    have hle : S.card ≤ Mnat := hMbound S hsubA hSfree
    rw [hScard] at hle
    have hleR : ((kf * t : ℕ) : ℝ) ≤ (Mnat : ℝ) := by exact_mod_cast hle
    linarith [hA1, hlt_nat, hleR]
  · obtain ⟨d, hd⟩ := thresholdData203_of_stageFailure hApos hHost hx61.1
      hi0 hSsub hSfree (hA2near i hi0 hit Sfail hSsub hSfree)
      (hA2D i hi0 hit Sfail hSsub hSfree) hfail
    have hthr_le : oneThirteenthThreshold (1 / 1024) kf
        ≤ ((stageCandidate203 (hostZ203 kf A) i Sfail).card : ℝ) :=
      le_trans (Sub63QDChoice.threshold_le_D63 kf)
        (by exact_mod_cast hA2D i hi0 hit Sfail hSsub hSfree)
    exact ⟨t, i, Sfail, d, htle, htgt, hi0, hit, hSsub, hSfree, hfail,
      hA2D i hi0 hit Sfail hSsub hSfree,
      hA2near i hi0 hit Sfail hSsub hSfree, hd, hthr_le⟩

end Erdos787Analytic.Sub203HostPrefix

#print axioms Erdos787Analytic.Sub203HostPrefix.hostPrefixFamily203_hostZ203
#print axioms Erdos787Analytic.Sub203HostPrefix.exists_hostPrefixFamily203
#print axioms Erdos787Analytic.Sub203HostPrefix.exists_stageCount_and_hostPrefixFamily203
#print axioms Erdos787Analytic.Sub203HostPrefix.stageCandidate203_A2_pair
#print axioms Erdos787Analytic.Sub203HostPrefix.thresholdData203_of_stageFailure
#print axioms Erdos787Analytic.Sub203HostPrefix.exists_thresholdData203_of_Mr_lt
#print axioms Erdos787Analytic.Sub203HostPrefix.exists_thresholdData203_canonical
#print axioms Erdos787Analytic.Sub203HostPrefix.not_abs_sub_lt_card_of_upwardClosed_host203
#print axioms Erdos787Analytic.Sub203HostPrefix.card_removed_le_mul203
#print axioms Erdos787Analytic.Sub203HostPrefix.stageCandidate203_A2_pair_of_Mr_lt
#print axioms Erdos787Analytic.Sub203HostPrefix.exists_stageCount203_host
#print axioms Erdos787Analytic.Sub203HostPrefix.host_A1_203
#print axioms Erdos787Analytic.Sub203HostPrefix.sub203_hhost_discharge_host
#print axioms Erdos787Analytic.Sub203HostPrefix.exists_thresholdData203_host
