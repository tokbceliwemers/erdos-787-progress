import Erdos787Analytic.Sub253UniformHno
import Erdos787Analytic.Sub497Hno
import Erdos787Analytic.Sub498Fibreuni
import Erdos787Analytic.Sub514Freiman
import Erdos787Analytic.Sub517Stanley
import Erdos787Analytic.Sub512Uniform2

/-!
# Sub489 (scratch): the evens obstruction generalized — midpoint-closed sets,
# the conditional `YTransfer253 ((Dd kf)^198)` implication, the full-AP/GAP-line
# constructor, and the exact boundary (Stanley) for GAP-density arguments.

Scratch only: `C:\Temp\opencode\sub489_evens.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub489_evens.lean` (retry once on olean errors).

## Exact setup read in-tree (see the `.md` for line references)

* `ThresholdData kf X Y d` (`TuranConflict.lean:11830-11840`), field 6 `hno`:
  `∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y`. In the
  produced chain (Sub203: `stageCandidate203 Z i Sfail`, `exists_thresholdData203_of_Mr_lt`
  / canonical-host form), `X` is the stage-candidate set and `Y = Z i`.
* `ProducedTuple209` (`Sub209Hp1Prod.lean:598-617`): `Xp ⊆ Y0 ∩ X`, hence
  `Xp ⊆ X`; `X'' ⊆ Xp`; `∀ a ∈ Xp, a + a ∉ Y` (diagonal avoidance);
  `|Xp + Xp| ≤ Dd kf * |Xp|`; `|Xp|/2 ≤ |X''|`.
* Counts (`Sub252MainTerm.lean:78-79`, `Sub253UniformHno.lean:101-107`):
  `intPairCount X A = #{(a,b) ∈ A² : a + b ∈ X.image (z ↦ z + z)}`
  (ordered, diagonal included);
  `yPairCount253 A Y = #{(a,b) ∈ A² : a ≠ b ∧ a + b ∈ Y}` (ordered, distinct);
  `YTransfer253 X'' Y L := ∀ A ⊆ X'', yPairCount253 A Y ≤ L * intPairCount X'' A`.
* Sub497 `yPair_not_good484`: at a produced tuple a `Y`-pair in `X''` is never
  a good pair (`f a + f b ∉ 2S`), by Freiman reversibility + diagonal avoidance.
  In ℤ terms (§0 below): a distinct `Y`-pair of `X''` has midpoint outside `X''`.

## What is proved here

* §1 Evens lemma, generalized (`false_of_midpointClosed489`): a uniform-parity
  `K ⊆ Xp`, `|K| = kf`, all of whose same-parity pair midpoints lie in `Xp`,
  contradicts `hno` on `X ⊇ Xp` + diagonal avoidance on `Xp`. Hence no such
  `K` of size `≥ kf` exists at a produced tuple (`no_large_midpointClosed_produced489`).
* §2 Small branch (`yTransfer_of_card_le489`): if `|X''| ≤ L` then
  `YTransfer253 X'' Y L`, since `yPairCount ≤ |A|² ≤ |A| · intPairCount`
  (diagonal pairs) `≤ L · intPairCount`.
* §3 Conditional implication (`yTransfer_of_largeMidpointClosed489`,
  `yTransfer_produced_of_large489`, Freiman package `yTransfer_of_freiman488489`):
  `YTransfer253` at loss `(Dd kf)^198` follows if every `A ⊆ X''` with
  `|A| > (Dd kf)^198` contains a uniform-parity midpoint-closed `K ⊆ A` of
  size `≥ kf` (closed w.r.t. `X''`). **Boundary warning (proved in §1):**
  this hypothesis, combined with `hno` + diagonal avoidance, implies there is
  no `A ⊆ X''` with `|A| > (Dd kf)^198` at all; so in the large produced
  branch the hypothesis is *false*, and the implication is a boundary
  reduction, not an attackable existence claim. The evens mechanism kills
  candidate hosts containing such a `K` (Sub517's holed interval); it does
  not by itself prove transfer for a produced `X''` (which has no such `K`).
* §4 Full-AP constructor (`exists_midpointClosed_of_fullAP489`): a full
  arithmetic progression `x0 + j·d ∈ X''` (`d ≠ 0`) of length `≥ 2kf - 1`
  yields a midpoint-closed uniform-parity `K` (the even-index points).
  A GAP coordinate line is this constructor with `x0` the fixed-coordinate
  base point and `d` the coordinate step; the needed input is *every* line
  point in `X''`, not density in the box.
* §5 Dichotomy at produced tuples (`yTransfer_of_freiman_dichotomy489`,
  modulo `FreimanDimLemma488` of Sub514): small `X''`, or a full AP line,
  or the equidistribution/transfer disjunct — the first gives transfer by
  §2, the second is impossible by §1/§4, so transfer reduces exactly to
  the third disjunct `YTransfer253 X'' Y ((Dd kf)^198)`. The Freiman datum
  itself is produced by `exists_gapData_of_produced489`
  (`Sub514Freiman.freimanZ_loss_le_Dd198_488` at doubling `2·Dd kf`).
* §6 Boundary counterexample (`no_pair_midpointClosed_stanley489`): the
  Stanley integer sets `{(n : ℤ) : n ∈ stanley487 m}` lie in the interval
  GAP box `[0, 3^m - 1]` with `|box|/|S| = (3/2)^m`, yet contain *no*
  uniform-parity midpoint-closed pair at all (3-AP-freeness,
  `Sub512Uniform2.stanley487_ap_free`). GAP containment + box density alone
  therefore does not supply a midpoint-closed `K`; a full line/AP in `X''`
  (or the equidistribution input of §5) is the exact missing content.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub518Evens

set_option maxRecDepth 8192

/-! ## §0. Produced chain and count specifications (quoted) -/

/-- **Produced chain**: at a produced tuple, `X'' ⊆ Xp ⊆ X`, diagonal
avoidance holds on `Xp`, and `hno` holds on `X` (the stage-candidate set,
`ThresholdData` field 6, extracted by `Sub490Weighted.hno_of_threshold483`). -/
theorem produced_chain489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    X'' ⊆ Xp ∧ Xp ⊆ X ∧ (∀ a ∈ Xp, a + a ∉ Y) ∧
      (∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
      1 ≤ kf := by
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, hXpsub, _hdouble, hXpdiag,
    _hXpne, _hthrXp, hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  exact ⟨hXsub, hXpsub.trans Finset.inter_subset_right, hXpdiag,
    Sub490Weighted.hno_of_threshold483 hdata, hdata.1⟩

/-- **`Y`-pairs have midpoints outside `X''`** (ℤ form of Sub497
`yPair_not_good484`): at a produced tuple, if `a ≠ b ∈ X''` and `a + b ∈ Y`
and `a + b = z + z` with `z ∈ X''`, contradiction. So every distinct
`Y`-pair counted by `yPairCount253` has integer midpoint (same parity)
outside `X''`, or is mixed-parity. -/
theorem yPair_midpoint_notMem_Xpp489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {a b z : ℤ} (ha : a ∈ X'') (hb : b ∈ X'') (hz : z ∈ X'')
    (hY : a + b ∈ Y) (hzz : a + b = z + z) : False := by
  obtain ⟨hXsub, _hXpX, hdiag, _hno, _hkf⟩ := produced_chain489 hprod
  exact hdiag z (hXsub hz) (hzz ▸ hY)

/-- `YTransfer253` specification (definition, quoted). -/
theorem yTransfer_spec489 (X'' Y : Finset ℤ) (L : ℝ) :
    Sub253UniformHno.YTransfer253 X'' Y L ↔
      ∀ A ⊆ X'', Sub253UniformHno.yPairCount253 A Y ≤
        L * Sub252MainTerm.intPairCount X'' A :=
  Iff.rfl

/-! ## §1. Midpoint-closed sets and the generalized evens lemma -/

/-- **Uniform parity**: every pair of `K` has even sum (all elements lie in
one parity class). -/
def UniformParity489 (K : Finset ℤ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, Even (a + b)

/-- **Midpoint-closed in `S`**: every same-parity pair of `K` has its
(integer) midpoint in `S`, i.e. `a + b = z + z` for some `z ∈ S`. -/
def MidpointClosed489 (K S : Finset ℤ) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, Even (a + b) → ∃ z ∈ S, a + b = z + z

theorem uniformParity489_subset {K K' : Finset ℤ} (h : K' ⊆ K)
    (hu : UniformParity489 K) : UniformParity489 K' :=
  fun a ha b hb => hu a (h ha) b (h hb)

theorem midpointClosed489_subset {K K' S : Finset ℤ} (h : K' ⊆ K)
    (hc : MidpointClosed489 K S) : MidpointClosed489 K' S :=
  fun a ha b hb hev => hc a (h ha) b (h hb) hev

theorem midpointClosed489_mono_right {K S S' : Finset ℤ} (h : S ⊆ S')
    (hc : MidpointClosed489 K S) : MidpointClosed489 K S' := by
  intro a ha b hb hev
  obtain ⟨z, hzS, hzz⟩ := hc a ha b hb hev
  exact ⟨z, h hzS, hzz⟩

/-- **Generalized evens obstruction**: a uniform-parity midpoint-closed
`K ⊆ Xp ⊆ X` with `|K| = kf` contradicts `hno` on `X` and diagonal
avoidance on `Xp`. (Sub517 `false_of_evens_obstruction488` is the special
case where the midpoint hypothesis is asserted for all distinct pairs;
here it is asserted, as in Sub488's construction, only through the
even-sum formulation, and uniform parity supplies the even sum.) -/
theorem false_of_midpointClosed489 {kf : ℕ} {X Y Xp K : Finset ℤ}
    (hXpX : Xp ⊆ X) (hKXp : K ⊆ Xp) (hKcard : K.card = kf)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (huni : UniformParity489 K) (hmid : MidpointClosed489 K Xp) : False := by
  obtain ⟨a, haK, b, hbK, habne, habY⟩ := hno K (hKXp.trans hXpX) hKcard
  obtain ⟨z, hzXp, hz⟩ := hmid a haK b hbK (huni a haK b hbK)
  exact hdiag z hzXp (hz ▸ habY)

/-- **No large midpoint-closed set** (`≥ kf`, closed w.r.t. `Xp`): extract a
`kf`-subset (hereditary) and apply the evens lemma. -/
theorem no_large_midpointClosed489 {kf : ℕ} {X Y Xp K : Finset ℤ}
    (hXpX : Xp ⊆ X) (hKXp : K ⊆ Xp) (hkfK : kf ≤ K.card)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (huni : UniformParity489 K) (hmid : MidpointClosed489 K Xp) : False := by
  obtain ⟨K', hK'sub, hK'card⟩ :=
    Finset.exists_subset_card_eq (s := K) (n := kf) hkfK
  exact false_of_midpointClosed489 hXpX (hK'sub.trans hKXp) hK'card hdiag hno
    (uniformParity489_subset hK'sub huni)
    (midpointClosed489_subset hK'sub hmid)

/-- **No large midpoint-closed subset of `X''` at a produced tuple**
(closed w.r.t. `X'' ⊆ Xp`, via monotonicity in the midpoint set). -/
theorem no_large_midpointClosed_produced489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' K : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hKX'' : K ⊆ X'') (hkfK : kf ≤ K.card)
    (huni : UniformParity489 K) (hmid : MidpointClosed489 K X'') : False := by
  obtain ⟨hXsub, hXpX, hdiag, hno, _hkf⟩ := produced_chain489 hprod
  exact no_large_midpointClosed489 hXpX (hKX''.trans hXsub) hkfK hdiag hno
    huni (midpointClosed489_mono_right hXsub hmid)

/-! ## §2. The small branch: `|X''| ≤ L` gives transfer trivially -/

/-- `yPairCount253 A Y ≤ |A|²` (ordered distinct pairs are a sub-finset of
`A ×ˢ A`). -/
theorem yPairCount_le_card_sq489 (A Y : Finset ℤ) :
    Sub253UniformHno.yPairCount253 A Y ≤ (A.card : ℝ) ^ 2 := by
  have hnat : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card
      ≤ A.card * A.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcast : ((((A ×ˢ A).filter
        (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y)).card : ℕ) : ℝ)
      ≤ ((A.card * A.card : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  rw [pow_two]
  exact hcast

/-- Per-`A` small bound: `|A| ≤ L` gives
`yPairCount253 A Y ≤ L * intPairCount X'' A` (diagonal pairs give
`|A| ≤ intPairCount X'' A`, Sub253 `card_le_intPairCount253`). -/
theorem yPair_le_of_card_le489 {X'' Y A : Finset ℤ} {L : ℝ}
    (hA : A ⊆ X'') (hAle : (A.card : ℝ) ≤ L) :
    Sub253UniformHno.yPairCount253 A Y ≤
      L * Sub252MainTerm.intPairCount X'' A := by
  have hdiag : (A.card : ℝ) ≤ Sub252MainTerm.intPairCount X'' A :=
    Sub253UniformHno.card_le_intPairCount253 hA
  have hLnn : (0 : ℝ) ≤ L :=
    le_trans (Nat.cast_nonneg A.card) hAle
  calc Sub253UniformHno.yPairCount253 A Y ≤ (A.card : ℝ) ^ 2 :=
        yPairCount_le_card_sq489 A Y
    _ = (A.card : ℝ) * (A.card : ℝ) := by rw [pow_two]
    _ ≤ L * Sub252MainTerm.intPairCount X'' A :=
        mul_le_mul hAle hdiag (Nat.cast_nonneg _) hLnn

/-- **Small branch**: `|X''| ≤ L` implies `YTransfer253 X'' Y L`. -/
theorem yTransfer_of_card_le489 {X'' Y : Finset ℤ} {L : ℝ}
    (hcard : (X''.card : ℝ) ≤ L) :
    Sub253UniformHno.YTransfer253 X'' Y L := by
  intro A hA
  exact yPair_le_of_card_le489 hA
    (le_trans (by exact_mod_cast Finset.card_le_card hA) hcard)

/-! ## §3. The conditional implication (exact boundary) -/

/-- **Large-midpoint-closed hypothesis** (the prompt's §(2) hypothesis at a
general loss `L`): every `A ⊆ X''` larger than `L` contains a
uniform-parity midpoint-closed `K ⊆ A`, `|K| ≥ kf`, closed w.r.t. `X''`. -/
def LargeMidpointClosed489 (kf : ℕ) (X'' : Finset ℤ) (L : ℝ) : Prop :=
  ∀ A ⊆ X'', L < (A.card : ℝ) → ∃ K ⊆ A, kf ≤ K.card ∧
    UniformParity489 K ∧ MidpointClosed489 K X''

/-- **Conditional implication, `X''` form**: if largeness of `X''` supplies
a midpoint-closed `K`, then `YTransfer253 X'' Y L` (small branch, or the
evens contradiction). -/
theorem yTransfer_of_Xpp_large489 {kf : ℕ} {X Y Xp X'' : Finset ℤ} {L : ℝ}
    (hX''Xp : X'' ⊆ Xp) (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hlarge : L < (X''.card : ℝ) → ∃ K ⊆ X'', kf ≤ K.card ∧
      UniformParity489 K ∧ MidpointClosed489 K X'') :
    Sub253UniformHno.YTransfer253 X'' Y L := by
  by_cases hcard : (X''.card : ℝ) ≤ L
  · exact yTransfer_of_card_le489 hcard
  · obtain ⟨K, hKX'', hkfK, huni, hmid⟩ := hlarge (not_le.mp hcard)
    exact False.elim (no_large_midpointClosed489 hXpX (hKX''.trans hX''Xp)
      hkfK hdiag hno huni (midpointClosed489_mono_right hX''Xp hmid))

/-- **Conditional implication, `∀A` form** (the prompt's §(2) statement):
the `LargeMidpointClosed489` hypothesis gives `YTransfer253 X'' Y L`.
Only its instance at `A = X''` is used. -/
theorem yTransfer_of_largeMidpointClosed489 {kf : ℕ}
    {X Y Xp X'' : Finset ℤ} {L : ℝ}
    (hX''Xp : X'' ⊆ Xp) (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hlarge : LargeMidpointClosed489 kf X'' L) :
    Sub253UniformHno.YTransfer253 X'' Y L :=
  yTransfer_of_Xpp_large489 hX''Xp hXpX hdiag hno
    (fun h => hlarge X'' (Finset.Subset.refl _) h)

/-- **Produced form at loss `(Dd kf)^198`**: modulo the
`LargeMidpointClosed489` hypothesis at `L = (Dd kf)^198`,
`YTransfer253 X'' Y ((Dd kf)^198)` at every produced tuple. -/
theorem yTransfer_produced_of_large489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hlarge : LargeMidpointClosed489 kf X''
      ((Sub69MdblBound.Dd kf) ^ 198)) :
    Sub253UniformHno.YTransfer253 X'' Y
      ((Sub69MdblBound.Dd kf) ^ 198) := by
  obtain ⟨hXsub, hXpX, hdiag, hno, _hkf⟩ := produced_chain489 hprod
  exact yTransfer_of_largeMidpointClosed489 hXsub hXpX hdiag hno hlarge

/-- **Alias at the prompt's name**: `yTransfer_of_freiman488` — the
implication needs no Freiman input once the large-midpoint-closed
hypothesis is present (that hypothesis is all the Freiman package in
§5 is asked to supply, via the dichotomy); stated with the hypothesis
`FreimanDimLemma488` explicit for bookkeeping. -/
theorem yTransfer_of_freiman488 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (_hDim : Sub514Freiman.FreimanDimLemma488)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hlarge : LargeMidpointClosed489 kf X''
      ((Sub69MdblBound.Dd kf) ^ 198)) :
    Sub253UniformHno.YTransfer253 X'' Y
      ((Sub69MdblBound.Dd kf) ^ 198) :=
  yTransfer_produced_of_large489 hprod hlarge

/-! ## §4. Full-AP (GAP-line) constructor of a midpoint-closed set -/

/-- **Full AP ⇒ midpoint-closed evens**: if `x0 + j·d ∈ S` for every
`j ≤ N` (`d ≠ 0`, `2kf ≤ N + 2`), then the even-index points
`K = {x0 + 2k·d : k < kf}` form a uniform-parity midpoint-closed
`K ⊆ S` of card `kf` (midpoints `x0 + (k + l)·d` stay in the progression
since `k + l ≤ N`). This is the interval-evens mechanism of Sub488
(`K488_midpoints_Xp488`) with the interval replaced by a full progression
in `S`; in GAP coordinates a line `a + Σⱼ uⱼcⱼ + t·cᵢ` (`t ≤ N`) fully
contained in `S` is the instance `x0 = a + Σⱼ≠ᵢ uⱼcⱼ`, `d = cᵢ`. -/
theorem exists_midpointClosed_of_fullAP489 {S : Finset ℤ} {x0 d : ℤ}
    {N kf : ℕ} (hd : d ≠ 0) (hN : 2 * kf ≤ N + 2)
    (hfull : ∀ j : ℕ, j ≤ N → x0 + (j : ℤ) * d ∈ S) :
    ∃ K ⊆ S, K.card = kf ∧ UniformParity489 K ∧ MidpointClosed489 K S := by
  classical
  set K : Finset ℤ :=
    (Finset.range kf).image (fun k : ℕ => x0 + ((2 * k : ℕ) : ℤ) * d) with hKdef
  have hinj : Function.Injective (fun k : ℕ => x0 + ((2 * k : ℕ) : ℤ) * d) := by
    intro a b hab
    have h1 : ((2 * a : ℕ) : ℤ) * d = ((2 * b : ℕ) : ℤ) * d := by
      have h2 : ((2 * a : ℕ) : ℤ) * d = ((2 * b : ℕ) : ℤ) * d := by
        linarith [hab]
      exact h2
    have h3 : (2 * a : ℕ) = 2 * b := by
      exact_mod_cast mul_right_cancel₀ hd h1
    omega
  have hKcard : K.card = kf := by
    rw [hKdef, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hKS : K ⊆ S := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hk
    exact hfull (2 * k) (by omega)
  have hmem : ∀ {k : ℕ}, k < kf →
      x0 + ((2 * k : ℕ) : ℤ) * d ∈ K := by
    intro k hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  refine ⟨K, hKS, hKcard, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, _hl, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨x0 + (((k + l : ℕ)) : ℤ) * d, ?_⟩
    push_cast
    ring
  · intro a ha b hb _hev
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_range] at hk hl
    refine ⟨x0 + (((k + l : ℕ)) : ℤ) * d, hfull (k + l) (by omega), ?_⟩
    push_cast
    ring

/-- **No long full AP in `X''` at a produced tuple**: a full progression
`x0 + j·d ∈ X''` (`d ≠ 0`) of length `≥ 2kf - 1` points would give a
midpoint-closed `kf`-set, contradicting §1. (Structural restriction
extracted from the evens mechanism; the AP-line branch of the §5
dichotomy is impossible at produced tuples.) -/
theorem no_fullAP_produced489 {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    {x0 step : ℤ} {N : ℕ} (hd : step ≠ 0) (hN : 2 * kf ≤ N + 2)
    (hfull : ∀ j : ℕ, j ≤ N → x0 + (j : ℤ) * step ∈ X'') : False := by
  obtain ⟨K, hKS, hKcard, huni, hmid⟩ :=
    exists_midpointClosed_of_fullAP489 hd hN hfull
  exact no_large_midpointClosed_produced489 hprod hKS (le_of_eq hKcard.symm)
    huni hmid

/-! ## §5. Freiman datum and the dichotomy modulo `FreimanDimLemma488` -/

/-- **Freiman GAP datum for `X''` at a produced tuple**, modulo
`FreimanDimLemma488` (Sub514 §2): proper GAP in `ℤ` containing `X''`,
dimension `≤ 20·log(2·Dd kf)`, size `≤ (2·Dd kf)^50·|X''|`, and combined
loss `2^d · (|P|/|X''|) ≤ (Dd kf)^198`. Doubling of `X''` is `≤ 2·Dd kf`
(Sub498 `doubling_Xpp_of_produced485`). -/
theorem exists_gapData_of_produced489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hDim : Sub514Freiman.FreimanDimLemma488)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    ∃ (dd : ℕ) (a : ℤ) (c : Fin dd → ℤ) (L : Fin dd → ℕ),
      Sub514Freiman.IsProperGap488 a c L ∧ (∀ i, 0 < L i) ∧
      X'' ⊆ Sub514Freiman.gapSet488 a c L ∧
      (dd : ℝ) ≤ 20 * Real.log (2 * Sub69MdblBound.Dd kf) ∧
      ((Sub514Freiman.gapSet488 a c L).card : ℝ)
        ≤ (2 * Sub69MdblBound.Dd kf) ^ 50 * (X''.card : ℝ) ∧
      (2 : ℝ) ^ dd *
        (((Sub514Freiman.gapSet488 a c L).card : ℝ) / (X''.card : ℝ))
        ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    hXpne, _hthrXp, _hXsub, hhalf, _hf, _hNgt, _hNle, _hNbound,
    _hNodd⟩ := hprod
  have hkf1 : 1 ≤ kf := hdata.1
  have hXne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) := by linarith [hhalf, hXpposR]
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  exact Sub514Freiman.freimanZ_loss_le_Dd198_488 hDim hkf1 hXne
    (Sub498Fibreuni.doubling_Xpp_of_produced485 hprod0)

/-- **Dichotomy form of the transfer implication** (modulo
`FreimanDimLemma488`): at a produced tuple, for the Freiman GAP datum
(supplied by `exists_gapData_of_produced489`, with its size bound), the
three-way alternative
`small X'' ∨ full AP line in X'' ∨ YTransfer253 ((Dd kf)^198)`
implies `YTransfer253 X'' Y ((Dd kf)^198)`: the small disjunct by §2,
the full-AP disjunct is impossible by §4. This isolates the
equidistribution/transfer disjunct as the exact remaining input beyond
Freiman + evens (cf. Sub514 `EquidPiece488`, the `ZMod N` analogue, which
Freiman + density does not imply). -/
theorem yTransfer_of_freiman_dichotomy489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hDim : Sub514Freiman.FreimanDimLemma488)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hdich : ∀ (dd : ℕ) (a : ℤ) (c : Fin dd → ℤ) (L : Fin dd → ℕ),
      Sub514Freiman.IsProperGap488 a c L → (∀ i, 0 < L i) →
      X'' ⊆ Sub514Freiman.gapSet488 a c L →
      ((Sub514Freiman.gapSet488 a c L).card : ℝ)
        ≤ (2 * Sub69MdblBound.Dd kf) ^ 50 * (X''.card : ℝ) →
      (X''.card : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 ∨
      (∃ (x0 step : ℤ) (N : ℕ), step ≠ 0 ∧ 2 * kf ≤ N + 2 ∧
        ∀ j : ℕ, j ≤ N → x0 + (j : ℤ) * step ∈ X'') ∨
      Sub253UniformHno.YTransfer253 X'' Y
        ((Sub69MdblBound.Dd kf) ^ 198)) :
    Sub253UniformHno.YTransfer253 X'' Y
      ((Sub69MdblBound.Dd kf) ^ 198) := by
  obtain ⟨dd, a, c, L, hprop, hLpos, hsub, _hdim, hsize, _hloss⟩ :=
    exists_gapData_of_produced489 hDim hprod
  rcases hdich dd a c L hprop hLpos hsub hsize with hsmall | hline | hequid
  · exact yTransfer_of_card_le489 hsmall
  · obtain ⟨x0, step, N, hdstep, hN, hfull⟩ := hline
    exact False.elim (no_fullAP_produced489 hprod hdstep hN hfull)
  · exact hequid

/-- **Freiman package + conditional transfer**: modulo
`FreimanDimLemma488`, at a produced tuple there is a proper GAP datum
for `X''` within the `(Dd kf)^198` budget, and *if* in addition the
`LargeMidpointClosed489` hypothesis holds at that loss, then
`YTransfer253 X'' Y ((Dd kf)^198)`. (The GAP datum is not used in the
transfer implication — see the boundary warning in §3; it is the datum
the dichotomy of §5, and Sub514's `EquidPiece488` route, consume.) -/
theorem yTransfer_of_freiman488489 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hDim : Sub514Freiman.FreimanDimLemma488)
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hlarge : LargeMidpointClosed489 kf X''
      ((Sub69MdblBound.Dd kf) ^ 198)) :
    (∃ (dd : ℕ) (a : ℤ) (c : Fin dd → ℤ) (L : Fin dd → ℕ),
      Sub514Freiman.IsProperGap488 a c L ∧ (∀ i, 0 < L i) ∧
      X'' ⊆ Sub514Freiman.gapSet488 a c L ∧
      (2 : ℝ) ^ dd *
        (((Sub514Freiman.gapSet488 a c L).card : ℝ) / (X''.card : ℝ))
        ≤ (Sub69MdblBound.Dd kf) ^ 198) ∧
    Sub253UniformHno.YTransfer253 X'' Y
      ((Sub69MdblBound.Dd kf) ^ 198) := by
  obtain ⟨dd, a, c, L, hprop, hLpos, hsub, _hdim, _hsize, hloss⟩ :=
    exists_gapData_of_produced489 hDim hprod
  exact ⟨⟨dd, a, c, L, hprop, hLpos, hsub, hloss⟩,
    yTransfer_produced_of_large489 hprod hlarge⟩

/-! ## §6. Boundary counterexample: Stanley sets have no midpoint-closed pair -/

/-- The Stanley set in `ℤ`: cast of `stanley487 m` (Sub512). -/
def stanleyInt489 (m : ℕ) : Finset ℤ :=
  (Sub512Uniform2.stanley487 m).image (fun n : ℕ => (n : ℤ))

theorem stanleyInt489_card (m : ℕ) : (stanleyInt489 m).card = 2 ^ m := by
  unfold stanleyInt489
  rw [Finset.card_image_of_injective _ (by
    intro a b hab
    have hab' : (a : ℤ) = (b : ℤ) := hab
    exact_mod_cast hab'), Sub512Uniform2.stanley487_card]

theorem stanleyInt489_subset_Icc (m : ℕ) :
    stanleyInt489 m ⊆ Finset.Icc (0 : ℤ) ((3 : ℤ) ^ m - 1) := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_Icc]
  have hlt : n < 3 ^ m := Sub512Uniform2.stanley487_lt hn
  constructor
  · exact Int.natCast_nonneg n
  · have hcast : ((n : ℤ)) < ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at hcast
    linarith [hcast]

theorem stanleyInt489_Icc_card (m : ℕ) :
    (Finset.Icc (0 : ℤ) ((3 : ℤ) ^ m - 1)).card = 3 ^ m := by
  rw [Int.card_Icc]
  have heq : (3 : ℤ) ^ m - 1 + 1 - 0 = ((3 ^ m : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]

/-- **No midpoint-closed pair in a Stanley set**: there is no
uniform-parity midpoint-closed `K ⊆ stanleyInt489 m` with `|K| = 2`
(any `m`). Midpoints of distinct same-parity pairs would be 3-APs,
excluded by `stanley487_ap_free`. Hence GAP containment in the interval
box `[0, 3^m)` (size ratio `(3/2)^m`) plus box density does **not**
supply a midpoint-closed set: the §4 full-line input (every line point
in `X''`) is exactly what fails here. -/
theorem no_pair_midpointClosed_stanley489 {m : ℕ} {K : Finset ℤ}
    (hK : K ⊆ stanleyInt489 m) (hKcard : K.card = 2)
    (huni : UniformParity489 K) (hmid : MidpointClosed489 K (stanleyInt489 m)) :
    False := by
  have hlt : 1 < K.card := by omega
  obtain ⟨a, haK, b, hbK, hab⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨z, hzS, hzz⟩ := hmid a haK b hbK (huni a haK b hbK)
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (hK haK)
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (hK hbK)
  obtain ⟨z', hz', hzeq⟩ := Finset.mem_image.mp hzS
  subst hzeq
  have hN : a' + b' = 2 * z' := by
    have hZ : (a' : ℤ) + (b' : ℤ) = 2 * (z' : ℤ) := by linarith [hzz]
    exact_mod_cast hZ
  have hab' : a' = b' :=
    Sub512Uniform2.stanley487_ap_free ha' hb' hz' hN
  exact hab (by exact_mod_cast hab')

/-- Packaged boundary statement: for every `m`, the Stanley integer set
sits in the interval GAP box `[0, 3^m - 1]` (card ratio `(3/2)^m` in the
sense `|box| = 3^m`, `|S| = 2^m`) and has no uniform-parity
midpoint-closed pair. (At `m = 3`, minus `{0}`, this is Sub517's `X488`:
`|box| = 14`, `|X488| = 7`, doubling `|X488 + X488| = 23 ≤ 4·7` by
`decide` there — GAP + density `1/2` + small doubling, still no such pair.) -/
theorem stanley_gap_boundary489 (m : ℕ) :
    stanleyInt489 m ⊆ Finset.Icc (0 : ℤ) ((3 : ℤ) ^ m - 1) ∧
    (stanleyInt489 m).card = 2 ^ m ∧
    (Finset.Icc (0 : ℤ) ((3 : ℤ) ^ m - 1)).card = 3 ^ m ∧
    ∀ K ⊆ stanleyInt489 m, K.card = 2 → UniformParity489 K →
      MidpointClosed489 K (stanleyInt489 m) → False :=
  ⟨stanleyInt489_subset_Icc m, stanleyInt489_card m,
    stanleyInt489_Icc_card m,
    fun K hK hKcard huni hmid =>
      no_pair_midpointClosed_stanley489 hK hKcard huni hmid⟩

end Erdos787Analytic.Sub518Evens

#print axioms Erdos787Analytic.Sub518Evens.produced_chain489
#print axioms Erdos787Analytic.Sub518Evens.false_of_midpointClosed489
#print axioms Erdos787Analytic.Sub518Evens.no_large_midpointClosed_produced489
#print axioms Erdos787Analytic.Sub518Evens.yTransfer_of_card_le489
#print axioms Erdos787Analytic.Sub518Evens.yTransfer_of_largeMidpointClosed489
#print axioms Erdos787Analytic.Sub518Evens.yTransfer_produced_of_large489
#print axioms Erdos787Analytic.Sub518Evens.exists_midpointClosed_of_fullAP489
#print axioms Erdos787Analytic.Sub518Evens.no_fullAP_produced489
#print axioms Erdos787Analytic.Sub518Evens.exists_gapData_of_produced489
#print axioms Erdos787Analytic.Sub518Evens.yTransfer_of_freiman_dichotomy489
#print axioms Erdos787Analytic.Sub518Evens.yTransfer_of_freiman488489
#print axioms Erdos787Analytic.Sub518Evens.no_pair_midpointClosed_stanley489
