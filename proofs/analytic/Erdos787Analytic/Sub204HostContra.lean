import Erdos787Analytic.TuranConflict
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.Sub203HostPrefix

/-!
# Sub204: arbitrary-host generalization of Sub194's contradiction

Scratch only: `C:\Temp\opencode\sub204_hostcontra.lean`. No edits to
`proofs/`, `verify_all.py`, `README`. No `sorry`/`native_decide`
(`decide` on finite instances only).

Interface: Sub203's `HostPrefixFamily203` is now in-tree
(`Sub203HostPrefix.lean:173`, with `exists_thresholdData203_of_Mr_lt`
at `:369` modulo the explicit `RemovedBound203` hypothesis at `:299`)
and is used in §8. §§2–7 are over the in-tree
`Sub42PrefixBridge.PrefixFamily A Z` (`TuranConflict.lean:13251-13254`),
the interface of `exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`
(`TuranConflict.lean:26904`, arbitrary positive `A`) and
`ssv87_of_thresholdData` (`TuranConflict.lean:26977`, arbitrary `X Y`).

Sub202 CE2 (§7b) shows Sub194's diagonal lemma is *false* for arbitrary
positive `A`, so the vacuity shortcut is dead there; §8 gives the genuine
arbitrary-host near-ambient lemma via the counting/Freiman route,
modulo the single named input `CountingInput204`.

## Verdict

* The bare arbitrary-host analogue of `false_of_produced194` (diagonal
  avoidance `∀a∈Xp, a+a∉Y` + upward closure in `A` + `hno` +
  `kf < |Xp|`) is **false as a logical scheme**: the diagonal step gives
  only `2a ∉ A` (`two_add_notMem_A204` below), not `max A < 2a`. The
  geometric host `geomA m = {2^j : j < m}` is the obstruction: it is
  distinct-pair sum-free wrt itself (`sumFreeWrt_geomA204`), so
  `M(geomA m) = m`, `hno` fails for every `X ⊆ geomA m` with `k ≤ |X|`
  (`not_hno_geomA204`), and a stage block always exists
  (`stageBlockExists_of_sumFreeWrt_self204`), so the
  `¬StageBlockExists` component of `StageFailureNearAmbientData`
  (`TuranConflict.lean:13292`) is false there.

* The hypothesis ruling the geometric host out **at production** is the
  pair `hMboundReal` + `hlt` of
  `exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`
  (`TuranConflict.lean:26908-26909` and `:26922`), consumed at
  `:26943-26945` via
  `Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold`
  (`TuranConflict.lean:13457`; greedy-success branch killed by `hMbound`
  at `:13470-13481`). For `geomA m`, `hMboundReal` forces `Mr ≥ m`
  (`geomA_card_le_mr204`), while at the Sub203 scale `x = log |A|`,
  `kf = ⌊oneThirteenthScale x⌋₊`, `0 ≤ c ≤ 1/800`, `hlt` forces
  `Mr < c·kf·(x/log x) < exp x = m` for `m ≥ 100`
  (`geomA_mr_lt_false204`, via `scale_mul_lt_exp204`): contradiction.
  Hence `ThresholdData` (its `hno` field, `TuranConflict.lean:11832-33`)
  is unprovable for geometric hosts, and the ssv87 export package is
  vacuous there (its antecedent cannot be produced).

* The hypothesis ruling it out **at consumption** (Sub194's diag step)
  is interval completeness of the host, present in `ProducedTuple184`
  as the `PrefixFamily (Finset.Icc 1 ⌊exp x⌋₊) Z` component
  (`Sub184StageProd.lean:1716-1717`): `2a ≤ n ⇒ 2a ∈ Icc 1 n ⇒ 2a ∈ Y`.
  The corrected generalized theorem `false_of_produced204_of_interval204`
  replaces `n` by an arbitrary bound `M` and `A = Icc 1 M` by the two
  properties actually used (`∀y∈A, y≤M` and
  `∀z, 1≤z→z≤M→z∈A`); `false_of_produced204` is the `PrefixFamily`
  + `A = Finset.Icc 1 M` form matching `ProducedTuple184`. Both are
  proved for arbitrary `A, Z, i, Sfail, Xp, kf, d` from verbatim
  `Sub39FinalAssembly.ThresholdData` (`TuranConflict.lean:11830`) and
  the ssv87 threshold export.

* Stage-slice structure (`stageCandidate`, `TuranConflict.lean:13258`)
  is formalized but does **not** by itself restore the contradiction:
  elements of the slice are `<` every element of `Z (i-1)`
  (`lt_of_mem_stageCandidate204`) and cross-sum-free against `Sfail`
  (`add_notMem_A_of_stageCandidate204`), yet pair sums *within* the
  slice are uncontrolled — exactly the `StageBlockExists`/`hno`
  condition. A finite **core counterexample** (`core_counterexample204`,
  §7) satisfies positivity, `PrefixFamily`, the stageCandidate slice
  identity, `Sfail = ∅` sum-free, `hno` at `kf = 2`, diagonal avoidance
  on `Xp` with `kf < |Xp|`, and `3kf ≤ |X|`, with `2·100 = 200 ≤ 304`
  but `200 ∉ A`: interval completeness fails and no contradiction
  follows from the diag/hno/stage core alone. (Scaled out in that
  finite instance, as in any `decide` instance: the astronomic
  near-ambient/raw/`hkbig` numeric fields at `kf = 2`; the lemma
  `kf < |Xp|` is kept as the downstream consequence of the
  `hkbig`+thr-export analytic step, which is host-independent and
  proved in §1.)

Correction to the steering note: for geometric `A`, `2a ∈ A` *does*
hold for `a = 2^j`, `j+1 < m`; what is vacuous is distinct-pair
sum-freeness (`SumFreeWrt` only quantifies over `a ≠ b`,
`TuranConflict.lean:13244-13245`), which is what `hno` needs.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub87IntervalFinal
open scoped Pointwise

namespace Erdos787Analytic.Sub204HostContra

/-! ## §1. Analytic lower bound (host-independent; verbatim Sub194 Part 1) -/

/-- `1 ≤ C₁` for `C₁ = 2³⁶·(3/2)¹³` (Sub194 `one_le_C1expr194`). -/
theorem one_le_C1expr204 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
  simpa using mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)

/-- Under `115200·C₁² ≤ kf` (`ThresholdData.hkbig`),
`691200·C₁²·kf³⁰ < oneThirteenthThreshold (1/1024) kf` (Sub194). -/
theorem coeff_mul_pow_lt_threshold204 {kf : ℕ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ)) :
    691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 30
      < oneThirteenthThreshold (1 / 1024) kf := by
  set E : ℝ := (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 with hEdef
  set K : ℝ := (kf : ℝ) with hKdef
  have hE1 : (1 : ℝ) ≤ E := by rw [hEdef]; exact one_le_C1expr204
  have hEsq1 : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE1
  have hK115200 : (115200 : ℝ) ≤ K := by
    have h := mul_le_mul_of_nonneg_left hEsq1
      (show (0 : ℝ) ≤ 115200 by norm_num)
    simp only [mul_one] at h
    exact le_trans h hkbig
  have hKpos : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hEsq_le : E ^ 2 ≤ K / 115200 := by
    rw [le_div_iff₀ (show (0 : ℝ) < 115200 by norm_num)]
    calc E ^ 2 * 115200 = 115200 * E ^ 2 := by ring
      _ ≤ K := hkbig
  have hcoeff_le : 691200 * E ^ 2 * K ^ 30 ≤ 6 * K ^ 31 := by
    calc 691200 * E ^ 2 * K ^ 30 ≤ 691200 * (K / 115200) * K ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hKpos.le 30)
          exact mul_le_mul_of_nonneg_left hEsq_le (by norm_num)
      _ = 6 * K ^ 31 := by ring
  have hlog6 : Real.log 6 ≤ 3 := by
    calc Real.log 6 ≤ Real.log 16 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 3 := by linarith [Real.log_two_lt_d9]
  have hlogK_le : Real.log K ≤ K :=
    le_trans (Real.log_le_sub_one_of_pos hKpos) (by linarith)
  have hloglt : Real.log (6 * K ^ 31) < K ^ 13 / 1024 := by
    have hloge : Real.log (6 * K ^ 31) = Real.log 6 + 31 * Real.log K := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 31 hKpos.ne'), Real.log_pow]
      push_cast
      ring
    have hK12gt : (32768 : ℝ) < K ^ 12 := by
      have h1 : K ≤ K ^ 12 := by
        have h := pow_le_pow_right₀ hK1 (show 1 ≤ 12 by norm_num)
        simpa using h
      linarith
    have h32lt : 32 * K < K ^ 13 / 1024 := by
      rw [lt_div_iff₀ (show (0 : ℝ) < 1024 by norm_num)]
      calc 32 * K * 1024 = 32768 * K := by ring
        _ < K ^ 12 * K := mul_lt_mul_of_pos_right hK12gt hKpos
        _ = K ^ 13 := by ring
    rw [hloge]
    linarith [hlog6, hlogK_le, hK115200, h32lt]
  have h6lt : 6 * K ^ 31 < Real.exp (K ^ 13 / 1024) := by
    have h := Real.exp_lt_exp.mpr hloglt
    rwa [Real.exp_log (by positivity : (0 : ℝ) < 6 * K ^ 31)] at h
  have hexple : Real.exp (K ^ 13 / 1024)
      ≤ oneThirteenthThreshold (1 / 1024) kf := by
    unfold oneThirteenthThreshold
    rw [← hKdef]
    apply Real.exp_le_exp.mpr
    have hlognn : (0 : ℝ) ≤ Real.log (2 * K) :=
      Real.log_nonneg (by linarith)
    have hpow1 : (1 : ℝ) ≤ (Real.log (2 * K) + 1) ^ 9 :=
      one_le_pow₀ (by linarith)
    calc K ^ 13 / 1024 = (1 / 1024) * K ^ 13 * 1 := by ring
      _ ≤ (1 / 1024) * K ^ 13 * (Real.log (2 * K) + 1) ^ 9 :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
  calc 691200 * E ^ 2 * K ^ 30 ≤ 6 * K ^ 31 := hcoeff_le
    _ < Real.exp (K ^ 13 / 1024) := h6lt
    _ ≤ oneThirteenthThreshold (1 / 1024) kf := hexple

/-- **The ssv87 threshold export forces `kf < |Xp|`**, for any host
(Sub194 `kf_lt_card_of_threshold194`; `hkbig` is the last field of
verbatim `ThresholdData`). -/
theorem kf_lt_card_of_threshold204 {kf : ℕ} {Xp : Finset ℤ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ))
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) :
    kf < Xp.card := by
  by_contra hnot
  push_neg at hnot
  have hgt := coeff_mul_pow_lt_threshold204 hkbig
  have hcoeffpos : (0 : ℝ)
      < 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29 :=
    by positivity
  have hXpleK : (Xp.card : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hnot
  have hle : 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
        * (kf : ℝ) ^ 29 * (Xp.card : ℝ)
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 30 := by
    calc 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 29 * (Xp.card : ℝ)
        ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 29 * (kf : ℝ) :=
          mul_le_mul_of_nonneg_left hXpleK hcoeffpos.le
      _ = 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
          * (kf : ℝ) ^ 30 := by ring
  linarith [hthrXp, hle, hgt]

/-! ## §2. Diagonal split for arbitrary host (what diag+upward really gives) -/

/-- **Diagonal split.** For arbitrary positive host `A` with `Y` upward
closed in `A`, diagonal avoidance `a+a∉Y` (`a∈Xp⊆X⊆Y`) implies
`a+a∉A`: the case `2a∈A` is impossible (`a≤2a` and upward closure
would put `2a∈Y`), so only `2a∉A` survives. This replaces Sub194's
interval conclusion `n < a+a`, which used `2a≤n ⇒ 2a∈Icc 1 n`. -/
theorem two_add_notMem_A204 {A Y X Xp : Finset ℤ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hYsubA : Y ⊆ A)
    (hYup : ∀ t ∈ Y, ∀ y ∈ A, t ≤ y → y ∈ Y)
    (hXY : X ⊆ Y) (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y) {a : ℤ} (ha : a ∈ Xp) :
    a + a ∉ A := by
  intro hmem
  have haY : a ∈ Y := hXY (hXpX ha)
  have hapos : 0 < a := hApos a (hYsubA haY)
  exact hdiag a ha (hYup a haY (a + a) hmem (by linarith))

/-- Pair sums landing in `A` land in `Y` (one summand in `Y`, other
nonnegative): the `hno` pair for `K⊆Xp` is a pair with sum in `A`. -/
theorem add_mem_Y_of_add_mem_A204 {A Y Xp : Finset ℤ}
    (hYsubA : Y ⊆ A)
    (hYup : ∀ t ∈ Y, ∀ y ∈ A, t ≤ y → y ∈ Y)
    (hXpY : Xp ⊆ Y) {a b : ℤ} (ha : a ∈ Xp) (hb : b ∈ Xp)
    (hpos : ∀ x ∈ A, 0 < x) (hsum : a + b ∈ A) :
    a + b ∈ Y := by
  have hbpos : 0 < b := hpos b (hYsubA (hXpY hb))
  exact hYup a (hXpY ha) (a + b) hsum (by linarith)

/-! ## §3. Interval amplification and the corrected contradiction -/

/-- **Interval amplification (the only interval-specific step).**
If `A` is bounded by `M` and interval-complete below `M`, then every
`a∈Xp` satisfies `M < a+a`: otherwise `1≤a+a≤M` puts `a+a∈A`, and
`a≤a+a` with upward closure puts `a+a∈Y`, contradicting diag. -/
theorem lt_two_add_of_diag_interval204 {A Y Xp : Finset ℤ} {M : ℤ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hYsubA : Y ⊆ A)
    (hYup : ∀ t ∈ Y, ∀ y ∈ A, t ≤ y → y ∈ Y)
    (hAint : ∀ z : ℤ, 1 ≤ z → z ≤ M → z ∈ A)
    (hXpY : Xp ⊆ Y)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y) {a : ℤ} (ha : a ∈ Xp) :
    M < a + a := by
  have haY : a ∈ Y := hXpY ha
  have ha1 : 1 ≤ a := hApos a (hYsubA haY)
  by_contra hle
  push_neg at hle
  have hmemA : a + a ∈ A := hAint (a + a) (by linarith) hle
  exact hdiag a ha (hYup a haY (a + a) hmemA (by linarith))

/-- **Upper bound `|Xp| < kf` under interval completeness.** Any
`kf`-subset of `Xp` would, by `hno`, contain a distinct pair summing
into `Y⊆A`, hence `≤M`; but each summand exceeds `M/2`. Sub194's
`card_lt_kf_of_diag194` with `Icc 1 n` replaced by the two used
properties (bound + completeness). -/
theorem card_lt_kf_of_diag_interval204 {A Y X Xp : Finset ℤ} {M : ℤ} {kf : ℕ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hYsubA : Y ⊆ A)
    (hYup : ∀ t ∈ Y, ∀ y ∈ A, t ≤ y → y ∈ Y)
    (hAub : ∀ y ∈ A, y ≤ M)
    (hAint : ∀ z : ℤ, 1 ≤ z → z ≤ M → z ∈ A)
    (hXY : X ⊆ Y)
    (hno : ∀ K ⊆ X, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y) :
    Xp.card < kf := by
  by_contra hnot
  push_neg at hnot
  have hgt : ∀ a ∈ Xp, M < a + a := fun a ha =>
    lt_two_add_of_diag_interval204 hApos hYsubA hYup hAint
      (hXpX.trans hXY) hdiag ha
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hnot
  obtain ⟨a, haT, b, hbT, _hab, hsumY⟩ := hno T (hTsub.trans hXpX) hTcard
  have hsum_le : a + b ≤ M := hAub (a + b) (hYsubA hsumY)
  have ha2 := hgt a (hTsub haT)
  have hb2 := hgt b (hTsub hbT)
  linarith

/-- **Corrected generalized contradiction (minimal extra hypothesis).**
For arbitrary positive finite host `A`, upward-closed `Y` with the
interval property at bound `M` (`hAub` + `hAint` — the exact content of
`A = Icc 1 M` used by Sub194), verbatim
`Sub39FinalAssembly.ThresholdData kf X Y d`, `Xp⊆X`, diagonal
avoidance, and the ssv87 threshold export: `False`. The analytic
`kf < |Xp|` (§1, from the `ThresholdData.hkbig` field + thr export)
contradicts the upper bound above. -/
theorem false_of_produced204_of_interval204 {A Y X Xp : Finset ℤ} {M : ℤ}
    {kf d : ℕ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hYsubA : Y ⊆ A)
    (hYup : ∀ t ∈ Y, ∀ y ∈ A, t ≤ y → y ∈ Y)
    (hAub : ∀ y ∈ A, y ≤ M)
    (hAint : ∀ z : ℤ, 1 ≤ z → z ≤ M → z ∈ A)
    (hdata : Sub39FinalAssembly.ThresholdData kf X Y d)
    (hXpX : Xp ⊆ X)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) :
    False := by
  obtain ⟨_, hXY, _, _, _, hno, _, _, _, _, hkbig⟩ := hdata
  have hlt1 := card_lt_kf_of_diag_interval204 hApos hYsubA hYup hAub hAint
    hXY hno hXpX hdiag
  have hlt2 := kf_lt_card_of_threshold204 hkbig hthrXp
  omega

/-- **Corrected generalized contradiction (produced-tuple shape).**
`PrefixFamily A Z` (`TuranConflict.lean:13251`), `Y = Z i`,
`X = stageCandidate Z i Sfail`, verbatim `ThresholdData`, ssv87
diagonal + thr export, and the produced interval host
`A = Finset.Icc 1 M` (the `PrefixFamily (Icc 1 ⌊exp x⌋₊) Z` component
of `ProducedTuple184`, `Sub184StageProd.lean:1716-1717`, with `M`
abstracted): `False`. Sub194's `false_of_produced194` is the instance
`A = Icc 1 ⌊exp x⌋₊`, `M = ⌊exp x⌋₊`. -/
theorem false_of_produced204 {A : Finset ℤ} {Z : ℕ → Finset ℤ} {M : ℤ}
    {i : ℕ} {Sfail Xp : Finset ℤ} {kf d : ℕ}
    (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hAeq : A = Finset.Icc 1 M)
    (hApos : ∀ a ∈ A, 0 < a)
    (hdata : Sub39FinalAssembly.ThresholdData kf
      (Sub42PrefixBridge.stageCandidate Z i Sfail) (Z i) d)
    (hXpX : Xp ⊆ Sub42PrefixBridge.stageCandidate Z i Sfail)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Z i)
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) :
    False := by
  have hAub : ∀ y ∈ A, y ≤ M := by
    intro y hy
    rw [hAeq, Finset.mem_Icc] at hy
    exact hy.2
  have hAint : ∀ z : ℤ, 1 ≤ z → z ≤ M → z ∈ A := by
    intro z hz1 hzM
    rw [hAeq]
    exact Finset.mem_Icc.mpr ⟨hz1, hzM⟩
  exact false_of_produced204_of_interval204 hApos (hZ.1 i)
    (hZ.2.2 i) hAub hAint hdata hXpX hdiag hthrXp

/-! ## §4. Stage-slice structure (verbatim `stageCandidate`) -/

/-- **Slice elements lie below the previous prefix.** If
$x\in\text{stageCandidate }Z\,i\,S$ and $t\in Z(i-1)$, then $x<t$:
$t\le x$ with $x\in A$ would, by upward closure of $Z(i-1)$ in `A`,
put $x\in Z(i-1)$, contradicting the slice definition
(`TuranConflict.lean:13258`). -/
theorem lt_of_mem_stageCandidate204 {A : Finset ℤ} {Z : ℕ → Finset ℤ}
    {i : ℕ} {S : Finset ℤ} {x t : ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hx : x ∈ Sub42PrefixBridge.stageCandidate Z i S)
    (ht : t ∈ Z (i - 1)) :
    x < t := by
  obtain ⟨hxZi, hxnot, -⟩ := Sub42PrefixBridge.mem_stageCandidate.mp hx
  have hxA : x ∈ A := (hZ.1 i) hxZi
  by_contra hle
  push_neg at hle
  exact hxnot (hZ.2.2 (i - 1) t ht x hxA hle)

/-- **Cross sum-freeness of the slice against `Sfail`.** For
$s\in S\subseteq Z(i-1)$ and $x$ in the slice, $s+x\notin A$: if
$s+x\in A$ then $s+x\in Z(i-1)$ by upward closure ($s\le s+x$,
$x>0$), so $x=(s+x)-s\in Z(i-1)-S$ pointwise, contradicting the slice
definition. This is the cross case of
`Sub42PrefixBridge.sumFreeWrt_union_of_stage`
(`TuranConflict.lean:13326-13376`); pair sums *within* the slice are
not controlled by the slice definition — that is exactly
`StageBlockExists`/`hno`. -/
theorem add_notMem_A_of_stageCandidate204 {A : Finset ℤ} {Z : ℕ → Finset ℤ}
    {i : ℕ} {S : Finset ℤ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hSsub : S ⊆ Z (i - 1))
    {s x : ℤ} (hs : s ∈ S)
    (hx : x ∈ Sub42PrefixBridge.stageCandidate Z i S) :
    s + x ∉ A := by
  obtain ⟨hxZi, -, hxnotsub⟩ := Sub42PrefixBridge.mem_stageCandidate.mp hx
  have hxpos : 0 < x := hApos x ((hZ.1 i) hxZi)
  have hsZ : s ∈ Z (i - 1) := hSsub hs
  intro hsum
  have hsumZ : s + x ∈ Z (i - 1) :=
    hZ.2.2 (i - 1) s hsZ (s + x) hsum (by linarith)
  apply hxnotsub
  rw [Finset.mem_sub]
  exact ⟨s + x, hsumZ, s, hs, add_sub_cancel_left s x⟩

/-- **Sum-free restriction.** `SumFreeWrt` restricts in the first
argument. -/
theorem sumFreeWrt_mono_left204 {S T A : Finset ℤ}
    (hfree : Sub42PrefixBridge.SumFreeWrt T A) (hST : S ⊆ T) :
    Sub42PrefixBridge.SumFreeWrt S A :=
  fun a ha b hb hab => hfree a (hST ha) b (hST hb) hab

/-- **`hno` is impossible for sum-free `X`.** If `X` is distinct-pair
sum-free wrt `A ⊇ Y` and `k ≤ |X|`, some `k`-subset of `X` has no
distinct pair summing into `Y`, negating the `ThresholdData.hno`
field (`TuranConflict.lean:11832-11833`). Heads the geometric
obstruction in §5. -/
theorem not_hno_of_sumFree204 {A X Y : Finset ℤ} {k : ℕ}
    (hfree : Sub42PrefixBridge.SumFreeWrt X A) (hYsubA : Y ⊆ A)
    (hkX : k ≤ X.card) :
    ¬ (∀ K ⊆ X, K.card = k →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) := by
  intro hno
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hkX
  obtain ⟨a, haK, b, hbK, hab, hsum⟩ := hno K hKsub hKcard
  exact hfree a (hKsub haK) b (hKsub hbK) hab (hYsubA hsum)

/-- **A stage block always exists over a self-sum-free host.** If
`SumFreeWrt A A`, any `k`-subset of the slice is sum-free wrt `Z i`
(pair sums in `Z i ⊆ A` would contradict self-sum-freeness), i.e.
`StageBlockExists Z k i S` (`TuranConflict.lean:13263-13264`) whenever
the slice has `≥k` elements. Hence the `¬StageBlockExists` component
of `StageFailureNearAmbientData` (`TuranConflict.lean:13292`) — the
component equivalent to `hno` via
`Sub42PrefixBridge.exists_conflict_pair_of_not_stageBlockExists`
(`TuranConflict.lean:13381-13390`) — is **false** for geometric
hosts. -/
theorem stageBlockExists_of_sumFreeWrt_self204 {A : Finset ℤ}
    {Z : ℕ → Finset ℤ} {k i : ℕ} {S : Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily A Z)
    (hfree : Sub42PrefixBridge.SumFreeWrt A A)
    (hk : k ≤ (Sub42PrefixBridge.stageCandidate Z i S).card) :
    Sub42PrefixBridge.StageBlockExists Z k i S := by
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨B, hBcard, hBsub, ?_⟩
  intro a ha b hb hab hsum
  have haA : a ∈ A := (hZ.1 i)
    ((Sub42PrefixBridge.mem_stageCandidate.mp (hBsub ha)).1)
  have hbA : b ∈ A := (hZ.1 i)
    ((Sub42PrefixBridge.mem_stageCandidate.mp (hBsub hb)).1)
  exact hfree a haA b hbA hab ((hZ.1 i) hsum)

/-! ## §5. Geometric obstruction `A = {2^j : j < m}` -/

/-- Geometric host `A = {2^j : j < m} ⊆ ℤ` (as naturals cast to `ℤ`). -/
def geomA204 (m : ℕ) : Finset ℤ :=
  (Finset.range m).image fun j => ((2 ^ j : ℕ) : ℤ)

theorem mem_geomA204 {m : ℕ} {a : ℤ} :
    a ∈ geomA204 m ↔ ∃ j < m, a = ((2 ^ j : ℕ) : ℤ) := by
  rw [geomA204, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩

theorem geomA204_card (m : ℕ) : (geomA204 m).card = m := by
  rw [geomA204, Finset.card_image_of_injective, Finset.card_range]
  intro x y hxy
  simp only at hxy
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by exact_mod_cast hxy)

/-- No sum of two distinct powers of two is a power of two (parity
after factoring out the smaller power). -/
theorem pow_two_add_ne204 {j k l : ℕ} (hjk : j < k) :
    2 ^ j + 2 ^ k ≠ 2 ^ l := by
  intro hEq
  have hkl : k < l := by
    have hlt : (2 : ℕ) ^ k < 2 ^ l := by
      rw [← hEq]
      exact Nat.lt_add_of_pos_left (pow_pos (by norm_num : (0 : ℕ) < 2) j)
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp hlt
  have hjl : j < l := lt_trans hjk hkl
  have hkle : (2 : ℕ) ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk.le]
  have hlle : (2 : ℕ) ^ l = 2 ^ j * 2 ^ (l - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjl.le]
  have hEq2 : (2 : ℕ) ^ j * (1 + 2 ^ (k - j)) = 2 ^ j * 2 ^ (l - j) := by
    calc (2 : ℕ) ^ j * (1 + 2 ^ (k - j)) = 2 ^ j + 2 ^ k := by
          rw [mul_add, mul_one, ← hkle]
      _ = 2 ^ l := hEq
      _ = 2 ^ j * 2 ^ (l - j) := hlle
  have hdiv : 1 + 2 ^ (k - j) = 2 ^ (l - j) :=
    Nat.mul_left_cancel (pow_pos (by norm_num : (0 : ℕ) < 2) j) hEq2
  have hkj1 : 1 ≤ k - j := by omega
  have hlj1 : 1 ≤ l - j := by omega
  obtain ⟨t, ht⟩ : ∃ t, (2 : ℕ) ^ (k - j) = t + t := by
    refine ⟨2 ^ (k - j - 1), ?_⟩
    conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega]
    rw [pow_succ]
    ring
  obtain ⟨s, hs⟩ : ∃ s, (2 : ℕ) ^ (l - j) = s + s := by
    refine ⟨2 ^ (l - j - 1), ?_⟩
    conv_lhs => rw [show l - j = (l - j - 1) + 1 by omega]
    rw [pow_succ]
    ring
  omega

/-- **Geometric host is wholly sum-free:** `SumFreeWrt (geomA m) (geomA m)`
(distinct pairs only, `TuranConflict.lean:13244-13245`). Hence
`M(geomA m) = m`: the whole host is a sum-free subset of itself. -/
theorem sumFreeWrt_geomA204 (m : ℕ) :
    Sub42PrefixBridge.SumFreeWrt (geomA204 m) (geomA204 m) := by
  intro a ha b hb hab hsum
  obtain ⟨ja, hja, rfl⟩ := mem_geomA204.mp ha
  obtain ⟨jb, hjb, rfl⟩ := mem_geomA204.mp hb
  obtain ⟨jl, hjl, hsuml⟩ := mem_geomA204.mp hsum
  have hne : ja ≠ jb := by
    intro h
    apply hab
    simp [h]
  have hnat : (2 : ℕ) ^ ja + 2 ^ jb = 2 ^ jl := by
    exact_mod_cast hsuml
  rcases lt_or_gt_of_ne hne with h | h
  · exact pow_two_add_ne204 h hnat
  · exact pow_two_add_ne204 h (by rw [add_comm] at hnat; exact hnat)

/-- Small instance, `decide`-verifiable as requested. -/
theorem geomA204_five_decide :
    geomA204 5 = ({1, 2, 4, 8, 16} : Finset ℤ) ∧
    Sub42PrefixBridge.SumFreeWrt (geomA204 5) (geomA204 5) ∧
    (geomA204 5).card = 5 := by
  refine ⟨by decide, sumFreeWrt_geomA204 5, geomA204_card 5⟩

/-- **`hno` fails for every `X ⊆ geomA m`** with `k ≤ |X|` (in
particular for `X = Y = geomA m`, any `k ≥ 1` with `k ≤ m`; the
`k ≥ 2` case of the directive is included). So verbatim
`ThresholdData` — whose `hno` field is exactly this — cannot hold
with `X ⊆ geomA m`, `Y ⊆ geomA m`. -/
theorem not_hno_geomA204 {m k : ℕ} {X Y : Finset ℤ}
    (hX : X ⊆ geomA204 m) (hY : Y ⊆ geomA204 m) (hkX : k ≤ X.card) :
    ¬ (∀ K ⊆ X, K.card = k →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) :=
  not_hno_of_sumFree204
    (sumFreeWrt_mono_left204 (sumFreeWrt_geomA204 m) hX) hY hkX

/-- Stage failure is impossible over `geomA m` (whenever the slice is
large enough to contain a `k`-block): `StageBlockExists` holds by
`stageBlockExists_of_sumFreeWrt_self204`. -/
theorem not_stageBlockFailure_geomA204 {m k i : ℕ} {Z : ℕ → Finset ℤ}
    {S : Finset ℤ}
    (hZ : Sub42PrefixBridge.PrefixFamily (geomA204 m) Z)
    (hk : k ≤ (Sub42PrefixBridge.stageCandidate Z i S).card) :
    Sub42PrefixBridge.StageBlockExists Z k i S :=
  stageBlockExists_of_sumFreeWrt_self204 hZ (sumFreeWrt_geomA204 m) hk

/-! ## §6. The `Mr < thr` ruling-out hypothesis for geometric hosts -/

/-- `hMboundReal` (`TuranConflict.lean:26908-26909`) applied to the
whole geometric host forces `Mr ≥ m`. -/
theorem geomA204_card_le_mr {m : ℕ} {Mr : ℝ}
    (hMbound : ∀ S : Finset ℤ, S ⊆ geomA204 m →
      Sub42PrefixBridge.SumFreeWrt S (geomA204 m) → (S.card : ℝ) ≤ Mr) :
    (m : ℝ) ≤ Mr := by
  have h := hMbound (geomA204 m) (Finset.Subset.refl _) (sumFreeWrt_geomA204 m)
  rwa [geomA204_card] at h

/-- Scale bound at the 1/13 threshold: for `x ≥ e`,
`(1/800)·oneThirteenthScale x·(x/log x) < exp x`. Crude bounds suffice:
`x^(1/13) ≤ x`, `(log x)^(-9/13) ≤ 1` (as `log x ≥ 1`), `x/log x ≤ x`,
and `exp x ≥ (1+x/2)² ≥ x²/4`. -/
theorem scale_mul_lt_exp204 {x : ℝ} (hx : Real.exp 1 ≤ x) :
    (1 / 800) * oneThirteenthScale x * (x / Real.log x) < Real.exp x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have h1x : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlogx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  have hpow_le : x ^ (1 / 13 : ℝ) ≤ x := by
    calc x ^ (1 / 13 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      _ = x := Real.rpow_one x
  have hlogpow_le : (Real.log x) ^ (-(9 / 13) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlogx (by norm_num)
  have hscale_le : oneThirteenthScale x ≤ x / 2 := by
    unfold oneThirteenthScale
    have h1 : (1 / 2 : ℝ) * x ^ (1 / 13 : ℝ) * (Real.log x) ^ (-(9 / 13) : ℝ)
        ≤ (1 / 2) * x * 1 := by
      refine mul_le_mul ?_ hlogpow_le ?_ ?_
      · exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      · exact Real.rpow_nonneg (by linarith) _
      · exact mul_nonneg (by norm_num) hxpos.le
    linarith
  have hdiv_le : x / Real.log x ≤ x := div_le_self hxpos.le hlogx
  have hprod_le : (1 / 800 : ℝ) * oneThirteenthScale x * (x / Real.log x)
      ≤ x ^ 2 / 1600 := by
    have hscale_nonneg : (0 : ℝ) ≤ oneThirteenthScale x := by
      have h1 : (0 : ℝ) ≤ x ^ (1 / 13 : ℝ) := Real.rpow_nonneg hxpos.le _
      have h2 : (0 : ℝ) ≤ (Real.log x) ^ (-(9 / 13) : ℝ) :=
        Real.rpow_nonneg (by linarith) _
      unfold oneThirteenthScale
      positivity
    calc (1 / 800 : ℝ) * oneThirteenthScale x * (x / Real.log x)
        ≤ (1 / 800) * (x / 2) * x := by
          refine mul_le_mul ?_ hdiv_le (div_nonneg hxpos.le (by linarith)) ?_
          · exact mul_le_mul_of_nonneg_left hscale_le (by norm_num)
          · exact mul_nonneg (by norm_num) (by linarith)
      _ = x ^ 2 / 1600 := by ring
  have hexp_ge : x ^ 2 / 4 ≤ Real.exp x := by
    have hsq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h2 : 1 + x / 2 ≤ Real.exp (x / 2) := by
      have h := Real.add_one_le_exp (x / 2)
      linarith
    have hsq2 : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h2 2
    have hge : x ^ 2 / 4 ≤ (1 + x / 2) ^ 2 := by nlinarith [hxpos.le]
    linarith
  have hx2pos : (0 : ℝ) < x ^ 2 := by positivity
  linarith

/-- **Geometric hosts are ruled out by `hMboundReal` + `hlt`.**
For `m ≥ 100`, `x = log m` (the Sub203 scale `x = log |A|`), and
`0 ≤ c ≤ 1/800` (the application range of
`exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`,
`TuranConflict.lean:26922`): the conjunction
`hMboundReal ∧ (Mr < c·⌊scale x⌋₊·(x/log x))` is impossible for
`A = geomA204 m`, since it would give
`m ≤ Mr < (1/800)·scale(log m)·((log m)/log log m) < exp(log m) = m`. -/
theorem geomA204_mr_lt_false {m : ℕ} (hm : 100 ≤ m) {c Mr : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 800)
    (hMbound : ∀ S : Finset ℤ, S ⊆ geomA204 m →
      Sub42PrefixBridge.SumFreeWrt S (geomA204 m) → (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * ((Nat.floor (oneThirteenthScale (Real.log (m : ℝ))) : ℝ)
      * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))))) :
    False := by
  set x : ℝ := Real.log (m : ℝ) with hxdef
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < 100 := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast hm)
  have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1_le_x : Real.exp 1 ≤ x := by
    rw [hxdef, Real.le_log_iff_exp_le hmpos]
    have hexp3 : Real.exp (Real.exp 1) ≤ Real.exp 3 := by
      apply Real.exp_le_exp.mpr
      have h := Real.exp_one_lt_d9
      linarith
    have h3val : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (Real.exp 1) ^ 3 ≤ (2.8 : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (Real.exp_pos 1).le _ 3
      have h := Real.exp_one_lt_d9
      linarith
    have h100 : (2.8 : ℝ) ^ 3 < 100 := by norm_num
    linarith
  have hlogx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1_le_x
    rwa [Real.log_exp] at h
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexp1_le_x
  have hscale_nonneg : 0 ≤ oneThirteenthScale x :=
    oneThirteenthScale_nonneg hxpos (by linarith)
  have hfloor_le : ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ≤ oneThirteenthScale x := Nat.floor_le hscale_nonneg
  have hdiv_nonneg : (0 : ℝ) ≤ x / Real.log x :=
    div_nonneg hxpos.le (by linarith)
  have hprod_le : c * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
        * (x / Real.log x)
      ≤ (1 / 800) * oneThirteenthScale x * (x / Real.log x) := by
    have h1 : ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x)
        ≤ oneThirteenthScale x * (x / Real.log x) :=
      mul_le_mul_of_nonneg_right hfloor_le hdiv_nonneg
    calc c * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x)
        = c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x)) := by
          ring
      _ ≤ c * (oneThirteenthScale x * (x / Real.log x)) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ (1 / 800) * (oneThirteenthScale x * (x / Real.log x)) := by
          apply mul_le_mul_of_nonneg_right hc
          exact mul_nonneg hscale_nonneg hdiv_nonneg
      _ = (1 / 800) * oneThirteenthScale x * (x / Real.log x) := by ring
  have hscale_lt := scale_mul_lt_exp204 hexp1_le_x
  have hm_le_mr : (m : ℝ) ≤ Mr := geomA204_card_le_mr hMbound
  have hexp_eq : Real.exp x = (m : ℝ) := by
    rw [hxdef, Real.exp_log hmpos]
  linarith

/-! ## §7. Finite core counterexample (diag/hno/stage core is consistent) -/

/-- Lower slice `L` of the finite core counterexample. -/
def coreL204 : Finset ℤ := {100, 101, 102, 103, 104, 190}

/-- Pair sums of `L` (distinct pairs): `201–207` (within the cluster)
and `290–294` (cross with `190`). All exceed `max L = 190`. -/
def coreP204 : Finset ℤ :=
  {201, 202, 203, 204, 205, 206, 207, 290, 291, 292, 293, 294}

/-- Host `A = L ∪ P` (disjoint, `P` the top part), `Y = A`. -/
def coreY204 : Finset ℤ := coreL204 ∪ coreP204

/-- Prefix family: `Z 0 = ∅`, `Z 1 = P` (top part), `Z i = Y` for `i ≥ 2`. -/
def coreZ204 : ℕ → Finset ℤ :=
  fun i => if i = 0 then ∅ else if i = 1 then coreP204 else coreY204

/-- **Finite core counterexample.** With `kf = 2`, `X = Xp' := L`,
`Xp := {100, 104, 190}`, `Y = Z 2 = A`, `i = 2`, `Sfail = ∅`:
positive host, `PrefixFamily A Z`, `X = stageCandidate Z 2 ∅`,
`Sfail` sum-free, `hno` at `kf = 2`, diagonal avoidance on `Xp`,
`kf < |Xp|`, `3kf ≤ |X|`, `0∉Y`, `d`-gap field with `d = |Y\X|` —
all hold (`decide` on the finite `∀∈`/`∃∈` components), but interval
completeness fails at `z = 2·100 = 200 ≤ 304 = max A` (`200 ∉ A`),
so the corrected contradiction of §3 does not apply: `n < 2a` is
exactly what is missing. This is a counterexample to the bare
diag+hno+stage core (the components Sub194's diag step consumes);
the astronomic numeric fields of verbatim `ThresholdData`
(near-ambient at `1+kf⁻²⁹`, raw bound, `hkbig`) and the actual
`oneThirteenthThreshold` value at `kf = 2` are scaled out, with
`kf < |Xp|` retained as the host-independent analytic consequence
proved in §1. -/
theorem core_counterexample204 :
    (∀ a ∈ coreY204, 0 < a) ∧
    Sub42PrefixBridge.PrefixFamily coreY204 coreZ204 ∧
    coreY204 = coreL204 ∪ coreP204 ∧
    (190 : ℤ) ∈ coreL204 ∧ (200 : ℤ) ∉ coreY204 ∧
    (∀ y ∈ coreY204, y ≤ 304) ∧
    Sub42PrefixBridge.stageCandidate coreZ204 2 ∅ = coreL204 ∧
    Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ) coreY204 ∧
    (∀ K ⊆ coreL204, K.card = 2 →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ coreY204) ∧
    (∀ a ∈ ({100, 104, 190} : Finset ℤ), a + a ∉ coreY204) ∧
    2 < ({100, 104, 190} : Finset ℤ).card ∧
    3 * 2 ≤ coreL204.card ∧ (0 : ℤ) ∉ coreY204 ∧
    (coreY204 \ coreL204).card ≤ (coreY204 \ coreL204).card := by
  have hpair : ∀ a ∈ coreL204, ∀ b ∈ coreL204, a ≠ b → a + b ∈ coreY204 := by
    decide
  have hdiag : ∀ a ∈ ({100, 104, 190} : Finset ℤ), a + a ∉ coreY204 := by
    decide
  have hpos : ∀ a ∈ coreY204, 0 < a := by decide
  have hup1 : ∀ t ∈ coreP204, ∀ y ∈ coreY204, t ≤ y → y ∈ coreP204 := by
    decide
  refine ⟨hpos, ⟨?_, ?_, ?_⟩, rfl, by decide, by decide, by decide, ?_, ?_,
    ?_, hdiag, by decide, by decide, by decide, le_rfl⟩
  · -- `Z i ⊆ A`
    intro i
    by_cases h0 : i = 0
    · simp [coreZ204, h0]
    by_cases h1 : i = 1
    · simp only [coreZ204, h0, h1, if_false, if_true]
      exact Finset.subset_union_right
    · simp only [coreZ204, h0, h1, if_false]
      exact Finset.Subset.refl _
  · -- monotone
    intro i
    by_cases h0 : i = 0
    · subst h0
      simp [coreZ204]
    by_cases h1 : i = 1
    · subst h1
      simp only [coreZ204, if_neg (by norm_num : ¬ (1 : ℕ) = 0),
        if_pos rfl, if_neg (by norm_num : ¬ (2 : ℕ) = 0),
        if_neg (by norm_num : ¬ (2 : ℕ) = 1)]
      exact Finset.subset_union_right
    · have hi2 : coreZ204 i = coreY204 := by
        simp [coreZ204, h0, h1]
      have hi3 : coreZ204 (i + 1) = coreY204 := by
        simp only [coreZ204]
        rw [if_neg (show i + 1 ≠ 0 by omega), if_neg (show i + 1 ≠ 1 by omega)]
      rw [hi2, hi3]
  · -- upward closure
    intro i t ht y hy hle
    by_cases h0 : i = 0
    · subst h0
      simp [coreZ204] at ht
    by_cases h1 : i = 1
    · subst h1
      simp only [coreZ204, if_neg h0, if_pos rfl] at ht ⊢
      exact hup1 t ht y hy hle
    · have hi : coreZ204 i = coreY204 := by simp [coreZ204, h0, h1]
      rw [hi]
      exact hy
  · -- stageCandidate identity
    have hZ2 : coreZ204 2 = coreY204 := by
      simp [coreZ204]
    have hZ1 : coreZ204 (2 - 1) = coreP204 := by
      simp [coreZ204]
    rw [Sub42PrefixBridge.stageCandidate, hZ2, hZ1]
    have hsub : (coreP204 - (∅ : Finset ℤ)) = ∅ := by simp
    rw [hsub, Finset.union_empty]
    -- `Y \ P = L` by finite computation
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hxY, hxP⟩
      -- membership disjunctions are finite; `decide` after `fin_cases`-style split
      have hxY' : x ∈ coreL204 ∨ x ∈ coreP204 := by
        simpa [coreY204] using hxY
      rcases hxY' with h | h
      · exact h
      · exact absurd h hxP
    · intro hxL
      refine ⟨?_, ?_⟩
      · exact Finset.mem_union_left _ hxL
      · have h190 : ∀ z ∈ coreL204, z ≤ 190 := by decide
        have hP201 : ∀ z ∈ coreP204, 201 ≤ z := by decide
        intro hzP
        have h1 := h190 x hxL
        have h2 := hP201 x hzP
        omega
  · -- `Sfail = ∅` sum-free
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  · -- `hno` at `kf = 2`
    intro K hKsub hKcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hKcard
    refine ⟨a, by simp, b, by simp, hab, hpair a (hKsub (by simp))
      b (hKsub (by simp)) hab⟩

/-! ## §7b. CE2 (Sub202): the diag lemma itself is false for arbitrary `A` -/

/-- **Sub202 CE2.** `A = {6,10,15,16,21,25}`, `Z 0 = {16,21,25}`,
`Z i = A` for `i ≥ 1`, `Sfail = ∅`, `kf = 2`, `Xp = stageCandidate Z 1 ∅
= {6,10,15}`, `Y = Z 1 = A`: `PrefixFamily`, slice identity, `hno`
(pair sums `16, 21, 25`), and diagonal avoidance (`2a ∈ {12,20,30}`,
none in `A`, although `12, 20 ≤ max A = 25`) all hold, but
`|Xp| < kf` is `3 < 2` — false. This refutes
`card_lt_kf_of_diag194`'s statement over arbitrary positive hosts;
its proof step `2a ≤ n ⇒ 2a ∈ Icc 1 n` (Sub194:316-318) is the exact
failure point. (CE2 does not satisfy the astronomic numeric fields
of verbatim `ThresholdData`; it refutes the diag+hno+upward lemma
under its exact hypotheses.) Finite components by `decide`. -/
theorem ce2_counterexample204 :
    (∀ a ∈ ({6, 10, 15, 16, 21, 25} : Finset ℤ), 0 < a) ∧
    Sub42PrefixBridge.PrefixFamily ({6, 10, 15, 16, 21, 25} : Finset ℤ)
      (fun i => if i = 0 then ({16, 21, 25} : Finset ℤ)
        else ({6, 10, 15, 16, 21, 25} : Finset ℤ)) ∧
    Sub42PrefixBridge.stageCandidate
        (fun i => if i = 0 then ({16, 21, 25} : Finset ℤ)
          else ({6, 10, 15, 16, 21, 25} : Finset ℤ)) 1 ∅
      = ({6, 10, 15} : Finset ℤ) ∧
    (∀ K ⊆ ({6, 10, 15} : Finset ℤ), K.card = 2 →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ ({6, 10, 15, 16, 21, 25} : Finset ℤ)) ∧
    (∀ a ∈ ({6, 10, 15} : Finset ℤ),
      a + a ∉ ({6, 10, 15, 16, 21, 25} : Finset ℤ)) ∧
    ¬ (({6, 10, 15} : Finset ℤ).card < 2) := by
  have hpair : ∀ a ∈ ({6, 10, 15} : Finset ℤ),
      ∀ b ∈ ({6, 10, 15} : Finset ℤ), a ≠ b →
      a + b ∈ ({6, 10, 15, 16, 21, 25} : Finset ℤ) := by decide
  have hup0 : ∀ t ∈ ({16, 21, 25} : Finset ℤ),
      ∀ y ∈ ({6, 10, 15, 16, 21, 25} : Finset ℤ), t ≤ y →
      y ∈ ({16, 21, 25} : Finset ℤ) := by decide
  refine ⟨by decide, ⟨?_, ?_, ?_⟩, by decide, ?_, by decide, by decide⟩
  · intro i
    by_cases h0 : i = 0
    · subst h0
      simp only [if_pos rfl]
      decide
    · simp only [if_neg h0]
      exact Finset.Subset.refl _
  · intro i
    by_cases h0 : i = 0
    · subst h0
      simp only [if_pos rfl, if_neg (by norm_num : ¬ (1 : ℕ) = 0)]
      decide
    · have h1 : (fun j => if j = 0 then ({16, 21, 25} : Finset ℤ)
          else ({6, 10, 15, 16, 21, 25} : Finset ℤ)) i
        = ({6, 10, 15, 16, 21, 25} : Finset ℤ) := by simp [h0]
      have h2 : (fun j => if j = 0 then ({16, 21, 25} : Finset ℤ)
          else ({6, 10, 15, 16, 21, 25} : Finset ℤ)) (i + 1)
        = ({6, 10, 15, 16, 21, 25} : Finset ℤ) := by simp [show i + 1 ≠ 0 by omega]
      rw [h1, h2]
  · intro i t ht y hy hle
    by_cases h0 : i = 0
    · subst h0
      simp only [if_pos rfl] at ht ⊢
      exact hup0 t ht y hy hle
    · have hi : (fun j => if j = 0 then ({16, 21, 25} : Finset ℤ)
          else ({6, 10, 15, 16, 21, 25} : Finset ℤ)) i
        = ({6, 10, 15, 16, 21, 25} : Finset ℤ) := by simp [h0]
      rw [hi]
      exact hy
  · intro K hKsub hKcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hKcard
    exact ⟨a, by simp, b, by simp, hab,
      hpair a (hKsub (by simp)) b (hKsub (by simp)) hab⟩

/-! ## §8. Near-ambient assembly for arbitrary hosts (counting route)

The genuine arbitrary-host contradiction is the counting/Freiman route
of `final_interval_bound166` (`Sub166AssemblyScale.lean:795-961`), not
vacuity: `exists_thresholdData203_of_Mr_lt` (Sub203; in-tree
`exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`,
`TuranConflict.lean:26904`, is the same production with the `∀S` A2
shape) → `ssv87_of_thresholdData` (`TuranConflict.lean:26977`) →
`exists_odd_N_and_embedding` → `hP1`/`hRep` at the produced tuple →
midpoint configuration in `X''.image f` → pullback along the Freiman-2
isomorphism contradicts `hno` (the stage-failure
`¬StageBlockExists` content). Every step except the `hP1`/`hRep`
package is discharged below from in-tree lemmas verbatim; that package
is the single named remaining hypothesis `CountingInput204 kf`
(both components in the exact `∀`-tuple shapes consumed at
`Sub166AssemblyScale.lean:807-832`, with `kf` free in place of
`⌊oneThirteenthScale x⌋₊`). Upstream, its `hP1` component is what
`InitFirstOrWeak196` (`Sub196InitCases.lean:1571`) + the diam-form
prime transfer (`Sub193FloorLen.hp1_193_of_diam_le`) would supply, and
its `hRep` component is the `ExtStageOrSmall181`-shape input; neither
is discharged here. -/

/-- **The single remaining counting input** (verbatim shapes of
`hP1exp166`/`hRep166`, `Sub166AssemblyScale.lean:807-832`, at free
`kf`): the midpoint bound at denominator `8·exp(363·kf)` and the
midpoint-extension representation bound, for every produced tuple
`(Xp, Dr, N, X'', f)` with the ssv87 package properties. -/
def CountingInput204 (kf : ℕ) : Prop :=
  (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    (((X''.image f).card : ℝ) ^ 2
      / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f))) ∧
  (∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
      (f : ℤ → ZMod N),
    Xp.Nonempty →
    ((Xp + Xp).card : ℝ) ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ) →
    X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
    ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
    Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
      (Sub57FinalAssembly.tau1Canon (X''.image f))
      (8 * Real.exp (363 * (kf : ℝ))) 1 0)

/-- **Arbitrary-host near-ambient lemma at the 1/13 threshold.**
For arbitrary positive finite host `A`, a Sub203 host prefix family
`HostPrefixFamily203 kf A Z t` (hence `PrefixFamily A Z`,
`Sub203HostPrefix.hostPrefixFamily203_toPrefixFamily`), the explicit
`RemovedBound203 Z t` hypothesis (Sub203's remaining stage input;
the `2·|Z(i-1)|` form, cf. CE1 in Sub202 §1 for why the `∀S` form
needs the greedy-card restriction), `hkbig`, `2 ≤ kf`, the `A1` and
`Mr < c·kf·(x/log x)` hypotheses of
`exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`
(`TuranConflict.lean:26910,26922`) with `x` free (Sub203 sets
`x = log A.card`), the real sum-free bound `hMboundReal` over
`S ⊆ A`, and the single named counting input `CountingInput204 kf`:
`False`. Proof: Sub203 production (`exists_thresholdData203_of_Mr_lt`)
→ ssv87 → embedding → Plünnecke modulus bound → `CountingInput204`
at the produced tuple → density/`tau1Canon` → collision threshold →
good-prefix extension → injective midpoint configuration → Freiman
pullback contradicting `hno`. This is
`final_conditional166`'s proof (`Sub166AssemblyScale.lean:850-959`)
with the interval discharge `sub80_hhost_discharge_interval`
replaced by the Sub203 host package; no interval property of `A` is
used. The geometric obstruction of §5–§6 is excluded at production:
`hMboundReal`+`hlt` cannot hold there (`geomA204_mr_lt_false`), and
`¬StageBlockExists` is false there (`not_stageBlockFailure_geomA204`). -/
theorem nearAmbient203_204 {A : Finset ℤ} {Z : ℕ → Finset ℤ} {kf t : ℕ}
    {c x Mr : ℝ}
    (hApos : ∀ a ∈ A, 0 < a)
    (hZ : Sub203HostPrefix.HostPrefixFamily203 kf A Z t)
    (hk2 : 2 ≤ kf)
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ))
    (hMboundReal : ∀ S : Finset ℤ, S ⊆ A →
      Sub42PrefixBridge.SumFreeWrt S A → (S.card : ℝ) ≤ Mr)
    (A1 : c * ((kf : ℝ) * (x / Real.log x)) < ((kf * t : ℕ) : ℝ))
    (hrem : Sub203HostPrefix.RemovedBound203 Z t)
    (hlt : Mr < c * ((kf : ℝ) * (x / Real.log x)))
    (hCounting204 : CountingInput204 kf) :
    False := by
  have hk1 : 1 ≤ kf := by omega
  have hkbig69 : (115200 : ℝ) * Sub69MdblBound.C1 ^ 2 ≤ (kf : ℝ) := hkbig
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl hk1
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf) ≤ 181 * (kf : ℝ) :=
    Sub69MdblBound.log_Mdbl_le_181 hk2 hkbig69
  obtain ⟨_i, _Sfail, d, _hi0, _hit, _hSsub, _hSfree, _hfail, hDle, _hnear,
    hdata⟩ :=
    Sub203HostPrefix.exists_thresholdData203_of_Mr_lt hApos hZ hk1 hkbig
      hMboundReal A1 hrem hlt
  have hthrX : oneThirteenthThreshold (1 / 1024) kf
      ≤ ((Sub203HostPrefix.stageCandidate203 Z _i _Sfail).card : ℝ) :=
    le_trans (Sub63QDChoice.threshold_le_D63 kf) (by exact_mod_cast hDle)
  have hdata2 := hdata
  obtain ⟨_hkX, _hXY, _h0Y, _hV, _hYpos, hno, _hnearX, _hdiff, _hdle,
    _hrawX, _hkbigX⟩ := hdata2
  obtain ⟨Y0, Xp, _hY0Y, hY0diag, hXpsub, hXpdouble, _hXpdiag, hXpne,
    hthrXp⟩ := ssv87_of_thresholdData hdata hthrX
  have havoid : ∀ y ∈ Y0 ∩ Sub203HostPrefix.stageCandidate203 Z _i _Sfail,
      y + y ∉ Z _i :=
    fun y hy => hY0diag y (Finset.mem_inter.mp hy).1
  obtain ⟨N, X'', f, hNodd, _hNgt, hNle, hX''sub, hX''card, hf⟩ :=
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
  obtain ⟨hP1exp204, hRep204⟩ := hCounting204
  have hP1S := hP1exp204 Xp (Sub69MdblBound.Dd kf) N X'' f hXpne hXpdouble
    hX''sub hX''card hf hNbound hNodd
  have hRepS := hRep204 Xp (Sub69MdblBound.Dd kf) N X'' f hXpne hXpdouble
    hX''sub hX''card hf hNbound hNodd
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
  have hKpos : (0 : ℝ) < (8 * Real.exp (363 * (kf : ℝ))) * 1 ^ 0 := by
    simp only [pow_zero, mul_one]
    positivity
  obtain ⟨τ, σ, _hτeq, _hσeq, hσnn, hpos, htauavg, hsigmaavg, hthresh2,
    _hτ1, _hclosed⟩ :=
    Sub59MidAvgExt.exists_tau_sigma_of_midAvgExtRep44
      (S := X''.image f) (k := kf)
      hNodd hSpos hKpos (Sub57FinalAssembly.tau1Canon_pos hSpos)
      (Sub57FinalAssembly.midRepSum44_eq_sum_midpointExt1 hNodd _).le
      rfl hRepS (by simpa only [pow_zero, mul_one] using hthresh)
  classical
  have hStep : ∀ r, r < kf → ∀ y ∈ goodPrefixes (X''.image f) τ r,
      σ r * (N : ℝ) ≤
        (((Finset.univ.filter
          (fun (a : ZMod N) =>
            Sub31ZModConfig.midpointGoodPred (X''.image f) r y a
            ∧ Fin.snoc y a ∈ goodPrefixes (X''.image f) τ (r + 1))).card
          : ℝ)) :=
    fun r hr y hy =>
      Sub38ExtensionEnergy.hStep_of_pairEnergy_avgHalf_forall
        (fun y' hy' => hpos r hr y' hy')
        (fun y' hy' => htauavg r hr y' hy')
        (fun y' hy' => hsigmaavg r hr y' hy') y hy
  obtain ⟨a, _haTuples, haInj, haS, haPair⟩ :=
    exists_injective_midpoint_config_of_good_prefixes
      (S := X''.image f) (τ := τ) (σ := σ) (k := kf)
      hσnn hStep hthresh2
  refine Sub31ZModConfig.false_of_zmod_pairwise_config_and_no_sumfree
    ((hX''sub.trans hXpsub).trans Finset.inter_subset_right)
    (hX''sub.trans hXpsub) havoid hf hno haS haInj (fun i j hij => ?_)
  obtain ⟨c0, hc0mem, hcEq, -, -⟩ := haPair i j hij
  exact ⟨c0, hc0mem, hcEq⟩

end Erdos787Analytic.Sub204HostContra

#print axioms Erdos787Analytic.Sub204HostContra.kf_lt_card_of_threshold204
#print axioms Erdos787Analytic.Sub204HostContra.two_add_notMem_A204
#print axioms Erdos787Analytic.Sub204HostContra.card_lt_kf_of_diag_interval204
#print axioms Erdos787Analytic.Sub204HostContra.false_of_produced204_of_interval204
#print axioms Erdos787Analytic.Sub204HostContra.false_of_produced204
#print axioms Erdos787Analytic.Sub204HostContra.lt_of_mem_stageCandidate204
#print axioms Erdos787Analytic.Sub204HostContra.add_notMem_A_of_stageCandidate204
#print axioms Erdos787Analytic.Sub204HostContra.not_hno_of_sumFree204
#print axioms Erdos787Analytic.Sub204HostContra.stageBlockExists_of_sumFreeWrt_self204
#print axioms Erdos787Analytic.Sub204HostContra.sumFreeWrt_geomA204
#print axioms Erdos787Analytic.Sub204HostContra.not_hno_geomA204
#print axioms Erdos787Analytic.Sub204HostContra.geomA204_mr_lt_false
#print axioms Erdos787Analytic.Sub204HostContra.core_counterexample204
#print axioms Erdos787Analytic.Sub204HostContra.ce2_counterexample204
#print axioms Erdos787Analytic.Sub204HostContra.nearAmbient203_204
