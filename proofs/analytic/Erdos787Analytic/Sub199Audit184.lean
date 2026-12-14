import Erdos787Analytic.TuranConflict

/-!
# Sub199 audit of `ProducedTuple184` (scratch only)

Scratch: `C:\Temp\opencode\sub199_audit184.lean`. No `sorry`/`native_decide`.
No edits to `proofs/`, `verify_all.py`, `README`. No `lake build`.

Audit question: is `Sub194HrepP1prod.false_of_produced194`
(`ProducedTuple184 -> False`) a genuine inconsistency of in-tree export
statements, or an artifact of a `ProducedTuple184` component stronger
than its export lemma?

Method in this file:
* Part 1-2 below are Sub194 (`Sub194HrepP1prod.lean:182-329`, itself a
  verbatim adaptation of Sub193 Parts 1-2) with `194` renamed to `199`.
* Part 3 (new) re-derives the contradiction twice from audited exports
  only: (a) `false_of_audited_components199` assumes exactly the five
  export components Sub194 consumes, typed as the in-tree statements
  (ThresholdData fields 2/6/11, ssv87 diagonal + threshold export,
  PrefixFamily); (b) `false_of_prefix_threshold_ssv199` assumes only
  `PrefixFamily`, `ThresholdData`, `thr <= |X|` and *invokes* the
  in-tree `Sub87IntervalFinal.ssv87_of_thresholdData` to obtain the
  ssv87 components, instead of trusting copies inside a tuple.
* `ProducedTuple184` below is a verbatim copy of
  `Sub184StageProd.lean:1713-1745` (Sub184 olean is absent in this tree;
  this matches Sub194's established scratch pattern).
* `produced_package199` is Sub184's `produced_package184`
  (`Sub184StageProd.lean:1747-1979`) verbatim, renamed; its proof uses
  only TuranConflict lemmas (Sub80/Sub42/Sub47/Sub87/Sub29/Sub26), so
  it elaborates against the TuranConflict olean. This makes the
  combined package theorem fully Lean-checked in scratch.
* Combined: `false_of_package199`, `mr_ge_of_package199`.

Full component-by-component audit with file:line quotes is in
`C:\Temp\opencode\sub199_audit184.md`.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub199Audit184

/-! ## Part 1: threshold beats the polynomial at the `hkbig` scale
(verbatim Sub193 Part 1, renamed `_199`) -/

/-- `1 ≤ C₁` for `C₁ = 2³⁶·(3/2)¹³` (verbatim `one_le_C1expr193`). -/
theorem one_le_C1expr199 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
  simpa using mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)

/-- **Threshold lower bound** (verbatim `coeff_mul_pow_lt_threshold193`).
Under `115200·C₁² ≤ kf` (`ThresholdData.hkbig`),
`691200·C₁²·kf³⁰ < oneThirteenthThreshold (1/1024) kf`. -/
theorem coeff_mul_pow_lt_threshold199 {kf : ℕ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ)) :
    691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 30
      < oneThirteenthThreshold (1 / 1024) kf := by
  set E : ℝ := (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 with hEdef
  set K : ℝ := (kf : ℝ) with hKdef
  have hE1 : (1 : ℝ) ≤ E := by rw [hEdef]; exact one_le_C1expr199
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

/-- **The threshold export forces `kf < |Xp|`** (verbatim
`kf_lt_card_of_threshold193`). -/
theorem kf_lt_card_of_threshold199 {kf : ℕ} {Xp : Finset ℤ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ))
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) :
    kf < Xp.card := by
  by_contra hnot
  push_neg at hnot
  have hgt := coeff_mul_pow_lt_threshold199 hkbig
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

/-! ## Part 2: diagonal avoidance + upward closure + `hno` forces `|Xp| < kf`
(Sub193 Part 2 with `X := stageCandidate Z i Sfail`, `Y := Z i` inlined) -/

/-- **Upper bound `|Xp| < kf`.** Every `a ∈ Xp` satisfies
`⌊exp x⌋₊ < a + a`: `a ∈ Z i ⊆ Icc 1 n`, and if `a + a ≤ n` then
upward closure of the `PrefixFamily` puts `a + a ∈ Z i`,
contradicting diagonal avoidance. A `kf`-subset of `Xp` (if
`kf ≤ |Xp|`) then contradicts `hno`, since pair sums exceed `n`. -/
theorem card_lt_kf_of_diag199 {x : ℝ} {kf : ℕ} {Z : ℕ → Finset ℤ} {i : ℕ}
    {Sfail Xp : Finset ℤ}
    (hPref : Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z)
    (hXY : Sub42PrefixBridge.stageCandidate Z i Sfail ⊆ Z i)
    (hno : ∀ K ⊆ Sub42PrefixBridge.stageCandidate Z i Sfail, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z i)
    (hXpX : Xp ⊆ Sub42PrefixBridge.stageCandidate Z i Sfail)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Z i) :
    Xp.card < kf := by
  by_contra hnot
  push_neg at hnot
  have hgt : ∀ a ∈ Xp, ((Nat.floor (Real.exp x) : ℕ) : ℤ) < a + a := by
    intro a ha
    have haZi : a ∈ Z i := hXY (hXpX ha)
    have haIcc := hPref.1 i haZi
    rw [Finset.mem_Icc] at haIcc
    by_contra hle
    push_neg at hle
    have hmemIcc : a + a ∈ Finset.Icc (1 : ℤ)
        ((Nat.floor (Real.exp x) : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr ⟨by linarith, hle⟩
    have hle2 : a ≤ a + a := by linarith
    have hmem : a + a ∈ Z i := hPref.2.2 i a haZi (a + a) hmemIcc hle2
    exact hdiag a ha hmem
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hnot
  obtain ⟨a, haT, b, hbT, _hab, hsumY⟩ :=
    hno T (hTsub.trans hXpX) hTcard
  have hsumIcc := hPref.1 i hsumY
  rw [Finset.mem_Icc] at hsumIcc
  have ha2 := hgt a (hTsub haT)
  have hb2 := hgt b (hTsub hbT)
  linarith

/-! ## Part 3 (new): re-derivation from audited export statements only

(a) `false_of_audited_components199` assumes exactly the components
Sub194 consumes, each typed as its in-tree export statement:
`hPref` = `PrefixFamily` (`TuranConflict.lean:13251-13254`, upward
closure is the third component `hPref.2.2`);
`hXY`, `hno`, `hkbig` = fields 2, 6, 11 of `ThresholdData`
(`TuranConflict.lean:11830-11840`: `X ⊆ Y`, distinct-pair `hno`,
`115200 * C₁^2 ≤ k`);
`hXpsub`, `hdiag`, `hthrXp` = components of
`Sub87IntervalFinal.ssv87_of_thresholdData`
(`TuranConflict.lean:26977-26986`: `Xp ⊆ Y0 ∩ X`,
`∀ a ∈ Xp, a + a ∉ Y`, `thr ≤ 691200 * C₁^2 * k^29 * |Xp|`).
The diagonal hypothesis is the ssv87 statement itself, *not*
`SumFreeWrt` (`TuranConflict.lean:13244-13245`), which is
distinct-pair only (`a ≠ b → a + b ∉ A`). -/
theorem false_of_audited_components199 {x : ℝ} {kf : ℕ} {Z : ℕ → Finset ℤ} {i : ℕ}
    {Sfail Xp Y0 : Finset ℤ}
    (hPref : Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z)
    (hXY : Sub42PrefixBridge.stageCandidate Z i Sfail ⊆ Z i)
    (hno : ∀ K ⊆ Sub42PrefixBridge.stageCandidate Z i Sfail, K.card = kf →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z i)
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ))
    (hXpsub : Xp ⊆ Y0 ∩ Sub42PrefixBridge.stageCandidate Z i Sfail)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Z i)
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) : False := by
  have h1 := card_lt_kf_of_diag199 hPref hXY hno
    (hXpsub.trans Finset.inter_subset_right) hdiag
  have h2 := kf_lt_card_of_threshold199 hkbig hthrXp
  omega

/-! (b) Stronger form: no ssv87 components are assumed at all. Only
`PrefixFamily`, `ThresholdData` and the ssv87 hypothesis
`oneThirteenthThreshold (1/1024) kf ≤ |X|` are assumed; the ssv87
components are obtained by invoking the in-tree
`Sub87IntervalFinal.ssv87_of_thresholdData`. Hence the subset of
`ProducedTuple184` components `{PrefixFamily, ThresholdData, thr ≤ |X|}`
is already inconsistent (at the `hkbig` scale), independently of every
other tuple component. -/
theorem false_of_prefix_threshold_ssv199 {x : ℝ} {kf : ℕ} {Z : ℕ → Finset ℤ} {i : ℕ}
    {Sfail : Finset ℤ} {d : ℕ}
    (hPref : Sub42PrefixBridge.PrefixFamily
      (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) Z)
    (hdata : Sub39FinalAssembly.ThresholdData kf
      (Sub42PrefixBridge.stageCandidate Z i Sfail) (Z i) d)
    (hthrX : oneThirteenthThreshold (1 / 1024) kf
      ≤ ((Sub42PrefixBridge.stageCandidate Z i Sfail).card : ℝ)) :
    False := by
  obtain ⟨Y0, Xp, _hY0sub, _hY0diag, hXpsub, _hdouble, hdiag, _hne, hthrXp⟩ :=
    Sub87IntervalFinal.ssv87_of_thresholdData hdata hthrX
  obtain ⟨_, hXY, _, _, _, hno, _, _, _, _, hkbig⟩ := hdata
  exact false_of_audited_components199 hPref hXY hno hkbig hXpsub hdiag hthrXp

def ProducedTuple184 {x : ℝ} {N : ℕ} [NeZero N] (Xp X'' : Finset ℤ)
    (f : ℤ → ZMod N) : Prop :=
  ∃ (t : ℕ) (Z : ℕ → Finset ℤ) (i : ℕ) (Sfail Y0 : Finset ℤ) (d : ℕ),
    Sub42PrefixBridge.PrefixFamily
        (Finset.Icc 1 (((Nat.floor (Real.exp x)) : ℕ) : ℤ)) Z ∧
    (∀ j, 0 < j → j ≤ t →
      (Z j).card = 2 * Sub63QDChoice.D63 (Nat.floor (oneThirteenthScale x))
        * Sub63QDChoice.Q63 (Nat.floor (oneThirteenthScale x)) x ^ j) ∧
    0 < i ∧ Sfail ⊆ Z (i - 1) ∧
    Sub42PrefixBridge.SumFreeWrt Sfail
      (Finset.Icc 1 (((Nat.floor (Real.exp x)) : ℕ) : ℤ)) ∧
    Sub39FinalAssembly.ThresholdData (Nat.floor (oneThirteenthScale x))
      (Sub42PrefixBridge.stageCandidate Z i Sfail) (Z i) d ∧
    oneThirteenthThreshold (1 / 1024) (Nat.floor (oneThirteenthScale x))
      ≤ ((Sub42PrefixBridge.stageCandidate Z i Sfail).card : ℝ) ∧
    Y0 ⊆ Z i ∧ (∀ y ∈ Y0, y + y ∉ Z i) ∧
    Xp ⊆ Y0 ∩ Sub42PrefixBridge.stageCandidate Z i Sfail ∧
    ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x)) * (Xp.card : ℝ) ∧
    (∀ a ∈ Xp, a + a ∉ Z i) ∧ Xp.Nonempty ∧
    oneThirteenthThreshold (1 / 1024) (Nat.floor (oneThirteenthScale x))
      ≤ 691200 * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
          * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) ^ 29 * (Xp.card : ℝ) ∧
    (∀ K ⊆ Sub42PrefixBridge.stageCandidate Z i Sfail,
      K.card = Nat.floor (oneThirteenthScale x) →
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Z i) ∧
    Odd N ∧ 4 * (2 • Xp - 2 • Xp).card < N ∧ N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
    X'' ⊆ Xp ∧ ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
    IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
    ((N : ℝ) ≤ 8 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4
      * (Xp.card : ℝ) + 1) ∧
    ∃ (q : ℕ) (lam : ZMod q) (lo hi : ℕ), lo ≤ hi ∧ hi - lo ≤ (q - 1) / 2 ∧
      ∀ a ∈ X'', lo ≤ (lam * (a : ZMod q)).val ∧ (lam * (a : ZMod q)).val ≤ hi

/-! ## Part 4: the same contradiction routed through (b)

Only three components of the copied `ProducedTuple184` are consumed:
`hPref` (`Sub184StageProd.lean:1716-1717`), `hdata`
(`Sub184StageProd.lean:1724-1725`) and `hthrX`
(`Sub184StageProd.lean:1726-1727`). The ssv87 components inside the
tuple (`Xp ⊆ Y0 ∩ X`, diagonal, threshold export, doubling) are *not*
trusted here; they are re-obtained from
`Sub87IntervalFinal.ssv87_of_thresholdData` inside
`false_of_prefix_threshold_ssv199`. -/
theorem false_of_produced199 {x : ℝ} {N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple184 (x := x) Xp X'' f) : False := by
  obtain ⟨_t, _Z, _i, _Sfail, _Y0, _d, hPref, _hcard, _hi0, _hSf, _hSfree,
    hdata, hthrX, _hY0sub, _hY0diag, _hXpsub, _hdouble, _hdiag, _hXpne,
    _hthrXp, _hno184, _hNodd, _hNgt, _hNle, _hXsub, _hhalf, _hf, _hNbound,
    _hinterval⟩ := hprod
  exact false_of_prefix_threshold_ssv199 hPref hdata hthrX

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem produced_package199 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      * (x / Real.log x))) :
    ∃ (t : ℕ) (Z : ℕ → Finset ℤ) (Xp : Finset ℤ) (N : ℕ) (_inst : NeZero N)
        (X'' : Finset ℤ) (f : ℤ → ZMod N),
      @ProducedTuple184 x N _inst Xp X'' f := by
  set kf := Nat.floor (oneThirteenthScale x) with hkfdef
  obtain ⟨t, Z, hApos, hZpref, _hMbound, hA1, hA2, hkbig60, hDthr, _hk2,
    _htle, _htgt, hZcard, _hZstep⟩ :=
    Sub80HHostDischarge.sub80_hhost_discharge_interval hx hx61 hc0 hc hMboundReal
  -- Stage-failure data at a single stage (replication of
  -- `exists_thresholdData_and_threshold_le_card_of_Mr_lt_scaled`, retaining i,Sfail).
  have hfree_empty : Sub42PrefixBridge.SumFreeWrt (∅ : Finset ℤ)
      (Finset.Icc 1 (((Nat.floor (Real.exp x)) : ℕ) : ℤ)) := by
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  have hMr_nonneg : (0 : ℝ) ≤ Mr := by
    have h0 := hMboundReal ∅ (Finset.empty_subset _) hfree_empty
    simpa using h0
  set Mnat : ℕ := Nat.floor Mr with hMnatdef
  have hMboundNat : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      S.card ≤ Mnat := by
    intro S hS hfree
    exact Nat.le_floor (hMboundReal S hS hfree)
  have hlt_nat : (Mnat : ℝ)
      < c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ) * (x / Real.log x)) :=
    lt_of_le_of_lt (Nat.floor_le hMr_nonneg) hlt
  have hstage := Sub42PrefixBridge.exists_stageFailureNearAmbientData_of_M_lt_threshold
    (M := Mnat) hApos hZpref hMboundNat hA1 hA2 hlt_nat
  obtain ⟨i, Sfail, X, Y, hi0, hSfailsub, hSfree, hXeq, hYeq, hDX, hnearX, hnoX,
    _hfail⟩ := hstage
  subst hXeq
  subst hYeq
  obtain ⟨d, hdata⟩ :=
    Sub47StageToThreshold.sub47_exists_thresholdData_of_stageData
      hApos (hZpref.1 i) hkbig60 hDthr rfl rfl hDX hnearX hnoX
  have hthrX : oneThirteenthThreshold (1 / 1024) kf
      ≤ ((Sub42PrefixBridge.stageCandidate Z i Sfail).card : ℝ) :=
    le_trans hDthr (by exact_mod_cast hDX)
  obtain ⟨Y0, Xp, hY0sub, hY0diag, hXpsub, hXpdouble, hXpdiag, hXpne, hthrXp⟩ :=
    Sub87IntervalFinal.ssv87_of_thresholdData hdata hthrX
  -- Odd modulus (Beker/Ruzsa range).
  obtain ⟨N, hNodd, hNgt, hNle⟩ :=
    Sub29Pullback.exists_odd_N_twice (2 • Xp - 2 • Xp).card
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  haveI : NeZero N := ⟨hNpos.ne'⟩
  -- Beker/Ruzsa construction, replicated from
  -- `Sub26FreimanEmb.exists_subset_isAddFreimanIso_zmod` retaining q,lam,lo,hi.
  set D : Finset ℤ := 2 • Xp - 2 • Xp with hDdef
  obtain ⟨m, hmX, hm⟩ := Xp.exists_min_image id hXpne
  obtain ⟨M, hMX, hM⟩ := Xp.exists_max_image id hXpne
  have hmle : ∀ a ∈ Xp, m ≤ a := fun a ha => hm a ha
  have hMle : ∀ a ∈ Xp, a ≤ M := fun a ha => hM a ha
  have hmM : m ≤ M := hmle M hMX
  set R : ℕ := (M - m).toNat with hRdef
  have hRcast : ((R : ℤ)) = M - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hmM)
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (2 * R + 3)
  haveI : Fact q.Prime := ⟨hqprime⟩
  haveI : NeZero q := ⟨hqprime.pos.ne'⟩
  have hq2 : 2 ≤ q := hqprime.two_le
  have hqpos : 0 < q := hqprime.pos
  have hdiamD : ∀ d ∈ D, |d| < (q : ℤ) := by
    intro d hd
    rw [hDdef, two_nsmul] at hd
    obtain ⟨piz, hpiz, s, hs, hps⟩ := Finset.mem_sub.mp hd
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hpiz
    obtain ⟨c, hc, e, he, hce⟩ := Finset.mem_add.mp hs
    have hd_eq : d = (a + b) - (c + e) := by linarith
    have hqlt0 : 2 * (M - m) < (q : ℤ) := by
      have hnat : 2 * R < q := by omega
      have h1 : (2 : ℤ) * (R : ℤ) < (q : ℤ) := by exact_mod_cast hnat
      rwa [hRcast] at h1
    rw [hd_eq, abs_lt]
    have h1 := hmle a ha
    have h2 := hMle a ha
    have h3 := hmle b hb
    have h4 := hMle b hb
    have h5 := hmle c hc
    have h6 := hMle c hc
    have h7 := hmle e he
    have h8 := hMle e he
    constructor <;> linarith
  have hdcast : ∀ d ∈ D, d ≠ 0 → (d : ZMod q) ≠ 0 := by
    intro d hd hd0 hcast
    exact hd0 (Sub26FreimanEmb.eq_zero_of_natCast_dvd_of_abs_lt
      ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp hcast) (hdiamD d hd))
  obtain ⟨lam, hlam0, hlamgood⟩ :=
    Sub26FreimanEmb.exists_good_dilation (D := D) (N := N) (q := q)
      hqprime hNgt hdiamD
  set v : ℤ → ℕ := fun a => (lam * (a : ZMod q)).val with hvdef
  have hvlt : ∀ a ∈ Xp, v a < q := fun a _ => ZMod.val_lt _
  have hvgcast : ∀ a, ((v a : ℕ) : ZMod q) = lam * (a : ZMod q) := by
    intro a
    simp only [hvdef]
    exact ZMod.natCast_zmod_val _
  obtain ⟨X'', hX''sub, hX''card, lo, hi, hlohi, hlen, hSbound⟩ :=
    Sub26FreimanEmb.exists_subset_half_and_interval_of_val_lt
      (X' := Xp) (v := v) (q := q) hq2 hvlt
  set f : ℤ → ZMod N := fun a => (((v a : ℤ)) : ZMod N) with hfdef
  have hiff : ∀ a ∈ X'', ∀ b ∈ X'', ∀ c ∈ X'', ∀ d ∈ X'',
      (f a + f b = f c + f d ↔ a + b = c + d) := by
    intro a ha b hb c hc d hd
    have haX : a ∈ Xp := hX''sub ha
    have hbX : b ∈ Xp := hX''sub hb
    have hcX : c ∈ Xp := hX''sub hc
    have hdX : d ∈ Xp := hX''sub hd
    have hbnd : ∀ x ∈ X'', (lo : ℤ) ≤ ((v x : ℤ)) ∧ ((v x : ℤ)) ≤ (hi : ℤ) :=
      fun x hx => ⟨by exact_mod_cast (hSbound x hx).1,
        by exact_mod_cast (hSbound x hx).2⟩
    have hlen_int : 2 * ((hi : ℤ) - (lo : ℤ)) ≤ (q : ℤ) - 1 := by
      have hnat : 2 * (hi - lo) ≤ q - 1 := by omega
      zify [hlohi, show 1 ≤ q by omega] at hnat
      exact hnat
    set Δ : ℤ := ((v a : ℤ) + (v b : ℤ)) - ((v c : ℤ) + (v d : ℤ)) with hΔdef
    have hΔabs : |Δ| < (q : ℤ) := by
      have h1 := hbnd a ha
      have h2 := hbnd b hb
      have h3 := hbnd c hc
      have h4 := hbnd d hd
      rw [hΔdef, abs_lt]
      constructor <;>
        linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hlen_int]
    set d0 : ℤ := (a + b) - (c + d) with hd0def
    have hd0D : d0 ∈ D :=
      Sub26FreimanEmb.sub_mem_two_nsmul_sub_two_nsmul haX hbX hcX hdX
    have hd0abs : |d0| < (q : ℤ) := hdiamD d0 hd0D
    have hcastqΔ : ((Δ : ℤ) : ZMod q) = lam * ((d0 : ℤ) : ZMod q) := by
      rw [hΔdef, hd0def]
      push_cast
      rw [hvgcast a, hvgcast b, hvgcast c, hvgcast d]
      ring
    have hcastNΔ : ((Δ : ℤ) : ZMod N) = f a + f b - (f c + f d) := by
      rw [hΔdef]
      simp only [hfdef]
      push_cast
      ring
    constructor
    · intro hsumf
      have hΔ0cast : ((Δ : ℤ) : ZMod N) = 0 := by
        rw [hcastNΔ, hsumf, sub_self]
      have hNdvd : (N : ℤ) ∣ Δ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hΔ0cast
      by_cases hd0z : d0 = 0
      · linarith
      · exfalso
        have hd0cast : (d0 : ZMod q) ≠ 0 := hdcast d0 hd0D hd0z
        have hΔne : Δ ≠ 0 := by
          intro hΔz
          have hzz : lam * ((d0 : ℤ) : ZMod q) = 0 := by
            rw [← hcastqΔ, hΔz]
            simp
          rcases mul_eq_zero.mp hzz with h | h
          · exact hlam0 h
          · exact hd0cast h
        set r : ℕ := (lam * ((d0 : ℤ) : ZMod q)).val with hrdef
        have hprod0 : lam * ((d0 : ℤ) : ZMod q) ≠ 0 :=
          mul_ne_zero hlam0 hd0cast
        have hrpos : 0 < r :=
          Nat.pos_of_ne_zero (fun hv => hprod0 ((ZMod.val_eq_zero _).mp hv))
        have hrlt : r < q := ZMod.val_lt _
        have hcastΔr : ((Δ : ℤ) : ZMod q) = ((r : ℤ) : ZMod q) := by
          rw [hcastqΔ, Int.cast_natCast]
          exact (ZMod.natCast_zmod_val _).symm
        have hdvdq : (q : ℤ) ∣ ((r : ℤ) - Δ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub Δ (r : ℤ) q).mp hcastΔr
        have hcases : Δ = (r : ℤ) ∨ Δ = (r : ℤ) - (q : ℤ) :=
          Sub26FreimanEmb.eq_or_eq_sub_of_dvd_sub_of_abs_lt hqpos hdvdq hΔabs hrlt
        have hrBad : N ∣ r ∨ N ∣ (q - r) := by
          rcases hcases with hΔr | hΔr
          · left
            have hNdvd' : (N : ℤ) ∣ ((r : ℤ)) := hΔr ▸ hNdvd
            exact_mod_cast hNdvd'
          · right
            have h1 : (N : ℤ) ∣ ((q : ℤ) - (r : ℤ)) := by
              rw [hΔr] at hNdvd
              have h2 := dvd_neg.mpr hNdvd
              simpa using h2
            have hqr : (((q - r : ℕ)) : ℤ) = (q : ℤ) - (r : ℤ) := by
              rw [Nat.cast_sub hrlt.le]
            rw [← hqr] at h1
            exact_mod_cast h1
        exact hlamgood d0 hd0D hd0z hrBad
    · intro hℤsum
      have hΔz : Δ = 0 := by
        apply Sub26FreimanEmb.eq_zero_of_natCast_dvd_of_abs_lt _ hΔabs
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd Δ q, hcastqΔ]
        have hd0z2 : d0 = 0 := sub_eq_zero.mpr hℤsum
        rw [hd0z2]
        simp
      have h0 : ((Δ : ℤ) : ZMod N) = 0 := by
        rw [hΔz]
        simp
      rw [hcastNΔ] at h0
      exact sub_eq_zero.mp h0
  have hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f :=
    Sub26FreimanEmb.isAddFreimanIso_of_pairwise_zmod hiff
  have hhalf : ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) := by
    have hcast : (Xp.card : ℝ) ≤ 2 * (X''.card : ℝ) := by exact_mod_cast hX''card
    linarith
  have hNbound : (N : ℝ)
      ≤ 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) + 1 := by
    have hplun := card_two_nsmul_sub_two_nsmul_le_real hXpne hXpdouble
    have h1 : (N : ℝ) ≤ ((8 * (2 • Xp - 2 • Xp).card + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNle
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_left hplun (show (0 : ℝ) ≤ 8 by norm_num)
    have heq : (8 : ℝ) * ((Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ))
        = 8 * (Sub69MdblBound.Dd kf) ^ 4 * (Xp.card : ℝ) := by ring
    rw [heq] at h2
    linarith
  refine ⟨t, Z, Xp, N, inferInstance, X'', f, t, Z, i, Sfail, Y0, d,
    hZpref, hZcard, hi0, hSfailsub, hSfree, hdata, hthrX, hY0sub, hY0diag,
    hXpsub, hXpdouble, hXpdiag, hXpne, hthrXp, hnoX, hNodd, hNgt, hNle,
    hX''sub, hhalf, hf, hNbound, q, lam, lo, hi, hlohi, hlen, hSbound⟩

/-! ## Part 5: exact combined package theorem (verdict (A) form)

`produced_package199` above is `produced_package184`
(`Sub184StageProd.lean:1749-1765` statement; proof
`Sub184StageProd.lean:1766-1979`) verbatim renamed, over the verbatim
copied `ProducedTuple184`. Hence, with `kf := ⌊oneThirteenthScale x⌋₊`:

`false_of_package199`: the hypotheses of `produced_package184`
(including `hlt : Mr < c * (kf * (x / log x))`) imply `False`.

`mr_ge_of_package199`: dropping `hlt`, the same hypotheses imply
`c * (kf * (x / log x)) ≤ Mr`, by contradiction (`not_le`). -/
theorem false_of_package199 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hlt : Mr < c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      * (x / Real.log x))) : False := by
  obtain ⟨_t, _Z, Xp, N, hinst, X'', f, hprod⟩ :=
    produced_package199 hx hx61 hc0 hc hMboundReal hlt
  haveI := hinst
  exact false_of_produced199 hprod

theorem mr_ge_of_package199 {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr) :
    c * (((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      * (x / Real.log x)) ≤ Mr := by
  by_contra hlt
  exact false_of_package199 hx hx61 hc0 hc hMboundReal (not_le.mp hlt)

end Erdos787Analytic.Sub199Audit184

#print axioms Erdos787Analytic.Sub199Audit184.coeff_mul_pow_lt_threshold199
#print axioms Erdos787Analytic.Sub199Audit184.kf_lt_card_of_threshold199
#print axioms Erdos787Analytic.Sub199Audit184.card_lt_kf_of_diag199
#print axioms Erdos787Analytic.Sub199Audit184.false_of_audited_components199
#print axioms Erdos787Analytic.Sub199Audit184.false_of_prefix_threshold_ssv199
#print axioms Erdos787Analytic.Sub199Audit184.false_of_produced199
#print axioms Erdos787Analytic.Sub199Audit184.produced_package199
#print axioms Erdos787Analytic.Sub199Audit184.false_of_package199
#print axioms Erdos787Analytic.Sub199Audit184.mr_ge_of_package199
