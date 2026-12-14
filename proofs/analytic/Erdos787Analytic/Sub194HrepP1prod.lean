import Erdos787Analytic.Sub169Hp1Midpoint
import Erdos787Analytic.Sub166AssemblyScale
import Erdos787Analytic.TuranConflict

/-!
# Sub194: `hP1prod` / `hRepprod` for `ProducedTuple184` — both discharged

Scratch only: `C:\Temp\opencode\sub194_hrepP1prod.lean`. No
`sorry`/`native_decide`. No edits to `proofs/`, `verify_all.py`, `README`.
Imports use only modules with built oleans (`Sub169Hp1Midpoint`,
`Sub166AssemblyScale`, `TuranConflict`); `ProducedTuple184` below is a
**verbatim copy** of the definition in
`C:\Users\skaya\Desktop\temp\proofs\analytic\Erdos787Analytic\Sub184StageProd.lean:1713-1745`
(same body, inside this scratch namespace), and Parts 1–2 are verbatim
adaptations of Sub193's `sub193_floorlen.lean` Parts 1–2 (renamed
`…194`, `Y := Z i` inlined).

## Verdict (loud flag)

**`ProducedTuple184` is inconsistent.** Hence the `hP1prod` and
`hRepprod` inputs of `Sub184StageProd.final_conditional_produced184_exp`
(`sub184_stageprod.lean:1995-2006`) both hold **vacuously**, with no
remaining hypothesis at all: no `InitMid167Weak186` (Sub192/Sub186),
no `hk88`, no `FloorLeN`-type input, no diameter bound. Theorems:
`false_of_produced194`, `hP1prod194`, `hRepprod194` below (the last two
stated in exactly the ∀-shapes consumed by
`final_conditional_produced184_exp`).

Consequence to flag upstream: since Sub184's `produced_package184`
proves the assembly hypotheses (`hx`, `hx61`, `hc0`, `hc`,
`hMboundReal`, and `Mr < c·(kf·(x/log x))`) imply
`∃ ProducedTuple184`, the retained package is *over-constrained as
abstracted*: the components exported jointly by `ThresholdData` (at
the `hkbig` scale `115200·C₁² ≤ kf`) and `ssv87_of_thresholdData`
(diagonal avoidance on `Xp ⊆ Y0 ∩ X` + threshold export
`thr ≤ 691200·C₁²·kf²⁹·|Xp|`) cannot hold simultaneously, for any
`x, kf`. This is a statement about the retained component package,
not about the underlying Erdős problem; but it means the
`final_conditional_produced184_exp` route is vacuous once
`hP1prod`/`hRepprod` are fed by `hP1prod194`/`hRepprod194`.

## Why inconsistent (Sub193 argument transferred verbatim)

Let `kf = ⌊oneThirteenthScale x⌋₊`, `n = ⌊exp x⌋₊`,
`X = stageCandidate Z i Sfail`, `Y = Z i`.

*Upper bound `|Xp| < kf`.* For `a ∈ Xp ⊆ X ⊆ Y = Z i ⊆ Icc 1 n`,
diagonal avoidance `a + a ∉ Z i` plus upward closure of the
`PrefixFamily` force `n < a + a` (if `a + a ≤ n` then
`a + a ∈ Icc 1 n` and `a ≤ a + a` give `a + a ∈ Z i`).
If `kf ≤ |Xp|`, a `kf`-subset `K ⊆ Xp ⊆ X` contradicts
`ThresholdData.hno` (some distinct `a, b ∈ K` have
`a + b ∈ Y ⊆ Icc 1 n`, but `a + b > n`).

*Lower bound `kf < |Xp|`.* `ThresholdData.hkbig`
(`115200·C₁² ≤ kf`, `C₁ = 2³⁶·(3/2)¹³`) gives
`691200·C₁²·kf³⁰ ≤ 6·kf³¹ < exp(kf¹³/1024) ≤ thr(1/1024) kf`
(`coeff_mul_pow_lt_threshold194`, verbatim Sub193 Part 1).
Cancelling `691200·C₁²·kf²⁹ > 0` in the ssv87 threshold export
forces `kf < |Xp|`. Contradiction.

Components of `ProducedTuple184` actually used: `PrefixFamily`,
`ThresholdData` (fields `X ⊆ Y`, `hno`, `hkbig`), `Xp ⊆ Y0 ∩ X`
(hence `Xp ⊆ X`), `∀ a ∈ Xp, a + a ∉ Z i`, threshold export.
Unused: stage-card formula and `t`, `0 < i`, `Sfail ⊆ Z (i-1)`,
`SumFreeWrt Sfail`, `thr ≤ |stageCandidate|`, `Y0 ⊆ Z i` and its
diagonal condition, doubling on `Xp`, `Xp.Nonempty`, the repeated
`hno` component, `Odd N`, the `N` bounds, `X'' ⊆ Xp`, half-size,
Freiman iso, real `N`-bound, half-interval dilation data.

## Comparison `ProducedTuple187` (Sub193, inconsistent) vs `ProducedTuple184` here

Both packages contain every component used above; Sub193's proof
transfers component-for-component:

| component | 187 | 184 |
|---|---|---|
| `PrefixFamily (Icc 1 ⌊exp x⌋₊) Z` | ✓ (`hprod.1`) | ✓ |
| `X = stageCandidate Z i Sfail`, `Y = Z i` | named eqs | implicit (no `X, Y` variables; `stageCandidate`/`Z i` written out) |
| `ThresholdData kf X Y d` | ✓, `kf` a free parameter | ✓, `kf := ⌊scale x⌋₊` fixed |
| `thr ≤ |X|` | ✓ | ✓ |
| `Y0 ⊆ Y`, `∀ y ∈ Y0, y+y ∉ Y` | ✓ | ✓ (`Y := Z i`) |
| `Xp ⊆ Y0 ∩ X` | ✓ | ✓ |
| doubling `≤ Dd kf · |Xp|` | ✓ | ✓ |
| `∀ a ∈ Xp, a+a ∉ Y` | ✓ | ✓ |
| `Xp.Nonempty` | ✓ | ✓ |
| `thr ≤ 691200·C₁²·kf²⁹·|Xp|` | ✓ | ✓ |
| `Odd N`, `4|2•Xp−2•Xp| < N ≤ 8|…|+1` | ✓ | ✓ |
| `X'' ⊆ Xp`, half-size, Freiman iso | ✓ | ✓ |
| stage cards `(Z j).card = 2·D63·Q63^j`, `0<i`, `Sfail ⊆ Z(i−1)`, `SumFreeWrt Sfail` | — | ✓ extra |
| repeated `hno` component | — (inside `ThresholdData`) | ✓ extra |
| real `N`-bound at `Dr = Dd kf` | — | ✓ extra |
| dilation interval data `∃ q lam lo hi, …` | — | ✓ extra |

So every 187-component the Sub193 proof consumes
(`PrefixFamily`, `Y = Z i`, `ThresholdData` fields `X ⊆ Y`/`hno`/
`hkbig`, `Xp ⊆ X`, diagonal avoidance, threshold export) is present
in 184 with `X := stageCandidate Z i Sfail`, `Y := Z i`. The extra
184 components are not needed for the contradiction.

## Task A resolution (diam / FloorLeN / `InitMid167Weak186`)

Sub193's `hp1_193_of_diam_le` shows `hp1_169`'s `hBnd` is only
consumed via `|x−y| < p` and `|(x+y)−2z| < p` at `p ∈ (4N, 8N]`, so
`diam X'' ≤ 2N` would suffice (in the strong-`Mid167Hyp` form there;
the weak-denominator form would additionally need Sub192's
`InitMid167Weak186` transport). For `ProducedTuple184` neither is
needed: `diam X'' ≤ 2N` and `FloorLeN` (`⌊exp x⌋₊ ≤ N`) both hold
*vacuously* (`diam_le_two_mul_N_of_produced194`,
`floor_le_N_of_produced194` below), and `hP1prod194` follows by
`False.elim` with **no remaining hypotheses**. (Remark: `diam ≤ 2N`
does not follow from `4|2•Xp−2•Xp| < N` + `X'' ⊆ Xp` alone — a
two-point set `{1, M}` has `|2•Xp−2•Xp| = 5` at any `M` — so the
vacuous route via full-component inconsistency is the honest one.)

## Task B resolution (`hRepprod`)

`hRepprod194` likewise follows by `False.elim`: the
`ExtStageOrSmall`/interval-density route (Sub181 core +
Sub171 `stage_PInt171`) is unnecessary, because there are no
produced tuples at all. (For the record: that route had a genuine
gap independent of vacuity — `ProducedTuple184` retains no
`2 ≤ i ≤ t`, so `stage_PInt171` does not apply literally, and
extension preimages are arbitrary subsets of the single
`stageCandidate`, whose complement density (from
`ThresholdData.hnear`) does not pass to subsets. None of this is
needed once the tuple predicate is empty.)

Remaining hypotheses for `hP1prod194` / `hRepprod194`: **none**.
-/

open Erdos787Analytic
open scoped Pointwise

namespace Erdos787Analytic.Sub194HrepP1prod

/-- **Produced tuple (`ProducedTuple184`, this scratch copy).**
Verbatim body of `Sub184StageProd.ProducedTuple184` from
`C:\Users\skaya\Desktop\temp\proofs\analytic\Erdos787Analytic\Sub184StageProd.lean:1713-1745`. -/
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

/-- The single missing component for `hBnd` in Sub187's form
(verbatim `FloorLeN187`/`FloorLeN193` body). Proved vacuously below. -/
def FloorLeN194 {x : ℝ} {N : ℕ} : Prop :=
  ((Nat.floor (Real.exp x) : ℕ) : ℤ) ≤ (N : ℤ)

/-! ## Part 1: threshold beats the polynomial at the `hkbig` scale
(verbatim Sub193 Part 1, renamed `_194`) -/

/-- `1 ≤ C₁` for `C₁ = 2³⁶·(3/2)¹³` (verbatim `one_le_C1expr193`). -/
theorem one_le_C1expr194 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
  simpa using mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)

/-- **Threshold lower bound** (verbatim `coeff_mul_pow_lt_threshold193`).
Under `115200·C₁² ≤ kf` (`ThresholdData.hkbig`),
`691200·C₁²·kf³⁰ < oneThirteenthThreshold (1/1024) kf`. -/
theorem coeff_mul_pow_lt_threshold194 {kf : ℕ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ)) :
    691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 30
      < oneThirteenthThreshold (1 / 1024) kf := by
  set E : ℝ := (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 with hEdef
  set K : ℝ := (kf : ℝ) with hKdef
  have hE1 : (1 : ℝ) ≤ E := by rw [hEdef]; exact one_le_C1expr194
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
theorem kf_lt_card_of_threshold194 {kf : ℕ} {Xp : Finset ℤ}
    (hkbig : (115200 : ℝ) * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2)
      ≤ (kf : ℝ))
    (hthrXp : oneThirteenthThreshold (1 / 1024) kf
      ≤ 691200 * (((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2) * (kf : ℝ) ^ 29
        * (Xp.card : ℝ)) :
    kf < Xp.card := by
  by_contra hnot
  push_neg at hnot
  have hgt := coeff_mul_pow_lt_threshold194 hkbig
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
theorem card_lt_kf_of_diag194 {x : ℝ} {kf : ℕ} {Z : ℕ → Finset ℤ} {i : ℕ}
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

/-! ## Part 3: `ProducedTuple184` is inconsistent; corollaries -/

/-- **`ProducedTuple184` is empty (inconsistent).** The `|Xp| < kf`
bound of Part 2 contradicts the `kf < |Xp|` bound of Part 1, using
only: `PrefixFamily`, `ThresholdData` (its `stageCandidate ⊆ Z i`,
`hno`, `hkbig` fields), `Xp ⊆ Y0 ∩ stageCandidate`, diagonal
avoidance `∀ a ∈ Xp, a + a ∉ Z i`, and the ssv87 threshold export.
All are components of `ProducedTuple184` (see header comparison). -/
theorem false_of_produced194 {x : ℝ} {N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple184 (x := x) Xp X'' f) : False := by
  obtain ⟨_t, _Z, _i, _Sfail, _Y0, _d, hPref, _hcard, _hi0, _hSf, _hSfree,
    hdata, _hthr, _hY0sub, _hY0diag, hXpsub, _hdouble, hdiag, _hXpne,
    hthrXp, _hno184, _hNodd, _hNgt, _hNle, _hXsub, _hhalf, _hf, _hNbound,
    _hinterval⟩ := hprod
  obtain ⟨_, hXY, _, _, _, hno, _, _, _, _, hkbig⟩ := hdata
  have hlt1 := card_lt_kf_of_diag194 hPref hXY hno
    (hXpsub.trans Finset.inter_subset_right) hdiag
  have hlt2 := kf_lt_card_of_threshold194 hkbig hthrXp
  omega

/-- **`FloorLeN194` for produced tuples: PROVED (vacuously).** -/
theorem floor_le_N_of_produced194 {x : ℝ} {N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple184 (x := x) Xp X'' f) :
    FloorLeN194 (x := x) (N := N) :=
  (false_of_produced194 hprod).elim

/-- **Diameter bound `diam X'' ≤ 2N` for produced tuples: PROVED
(vacuously).** This is the hypothesis `hp1_193_of_diam_le` (Sub193)
would consume in place of `hBnd`; it is not needed here since
`hP1prod` is vacuous, but recorded for the Sub193 route. -/
theorem diam_le_two_mul_N_of_produced194 {x : ℝ} {N : ℕ} [NeZero N]
    {Xp X'' : Finset ℤ} {f : ℤ → ZMod N}
    (hprod : ProducedTuple184 (x := x) Xp X'' f) :
    ∀ a ∈ X'', ∀ b ∈ X'', |a - b| ≤ 2 * (N : ℤ) :=
  (false_of_produced194 hprod).elim

/-! ## Part 4: `hP1prod` and `hRepprod` for `ProducedTuple184`
(exact ∀-shapes of `Sub184StageProd.final_conditional_produced184_exp`) -/

/-- **`hP1prod` for `ProducedTuple184` at the exp denominator:
PROVED, vacuously** (`ProducedTuple184` is inconsistent). No
remaining hypotheses: in particular no `InitMid167Weak186`
(Sub192/Sub186), no `hk88` (from `hx61`), and no `FloorLeN`/`diam`
input is consumed. -/
theorem hP1prod194 {x : ℝ} :
    ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      ProducedTuple184 (x := x) Xp X'' f →
      (((X''.image f).card : ℝ) ^ 2
        / (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)))
        ≤ Sub44Propagation.midRepSum44 (X''.image f)) := by
  intro N _inst Xp X'' f hprod
  exact (false_of_produced194 hprod).elim

/-- **`hRepprod` for `ProducedTuple184` at the exp denominator:
PROVED, vacuously** (`ProducedTuple184` is inconsistent). No
remaining hypotheses: in particular no `ExtStageOrSmall`/density
input (Sub181 core / Sub171 `stage_PInt171`) is consumed. -/
theorem hRepprod194 {x : ℝ} :
    ∀ {N : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {f : ℤ → ZMod N},
      ProducedTuple184 (x := x) Xp X'' f →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0 := by
  intro N _inst Xp X'' f hprod
  exact (false_of_produced194 hprod).elim

end Erdos787Analytic.Sub194HrepP1prod

#print axioms Erdos787Analytic.Sub194HrepP1prod.coeff_mul_pow_lt_threshold194
#print axioms Erdos787Analytic.Sub194HrepP1prod.kf_lt_card_of_threshold194
#print axioms Erdos787Analytic.Sub194HrepP1prod.card_lt_kf_of_diag194
#print axioms Erdos787Analytic.Sub194HrepP1prod.false_of_produced194
#print axioms Erdos787Analytic.Sub194HrepP1prod.floor_le_N_of_produced194
#print axioms Erdos787Analytic.Sub194HrepP1prod.diam_le_two_mul_N_of_produced194
#print axioms Erdos787Analytic.Sub194HrepP1prod.hP1prod194
#print axioms Erdos787Analytic.Sub194HrepP1prod.hRepprod194
