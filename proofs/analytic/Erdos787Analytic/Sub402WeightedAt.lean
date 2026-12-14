import Erdos787Analytic.Sub366Bridge
import Erdos787Analytic.Sub370WeightedAt
import Erdos787Analytic.Sub255FibreUniform
import Erdos787Analytic.Sub262AssemblyB
import Erdos787Analytic.Sub253UniformHno

/-!
# Sub287 (scratch): `WeightedAt` from `UniformInt252` at produced tuples;
`CountingInputProd233 ⇒ WeightedAt` (KM-free extraction); the exact
remaining equidistribution hypothesis for `UniformInt252`.

Scratch only: `C:\Temp\opencode\sub287_weighted.lean`. No edits to
`proofs/`, `verify_all.py`, `README`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub287_weighted.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Verdict

* `WeightedAt` (Sub366Bridge:122-157, verbatim in the md report) is an
  *input* to Sub366 `counting_restricted`/`eventual_count`/
  `integer_bound`/`real_bound`: those theorems consume
  `∃ W, ∀ kf ≥ W, WeightedAt kf` **plus** `KMInput230le265 C`
  (KM supplies only the hp1 conjunct of `CountingInputProd233` there).
* The converse extraction is definitional and needs **no KM**:
  `CountingInputProd233 kf` (Sub233:453-491) is, at every produced
  tuple, `hp1 ∧ (∀ r, 1 ≤ r → r < kf → weighted bound)`, and the
  weighted conjunct is verbatim the consequent of `WeightedAt kf`
  after the identical antecedent list. Hence
  `weightedAt287_of_counting287 : CountingInputProd233 kf → WeightedAt kf`.
* `UniformInt252 X'' lam` (Sub252:228-229: `∀ A ⊆ X'', |A|² ≤ lam *
  intPairCount X'' A`) at `lam = K = 8·exp(363·kf)` implies
  `FibreUniformInt255 X'' f K` (Sub255:25-31: only `A = X''` and the
  fibres `A = X''.filter (f · ∈ E_y)`, both subsets) at the same loss
  (`fibreUniformInt255_of_uniformInt252_287`, cf. in-tree
  Sub272 `fibreUniform_of_uniform259`). Sub255
  `countingInput_of_produced_fibreUniform` then gives
  `CountingInputProd233 kf` (supplying **both** conjuncts: hp1 from
  the self-fibre, the weighted bound from the fibres), and extraction
  gives `WeightedAt kf`. Eventual form `eventual_weighted287` with
  `W = W0`. With KM added back, Sub366 `integer_bound` is recovered
  (`integer_bound287_of_uniform287`) — KM is used only there, to match
  the Sub366 interface; the Sub262 route needs no KM at all.
* Sampling attempt (§3): `LpSampling267` is proved unconditionally at
  `C0 = 4096001` (Sub317 `lpSampling267_proved268`) and
  `ss51_unconditional268` gives `Ss51Output264` (L∞ tuple-invariance
  of a triple convolution on a Bohr-dense set, under doubling
  `|A + B| ≤ K|A|`, `0 ≤ ρ`, `|M| ≤ |L|`). Neither statement is about
  `intPairCount X'' A` for arbitrary `A ⊆ X''`, nor about the
  `Y`-pairs of Sub253, and there is no in-tree implication
  sampling/`Ss51Output264` ⇒ `YTransfer253`/`UniformInt252`.
  Sub252 §5 shows doubling alone cannot give `UniformInt252` at any
  fixed loss `K^C` (Behrend), so an equidistribution transfer is
  genuinely needed. The exact remaining hypothesis, in the in-tree
  verbatim form that does close the route, is Sub253's
  `YTransfer253 X'' Y L` at `L = (Dd kf)^198`
  (`UniformInt287Hyp` below): Sub253
  `UniformInt253_produced_of_yTransfer` (hno greedy Step 1 +
  transfer) gives `UniformInt252 X'' ((Dd kf)^200)`, and
  `Dd_pow_le_K287` below shows `(Dd kf)^200 ≤ 8·exp(363·kf)` already
  at `kf ≥ 2^88` (numeric-log, no `hkfBig` budget needed, improving
  the conditional Sub261 `Dd_pow_le_K256` form). Then
  `uniformInt287_of_sampling287` (hypothesis = `UniformInt287Hyp`,
  i.e. exactly what sampling does not supply) ⇒ `UniformInt252` at
  `K`, and `eventual_weighted287_of_uniformHyp287` ⇒ eventual
  `WeightedAt`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub366Bridge
open Erdos787Analytic.Sub255FibreUniform
open Erdos787Analytic.Sub252MainTerm
open Erdos787Analytic.Sub253UniformHno
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub402WeightedAt

set_option maxRecDepth 8192

/-! ## §1. Monotonicity in the loss and Uniform ⇒ Fibre (same loss) -/

theorem intPairCount287_nonneg (X A : Finset ℤ) : 0 ≤ intPairCount X A := by
  unfold intPairCount
  exact Nat.cast_nonneg _

/-- `UniformInt252` is monotone in the loss `lam ≤ K`
(`intPairCount ≥ 0`). -/
theorem uniformInt252_mono287 {X'' : Finset ℤ} {lam K : ℝ} (hle : lam ≤ K)
    (hU : UniformInt252 X'' lam) : UniformInt252 X'' K := by
  intro A hA
  exact le_trans (hU A hA)
    (mul_le_mul_of_nonneg_right hle (intPairCount287_nonneg X'' A))

/-- **`UniformInt252 X'' lam ⇒ FibreUniformInt255 X'' f K` for
`lam ≤ K`**: the fibre hypothesis (Sub255:25-31) asks only for
`A = X''` and `A = X''.filter (f · ∈ E_y) ⊆ X''`, both covered by
`UniformInt252`. Same-loss form is in-tree Sub272
`fibreUniform_of_uniform259`. -/
theorem fibreUniformInt255_of_uniformInt252_287 {N : ℕ} [NeZero N]
    {X'' : Finset ℤ} {f : ℤ → ZMod N} {lam K : ℝ} (hle : lam ≤ K)
    (hU : UniformInt252 X'' lam) :
    FibreUniformInt255 X'' f K := by
  have hUK := uniformInt252_mono287 hle hU
  exact ⟨hUK X'' Finset.Subset.rfl,
    fun r y _ => hUK _ (Finset.filter_subset _ _)⟩

/-! ## §2. Counting ⇒ WeightedAt (definitional, KM-free) and the uniform chain -/

/-- **`CountingInputProd233 kf ⇒ WeightedAt kf`** (no KM, no budget).
Verbatim: `CountingInputProd233` (Sub233:453-491) and `WeightedAt`
(Sub366:122-157) have identical antecedents (ThresholdData through
`Odd N`); the counting conclusion is `hp1 ∧ weighted`, the
`WeightedAt` conclusion is `weighted`. Take `.2`. (Converse
direction used by Sub366 `counting_restricted`: `WeightedAt` + KM
(hp1) + budget ⇒ Counting.) -/
theorem weightedAt287_of_counting287 {kf : ℕ}
    (hC : Sub233Assembly.CountingInputProd233 kf) : WeightedAt kf := by
  intro X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag hXpne
    hthrXp N instN X'' f hXsub hhalf hf hNgt hNle hNbound hNodd r hr1 hrkf
  haveI := instN
  exact (hC X Y d hdata hthrX Y0 Xp hY0Y hY0diag hXpsub hdouble hXpdiag
    hXpne hthrXp N X'' f hXsub hhalf hf hNgt hNle hNbound hNodd).2 r hr1 hrkf

/-- **`CountingInputProd233` from `UniformInt252` at `K = 8·exp(363·kf)`
at every produced tuple** (Sub255
`countingInput_of_produced_fibreUniform` + §1; both conjuncts of the
counting input come from the fibre hypothesis: hp1 from the
self-fibre, the weighted bound from the fibres via
`fibreUniform_supplies_hp1_and_avg`). -/
theorem counting287_of_uniform287 {kf : ℕ}
    (hU : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ)))) :
    Sub233Assembly.CountingInputProd233 kf :=
  countingInput_of_produced_fibreUniform kf
    (fun hprod => fibreUniformInt255_of_uniformInt252_287 le_rfl (hU hprod))

/-- Eventual counting form via the Sub262 wrapper
(`countingInputProd233_of_fibreUniformB257`): uniform at all
`kf ≥ W0` ⇒ counting at each `kf ≥ W0`. -/
theorem eventual_counting287_of_uniform287 {W0 : ℕ}
    (hU : ∀ kf : ℕ, W0 ≤ kf → ∀ {N : ℕ} [NeZero N]
      {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ)))) :
    ∀ kf : ℕ, W0 ≤ kf → Sub233Assembly.CountingInputProd233 kf := by
  intro kf hkf
  exact counting287_of_uniform287 (hU kf hkf)

/-- **Chain (2), per-scale form**: `UniformInt252` at `K` at every
produced tuple of scale `kf` ⇒ `WeightedAt kf`
(uniform ⇒ fibre (Sub255) ⇒ counting (Sub255/Sub262) ⇒ weighted
(§2 extraction)). No KM input is used. -/
theorem weightedAt287_of_uniform287 {kf : ℕ}
    (hU : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ)))) :
    WeightedAt kf :=
  weightedAt287_of_counting287 (counting287_of_uniform287 hU)

/-- **Chain (2), eventual form** (the interface consumed by
Sub366 `eventual_count`/`integer_bound`/`real_bound`):
`(∀ kf ≥ W0, UniformInt252 at K at produced tuples) ⇒
∃ W, ∀ kf ≥ W, WeightedAt kf`, with `W = W0`. -/
theorem eventual_weighted287 {W0 : ℕ}
    (hU : ∀ kf : ℕ, W0 ≤ kf → ∀ {N : ℕ} [NeZero N]
      {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
  ⟨W0, fun kf hkf => weightedAt287_of_uniform287 (hU kf hkf)⟩

/-- Compatibility with the Sub366 interface: adding back
`KMInput230le265 C` (needed only for Sub366's
`WeightedAt ⇒ Counting` hp1 conjunct, not for the extraction above),
`integer_bound` (Sub366:408-415) is recovered from the uniform
hypothesis. The KM-free final bound is Sub262
`g787_lower_boundB257_of_ge` from `FibreUniformInt255` directly. -/
theorem integer_bound287_of_uniform287 {C : ℝ} (hc : 0 < C)
    (hKM : Erdos787Analytic.Sub302KmAssembly.KMInput230le265 C) {W0 : ℕ}
    (hU : ∀ kf : ℕ, W0 ≤ kf → ∀ {N : ℕ} [NeZero N]
      {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ)))) :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub205Gdef.g787 n : ℕ) : ℝ) :=
  Sub366Bridge.integer_bound hc hKM (eventual_weighted287 hU)

/-! ## §3. Numeric budget: `(Dd kf)^C0 ≤ 8·exp(363·kf)` for `C0 ≤ 200`,
`kf ≥ 2^88` (no hkfBig) -/

/-- `log kf ≤ 2·√kf ≤ kf / 2^43` for `2^88 ≤ kf` (via
`log √kf ≤ √kf` and `√kf ≤ kf / 2^44`). -/
theorem log_kf_le_div287 {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) :
    Real.log (kf : ℝ) ≤ (kf : ℝ) / (2 : ℝ) ^ 43 := by
  have hkfpos : (0 : ℝ) < (kf : ℝ) := lt_of_lt_of_le (by positivity) hk88
  have hkfnn : (0 : ℝ) ≤ (kf : ℝ) := hkfpos.le
  have h44 : (2 : ℝ) ^ 44 ≤ Real.sqrt (kf : ℝ) := by
    rw [Real.le_sqrt (show (0 : ℝ) ≤ (2 : ℝ) ^ 44 by positivity) hkfnn]
    calc ((2 : ℝ) ^ 44) ^ 2 = (2 : ℝ) ^ 88 := by rw [← pow_mul]
      _ ≤ (kf : ℝ) := hk88
  have hsqrt_le : Real.sqrt (kf : ℝ) ≤ (kf : ℝ) / (2 : ℝ) ^ 44 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 44)]
    calc Real.sqrt (kf : ℝ) * (2 : ℝ) ^ 44
        ≤ Real.sqrt (kf : ℝ) * Real.sqrt (kf : ℝ) :=
          mul_le_mul_of_nonneg_left h44 (Real.sqrt_nonneg _)
      _ = (kf : ℝ) := Real.mul_self_sqrt hkfnn
  have hlogsqrt : Real.log (kf : ℝ) ≤ 2 * Real.sqrt (kf : ℝ) := by
    have h1 : Real.log (Real.sqrt (kf : ℝ)) ≤ Real.sqrt (kf : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkfpos)
    have h2 : Real.log (Real.sqrt (kf : ℝ)) = Real.log (kf : ℝ) / 2 :=
      Real.log_sqrt hkfnn
    linarith [h1, h2]
  have heq : (2 : ℝ) * ((kf : ℝ) / (2 : ℝ) ^ 44) = (kf : ℝ) / (2 : ℝ) ^ 43 := by
    have h44eq : (2 : ℝ) ^ 44 = 2 * (2 : ℝ) ^ 43 := by
      rw [show (44 : ℕ) = 43 + 1 by norm_num, pow_add, pow_one]
      ring
    calc (2 : ℝ) * ((kf : ℝ) / (2 : ℝ) ^ 44)
        = (2 * (kf : ℝ)) / (2 * (2 : ℝ) ^ 43) := by rw [h44eq, mul_div_assoc]
      _ = (kf : ℝ) / (2 : ℝ) ^ 43 :=
          mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  calc Real.log (kf : ℝ) ≤ 2 * Real.sqrt (kf : ℝ) := hlogsqrt
    _ ≤ 2 * ((kf : ℝ) / (2 : ℝ) ^ 44) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
    _ = (kf : ℝ) / (2 : ℝ) ^ 43 := heq

/-- **Log budget**: `log ((Dd kf)^200) ≤ 363·kf + log 8` at
`2^88 ≤ kf`, `2 ≤ kf`. Chain: `log Dd ≤ 250·log kf + 700`
(Sub252 `log_Dd_le252`, via Mdbl `250·log kf + 700`);
`200·(250·log kf + 700) = 50000·log kf + 140000`
`≤ 50000·(kf/2^43) + 140000 ≤ kf + 362·kf ≤ 363·kf`
(`50000 ≤ 2^43`, `140000 ≤ 2^18 ≤ kf`). At `kf = 2^88`:
LHS bound `≈ 3.19·10^6` vs `363·kf ≈ 1.12·10^29`. -/
theorem log_Dd_pow200_le287 {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ))
    (hk2 : 2 ≤ kf) :
    Real.log ((Sub69MdblBound.Dd kf) ^ 200)
      ≤ 363 * (kf : ℝ) + Real.log 8 := by
  have hkfR : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
  have hkfnn : (0 : ℝ) ≤ (kf : ℝ) := by linarith [hkfR]
  have hlogDd := Sub252MainTerm.log_Dd_le252 hk2
  have hlogkf := log_kf_le_div287 hk88
  have hpow : Real.log ((Sub69MdblBound.Dd kf) ^ 200)
      = 200 * Real.log (Sub69MdblBound.Dd kf) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hterm1 : (50000 : ℝ) * ((kf : ℝ) / (2 : ℝ) ^ 43) ≤ (kf : ℝ) := by
    have hcoef : (50000 : ℝ) * ((2 : ℝ) ^ 43)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 43)]
      norm_num
    calc (50000 : ℝ) * ((kf : ℝ) / (2 : ℝ) ^ 43)
        = ((50000 : ℝ) * ((2 : ℝ) ^ 43)⁻¹) * (kf : ℝ) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ 1 * (kf : ℝ) := mul_le_mul_of_nonneg_right hcoef hkfnn
      _ = (kf : ℝ) := one_mul _
  have h140k : (140000 : ℝ) ≤ (kf : ℝ) := by
    calc (140000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
      _ ≤ (2 : ℝ) ^ 88 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (kf : ℝ) := hk88
  have hlog8 : (0 : ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  rw [hpow]
  have hstep : (200 : ℝ) * Real.log (Sub69MdblBound.Dd kf)
      ≤ 50000 * Real.log (kf : ℝ) + 140000 := by
    have h := mul_le_mul_of_nonneg_left hlogDd (show (0 : ℝ) ≤ 200 by norm_num)
    linarith [h]
  have hstep2 : (50000 : ℝ) * Real.log (kf : ℝ) + 140000
      ≤ (kf : ℝ) + 140000 :=
    add_le_add (le_trans (mul_le_mul_of_nonneg_left hlogkf (by norm_num)) hterm1)
      le_rfl
  linarith [hstep, hstep2, h140k, hlog8, hkfR]

/-- **`(Dd kf)^200 ≤ 8·exp(363·kf)` at `2^88 ≤ kf`** (exponentiating
§3 log budget). No `hkfBig`/KM budget hypothesis (contrast Sub261
`Dd_pow_le_K256`, which assumes `C·Λ₁¹² ≤ kf`). -/
theorem Dd_pow200_le_K287 {kf : ℕ} (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ))
    (hk2 : 2 ≤ kf) :
    (Sub69MdblBound.Dd kf) ^ 200 ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  have hk1 : 1 ≤ kf := by omega
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Dd hk1)
  have hlog := log_Dd_pow200_le287 hk88 hk2
  have hlogK : Real.log (8 * Real.exp (363 * (kf : ℝ)))
      = 363 * (kf : ℝ) + Real.log 8 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h := Real.exp_le_exp.mpr (hlog.trans_eq hlogK.symm)
  rw [Real.exp_log (pow_pos hDdpos 200),
    Real.exp_log (by positivity : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)))] at h
  exact h

/-- `(Dd kf)^C0 ≤ 8·exp(363·kf)` for `C0 ≤ 200`, `2^88 ≤ kf`
(`Dd ≥ 1`). -/
theorem Dd_pow_le_K287 {C0 : ℕ} (hC0 : C0 ≤ 200) {kf : ℕ}
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf) :
    (Sub69MdblBound.Dd kf) ^ C0 ≤ 8 * Real.exp (363 * (kf : ℝ)) := by
  have hk1 : 1 ≤ kf := by omega
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk1
  exact le_trans (pow_le_pow_right₀ hDd1 hC0) (Dd_pow200_le_K287 hk88 hk2)

/-! ## §4. Sampling attempt: the exact remaining hypothesis

`LpSampling267` (proved, Sub317 `lpSampling267_proved268` at
`C0 = 4096001`) and `Ss51Output264` (`ss51_unconditional268`, modulo
doubling `|A+B| ≤ K|A|`) concern translation invariance of
`1_A * 1_L` / `1_A * 1_M * 1_L` over a Bohr-dense set `T`. The
`UniformInt252` conclusion needed here is a lower bound on
`intPairCount X'' A` for **every** `A ⊆ X''`. No in-tree theorem
bridges the two (grep: sampling feeds the KM Lemma 8.5 chain
Sub298/Sub318/Sub317, not `YTransfer253`/`UniformInt252`).
Sub252 §5 (`uniform_doubling_false252`) shows the bridge cannot
come from doubling alone. The verbatim in-tree hypothesis that
does close the route is Sub253 `YTransfer253` (Step 1 `hno` greedy
gives `|A|²/(4kf) ≤ yPairCount A Y` for `4kf ≤ |A|`; the `Y`-pairs
are disjoint from the `intPairCount` pairs by diagonal avoidance,
Sub253 §3, so the transfer `yPairCount ≤ L · intPairCount` is the
whole remaining content). -/

/-- **Exact remaining equidistribution hypothesis** (`UniformInt287Hyp`):
Sub253 `YTransfer253 X'' Y ((Dd kf)^198)` verbatim at every produced
tuple — `∀ A ⊆ X'', yPairCount253 A Y ≤ (Dd kf)^198 *
intPairCount X'' A`, where
`yPairCount253 A Y = #{(a,b) ∈ A² : a ≠ b ∧ a + b ∈ Y}`.
This is precisely the statement that `LpSampling267`/`Ss51Output264`
(Sub317/Sub299) would have to supply and currently do not: they give
`L^p`/`L∞` invariance of convolutions under Bohr shifts, not this
pointwise-in-`A` pair-count transfer in `ℤ` at produced tuples.
(Alternative in-tree form of the same gap: Sub272 `hEquid`
`pairCount Box A ≤ R · intPairCount X'' A` for a GAP model.) -/
def UniformInt287Hyp (kf : ℕ) : Prop :=
  ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N},
    Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
    YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ 198)

/-- **`UniformInt252` at `K` from `UniformInt287Hyp`** (the
sampling-route attempt, with the gap named): Sub253
`UniformInt253_produced_of_yTransfer` (`4·kf·(Dd kf)^198 ≤
(Dd kf)^200`, Sub253 `four_mul_kf_mul_Dd_pow_le253`) +
§3 `(Dd kf)^200 ≤ K` at `kf ≥ 2^88` (from `ThresholdData.hkbig`
via Sub215 `hk88_of_threshold215`) + loss monotonicity.
Sampling (`LpSampling267`/`Ss51Output264`) is **not** used: it does
not imply `UniformInt287Hyp` by any in-tree theorem. -/
theorem uniformInt287_of_sampling287 {kf : ℕ} (hHyp : UniformInt287Hyp kf)
    {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    UniformInt252 X'' (8 * Real.exp (363 * (kf : ℝ))) := by
  have hU200 := UniformInt253_produced_of_yTransfer hprod (hHyp hprod)
  obtain ⟨hk88, hk2⟩ :=
    Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hprod.1
  have hle : ((Sub69MdblBound.Dd kf) ^ (198 + 2) : ℝ)
      ≤ 8 * Real.exp (363 * (kf : ℝ)) :=
    Dd_pow_le_K287 (by norm_num) hk88 hk2
  exact uniformInt252_mono287 hle hU200

/-- Eventual `WeightedAt` from `UniformInt287Hyp` at all scales
(chain §2 + §4; `W = 0`). -/
theorem eventual_weighted287_of_uniformHyp287
    (hHyp : ∀ kf : ℕ, UniformInt287Hyp kf) :
    ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
  ⟨0, fun kf _ => weightedAt287_of_uniform287
    (fun hprod => uniformInt287_of_sampling287 (hHyp kf) hprod)⟩

/-- Alias with the other natural name: eventual weighted from the
named remaining hypothesis. -/
theorem weightedAt287_of_uniformHyp287
    (hHyp : ∀ kf : ℕ, UniformInt287Hyp kf) :
    ∃ W : ℕ, ∀ kf ≥ W, WeightedAt kf :=
  eventual_weighted287_of_uniformHyp287 hHyp

end Erdos787Analytic.Sub402WeightedAt

#print axioms Erdos787Analytic.Sub402WeightedAt.intPairCount287_nonneg
#print axioms Erdos787Analytic.Sub402WeightedAt.uniformInt252_mono287
#print axioms Erdos787Analytic.Sub402WeightedAt.fibreUniformInt255_of_uniformInt252_287
#print axioms Erdos787Analytic.Sub402WeightedAt.weightedAt287_of_counting287
#print axioms Erdos787Analytic.Sub402WeightedAt.counting287_of_uniform287
#print axioms Erdos787Analytic.Sub402WeightedAt.eventual_counting287_of_uniform287
#print axioms Erdos787Analytic.Sub402WeightedAt.weightedAt287_of_uniform287
#print axioms Erdos787Analytic.Sub402WeightedAt.eventual_weighted287
#print axioms Erdos787Analytic.Sub402WeightedAt.integer_bound287_of_uniform287
#print axioms Erdos787Analytic.Sub402WeightedAt.log_kf_le_div287
#print axioms Erdos787Analytic.Sub402WeightedAt.log_Dd_pow200_le287
#print axioms Erdos787Analytic.Sub402WeightedAt.Dd_pow200_le_K287
#print axioms Erdos787Analytic.Sub402WeightedAt.Dd_pow_le_K287
#print axioms Erdos787Analytic.Sub402WeightedAt.uniformInt287_of_sampling287
#print axioms Erdos787Analytic.Sub402WeightedAt.eventual_weighted287_of_uniformHyp287
#print axioms Erdos787Analytic.Sub402WeightedAt.weightedAt287_of_uniformHyp287
