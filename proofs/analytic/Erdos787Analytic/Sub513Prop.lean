import Erdos787Analytic.Sub420Propagate
import Erdos787Analytic.Sub493First
import Erdos787Analytic.Sub416WeightedCheck

/-!
# Sub488 (scratch): exact Sub420 propagation loss, two-scale conditional
closure, and the budget arithmetic

Scratch only: `C:\Temp\opencode\sub488_prop.lean` (+ `.md`).
No edits under `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub488_prop.lean` (retry once).
No `sorry` / `native_decide`. Namespace `Erdos787Analytic.Sub513Prop`.

## Headline verdicts (details in the `.md`)

1. **Sub420 loss is one-off, not per-level.** `weighted419_of_r1F`
   applies the level-1 bound directly to every fibre `E_y` at arbitrary
   `r` (no snoc/Cauchy-Schwarz step, no induction on `r`): the obtained
   coefficient is `c419F = 1/(4·Mdbl⁴·F)` at *every* `r`, i.e. the total
   loss against `AvgPairWeak231` at the *same* scale `F` is the single
   factor `4·Mdbl⁴` (Sub420 §4), not `(4·Mdbl⁴)^{r-1}`. The iterated
   quantity `(r-1)·log(4·Mdbl⁴)` is nevertheless also bounded in §3
   (pure arithmetic) because the task asks for it.

2. **Two-scale repair (conditional, proved).** If the level-1 input is
   strengthened to coefficient `1/Fin` with `4·Mdbl⁴·Fin ≤ Ktgt`, the
   same per-fibre argument proves `AvgPairWeak231` at scale `Ktgt`
   (`avgPairWeak231_of_H1F_two_scale488`). Taking
   `Fin = Fin488 kf := (8·exp(363·kf))/(4·Mdbl kf⁴)` makes the budget an
   *equality* for every `kf`, and `1 ≤ 2·Fin` eventually (§3). Hence
   `weightedAt_of_level1_propagation488`: `WeightedAt kf` modulo
   (i) the global all-sets level-1 bound `H1F_419 (Fin488 kf)` and
   (ii) fibre heredity at produced tuples (which follows from full
   `MidAvg44`, Sub420 §1).

3. **Budget arithmetic fits (eventually, proved).**
   `log(4·Mdbl⁴) ≤ 1000·log kf + 2802 ≤ kf` eventually (from
   `log_Mdbl_le_sharp` and Sub237 `exists_kf0_scale237`), hence
   `≤ 363·kf`, `≤ kf·(360r-367)` for `r ≥ 2`, and even the hypothetical
   iterated `(r-1)·log(4·Mdbl⁴) ≤ kf·(360r-367)` for `r ≥ 2`. At `r = 1`
   the margin formula `kf·(360r-367) = -7kf` is *negative* while
   `log(4·Mdbl⁴) > 0`: the formula is a `r ≥ 2` object (Sub237
   `hlogineq` assumes `2 ≤ r`); formalised as `margin_r1_false488`.

4. **What the arithmetic does *not* do.** The Sub237 margin
   `kf·(360r-367)` is slack inside the `Scale236` inequality
   (`hlogineq`, Sub237:1496-1515), already spent there; it is not a free
   budget that absorbs the same-scale factor `4·Mdbl⁴` while keeping
   `K = 8·exp(363·kf)` in `tau44`. Same-scale absorption is false
   (`same_scale_budget_false488`). The legitimate absorption is the
   two-scale strengthening `Fin = K/(4·Mdbl⁴)`, whose log-cost is
   `log(4·Mdbl⁴) ≪ 363·kf`. But that stronger level-1 bound is *not*
   supplied for fibres by the Sub493 hybrid: `hybrid484` proves the
   (even stronger) coefficient only for the produced set `S` itself,
   under a density floor `hdens` that good-`r` fibres do not inherit
   (§5: `tau44 … 2` is eventually *below* the density floor). The
   propagation route therefore replaces Sub490's
   `GapFibre247 + FirstMoment247 + HNum1` package by
   `H1F_419 (Fin488 kf)` (all sets `T`, all ambient `N`) + fibre
   heredity — a different, currently undischarged input, not the
   Sub493 hybrid.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub231WeakFibre
open Erdos787Analytic.Sub237HFNum
open Erdos787Analytic.Sub44Propagation
open Erdos787Analytic.Sub302KmAssembly
open Erdos787Analytic.Sub38ExtensionEnergy
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub513Prop

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The one-off Sub420 loss factor at scale `kf`: `4·(Mdbl kf)⁴`. -/
noncomputable def loss488 (kf : ℕ) : ℝ := 4 * (Sub69MdblBound.Mdbl kf) ^ 4

/-- The strengthened level-1 coefficient scale that makes the two-scale
budget an equality against `Ktgt = 8·exp(363·kf)`:
`Fin488 kf = Ktgt / loss488 kf`. -/
noncomputable def Fin488 (kf : ℕ) : ℝ :=
  (8 * Real.exp (363 * (kf : ℝ))) / loss488 kf

/-! ## §0. Exact specifications quoted from the tree -/

/-- `AvgPairWeak231` quoted (Sub231WeakFibre:127-133):
`∀ r, 1 ≤ r → r < kf → 2τ(r+1)·#good_r ≤ Σ_{good_r} pair/|E|`. -/
theorem avgPairWeak231_spec488 {kf N : ℕ} [NeZero N] (S : Finset (ZMod N)) (τ₁ K : ℝ) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) S τ₁ K ↔
      ∀ r : ℕ, 1 ≤ r → r < kf →
        (2 * tau44 τ₁ K (r + 1))
            * ((goodPrefixes S (tau44 τ₁ K) r).card : ℝ)
          ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ K) r,
              ((pairEnergy38 S r y : ℕ) : ℝ)
                / ((extSet38 S r y).card : ℝ) :=
  Iff.rfl

/-- `H1F_419` quoted (Sub420Propagate:113-122): the `1/F`-coefficient
`r = 1` bound for *every* set `T` in *every* `ZMod N`. -/
theorem h1F_spec488 (F : ℝ) :
    Erdos787Analytic.Sub420Propagate.H1F_419 F ↔
      ∀ {N : ℕ} [NeZero N] (T : Finset (ZMod N)), 0 < T.card →
        Sub57FinalAssembly.tau1Canon T
            * ((goodPrefixes T
                (tau44 (Sub57FinalAssembly.tau1Canon T) F) 1).card : ℝ)
            / F
          ≤ ∑ z ∈ goodPrefixes T
                (tau44 (Sub57FinalAssembly.tau1Canon T) F) 1,
              ((pairEnergy38 T 1 z : ℕ) : ℝ)
                / ((extSet38 T 1 z).card : ℝ) :=
  Iff.rfl

/-- `tau44` closed form (TuranConflict:14059-14060):
`tau44 τ₁ K r = τ₁/(2K)^{r-1}` (truncated subtraction). -/
theorem tau44_spec488 (τ₁ K : ℝ) (r : ℕ) :
    tau44 τ₁ K r = τ₁ / (2 * K) ^ (r - 1) :=
  rfl

/-- `2τ(r+1) = τ(r)/K` for `1 ≤ r`, `0 < K` (the recursion behind
`AvgPairWeak231`'s `2τ(r+1)·#good_r = τ(r)·#good_r/K`). -/
theorem two_tau488 {τ₁ K : ℝ} (hK : 0 < K) {r : ℕ} (hr : 1 ≤ r) :
    2 * tau44 τ₁ K (r + 1) = tau44 τ₁ K r / K := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h2K : (2 * K) ≠ 0 := mul_ne_zero (by norm_num) hK.ne'
  simp only [tau44, Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  simp only [Nat.succ_sub_one]

/-- `Mdbl kf = 2·Dd kf` (Sub69MdblBound.Mdbl, TuranConflict:19662). -/
theorem mdbl_eq488 (kf : ℕ) :
    Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf :=
  rfl

/-- `log (Mdbl kf) ≤ 250·log kf + 700` for `2 ≤ kf`
(`log_Mdbl_le_sharp`, TuranConflict:33051). -/
theorem log_Mdbl_le488 {kf : ℕ} (hk : 2 ≤ kf) :
    Real.log (Sub69MdblBound.Mdbl kf) ≤ 250 * Real.log (kf : ℝ) + 700 :=
  Erdos787Analytic.log_Mdbl_le_sharp kf hk

/-- Sub420 propagation quoted (`weighted419_of_r1F`, Sub420Propagate:544-554):
from `H1F_419 F` + fibre heredity at the *same* scale `F`,
`τ(r)·|G_r|·c419F ≤ Σ_{G_r} pair/|E|` at every `1 ≤ r`, with
`c419F Mdbl F = 1/(4·Mdbl⁴·F)` — one factor, independent of `r`. -/
theorem weighted419_quote488 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ F Mdbl : ℝ}
    (hτpos : 0 < τ₁) (hFpos : 0 < F) (h2F : 1 ≤ 2 * F) (hMdblpos : 0 < Mdbl)
    (hHF : Erdos787Analytic.Sub420Propagate.H1F_419 F)
    (hhered : Erdos787Analytic.Sub420Propagate.FibreHeredity419 S τ₁ F Mdbl)
    {r : ℕ} (hr : 1 ≤ r) :
    tau44 τ₁ F r
        * ((goodPrefixes S (tau44 τ₁ F) r).card : ℝ)
        * Erdos787Analytic.Sub420Propagate.c419F Mdbl F
      ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ F) r,
          ((pairEnergy38 S r y : ℕ) : ℝ)
            / ((extSet38 S r y).card : ℝ) :=
  Erdos787Analytic.Sub420Propagate.weighted419_of_r1F hNodd hτpos hFpos h2F
    hMdblpos hHF hhered hr

/-! ## §1. The exact loss: one factor `4·Mdbl⁴`, at every `r` -/

/-- **Exact loss identity**: the `AvgPairWeak231` target at scale `F`,
`2τ_F(r+1)·#good_r`, equals `4·Mdbl⁴` times the Sub420 propagated bound
`τ_F(r)·#good_r·c419F`. The ratio is `r`-independent. -/
theorem target_eq_loss_mul_propagated488 {τ₁ F Mdbl Gcard : ℝ}
    (hF : 0 < F) (hMdbl : 0 < Mdbl) {r : ℕ} (hr : 1 ≤ r) :
    (2 * tau44 τ₁ F (r + 1)) * Gcard
      = (4 * Mdbl ^ 4)
        * (tau44 τ₁ F r * Gcard
          * Erdos787Analytic.Sub420Propagate.c419F Mdbl F) := by
  rw [two_tau488 hF hr]
  unfold Erdos787Analytic.Sub420Propagate.c419F
  have hM4 : (4 * Mdbl ^ 4) ≠ 0 := by positivity
  field_simp

/-- **Same-scale absorption is false**: `4·Mdbl⁴·K ≤ K` never holds for
`1 ≤ Mdbl`, `0 < K`. The Sub237 `kf·(360r-367)` slack (inside
`Scale236`, `r ≥ 2`) does not change this same-scale coefficient
comparison; absorption must come from strengthening the level-1
coefficient (`Fin ≤ K/(4·Mdbl⁴)`, §2), not from the `Scale236` margin. -/
theorem same_scale_budget_false488 {Mdbl K : ℝ} (hMdbl : 1 ≤ Mdbl) (hK : 0 < K) :
    ¬ (4 * Mdbl ^ 4 * K ≤ K) := by
  intro h
  have hpow : (1 : ℝ) ≤ Mdbl ^ 4 := one_le_pow₀ hMdbl
  have h4 : (4 : ℝ) ≤ 4 * Mdbl ^ 4 := by linarith [hpow]
  have hmul := mul_le_mul_of_nonneg_right h4 hK.le
  linarith [h, hmul, hK]

/-- Log of the hypothetical iterated loss `(4·Mdbl⁴)^{r-1}` (pure
arithmetic; Sub420 itself loses only one factor, §1 above):
`log ((4·Mdbl⁴)^{r-1}) = (r-1)·log(4·Mdbl⁴)`. -/
theorem log_loss_pow488 {L : ℝ} (r : ℕ) :
    Real.log (L ^ (r - 1)) = ((r - 1 : ℕ) : ℝ) * Real.log L := by
  rw [Real.log_pow]

/-! ## §2. Two-scale propagation: strengthened level-1 input closes
`AvgPairWeak231` -/

/-- **Two-scale propagation, level form**: from the global level-1 bound
`H1F_419 Fin` (coefficient `1/Fin`, every set `T`), fibre heredity at
the *target* scale `Ktgt`, and the coefficient budget
`4·Mdbl⁴·Fin ≤ Ktgt`, conclude the `AvgPairWeak231` level inequality at
scale `Ktgt`. Proof is Sub420's per-fibre argument
(`pair_ge419_F` at `Fin`, heredity squared) summed over
`good_r^{Ktgt}`, with the final coefficient comparison
`τ(r)/Ktgt ≤ τ(r)/(4·Mdbl⁴·Fin)`. -/
theorem avgPairWeak_level_of_H1F_two_scale488 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ Ktgt Fin Mdbl : ℝ}
    (hτpos : 0 < τ₁) (hKtgt : 0 < Ktgt) (hFinpos : 0 < Fin) (h2Fin : 1 ≤ 2 * Fin)
    (hMdblpos : 0 < Mdbl)
    (hHF : Erdos787Analytic.Sub420Propagate.H1F_419 Fin)
    (hhered : Erdos787Analytic.Sub420Propagate.FibreHeredity419 S τ₁ Ktgt Mdbl)
    (hbudget : 4 * Mdbl ^ 4 * Fin ≤ Ktgt) {r : ℕ} (hr : 1 ≤ r) :
    (2 * tau44 τ₁ Ktgt (r + 1))
        * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ Ktgt) r,
          ((pairEnergy38 S r y : ℕ) : ℝ)
            / ((extSet38 S r y).card : ℝ) := by
  classical
  have hdenpos : (0 : ℝ) < 4 * Mdbl ^ 4 * Fin :=
    mul_pos (mul_pos (by norm_num) (pow_pos hMdblpos 4)) hFinpos
  have hτrpos : (0 : ℝ) < tau44 τ₁ Ktgt r := tau44_pos hτpos hKtgt r
  have hterm : ∀ y ∈ goodPrefixes S (tau44 τ₁ Ktgt) r,
      ((extSet38 S r y).card : ℝ) / (4 * Mdbl ^ 4 * Fin)
        ≤ ((pairEnergy38 S r y : ℕ) : ℝ)
          / ((extSet38 S r y).card : ℝ) := by
    intro y hy
    have hτle : tau44 τ₁ Ktgt r
        ≤ ((extSet38 S r y).card : ℝ) :=
      tau44_le_card_extSet38_of_mem_goodPrefixes hr hy
    have heposR : (0 : ℝ) < ((extSet38 S r y).card : ℝ) :=
      lt_of_lt_of_le hτrpos hτle
    have hEpos : 0 < (extSet38 S r y).card := by exact_mod_cast heposR
    have hpair := Erdos787Analytic.Sub420Propagate.pair_ge419_F hNodd hFinpos
      h2Fin hMdblpos hHF hEpos (hhered r y hy)
    rw [le_div_iff₀ heposR]
    have heq : ((extSet38 S r y).card : ℝ) / (4 * Mdbl ^ 4 * Fin)
          * ((extSet38 S r y).card : ℝ)
        = ((extSet38 S r y).card : ℝ) ^ 2 / (4 * Mdbl ^ 4 * Fin) := by
      rw [div_mul_eq_mul_div, ← pow_two]
    rw [heq]
    exact hpair
  have hsum : tau44 τ₁ Ktgt r
        * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ)
        / (4 * Mdbl ^ 4 * Fin)
      ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ Ktgt) r,
          ((pairEnergy38 S r y : ℕ) : ℝ)
            / ((extSet38 S r y).card : ℝ) := by
    calc tau44 τ₁ Ktgt r
            * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ)
            / (4 * Mdbl ^ 4 * Fin)
        = ∑ _y ∈ goodPrefixes S (tau44 τ₁ Ktgt) r,
            tau44 τ₁ Ktgt r / (4 * Mdbl ^ 4 * Fin) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ Ktgt) r,
            ((extSet38 S r y).card : ℝ) / (4 * Mdbl ^ 4 * Fin) :=
          Finset.sum_le_sum (fun y hy =>
            (div_le_div_iff_of_pos_right hdenpos).mpr
              (tau44_le_card_extSet38_of_mem_goodPrefixes hr hy))
      _ ≤ ∑ y ∈ goodPrefixes S (tau44 τ₁ Ktgt) r,
            ((pairEnergy38 S r y : ℕ) : ℝ)
              / ((extSet38 S r y).card : ℝ) :=
          Finset.sum_le_sum hterm
  have htarget : (2 * tau44 τ₁ Ktgt (r + 1))
        * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ)
      = tau44 τ₁ Ktgt r
        * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ) / Ktgt := by
    rw [two_tau488 hKtgt hr]
    ring
  have hcoeff : tau44 τ₁ Ktgt r
        * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ) / Ktgt
      ≤ tau44 τ₁ Ktgt r
        * ((goodPrefixes S (tau44 τ₁ Ktgt) r).card : ℝ)
        / (4 * Mdbl ^ 4 * Fin) :=
    div_le_div_of_nonneg_left
      (mul_nonneg hτrpos.le (Nat.cast_nonneg _)) hdenpos hbudget
  rw [htarget]
  exact le_trans hcoeff hsum

/-- **Two-scale propagation, all levels**: `H1F_419 Fin` (global) + fibre
heredity at `Ktgt` + `4·Mdbl⁴·Fin ≤ Ktgt` imply
`AvgPairWeak231 (kf := kf) S τ₁ Ktgt`. -/
theorem avgPairWeak231_of_H1F_two_scale488 {kf N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} {τ₁ Ktgt Fin Mdbl : ℝ}
    (hτpos : 0 < τ₁) (hKtgt : 0 < Ktgt) (hFinpos : 0 < Fin) (h2Fin : 1 ≤ 2 * Fin)
    (hMdblpos : 0 < Mdbl)
    (hHF : Erdos787Analytic.Sub420Propagate.H1F_419 Fin)
    (hhered : Erdos787Analytic.Sub420Propagate.FibreHeredity419 S τ₁ Ktgt Mdbl)
    (hbudget : 4 * Mdbl ^ 4 * Fin ≤ Ktgt) :
    Erdos787Analytic.Sub231WeakFibre.AvgPairWeak231 (kf := kf) S τ₁ Ktgt :=
  fun r hr1 _ => avgPairWeak_level_of_H1F_two_scale488 hNodd hτpos hKtgt
    hFinpos h2Fin hMdblpos hHF hhered hbudget hr1

/-- Fibre heredity from full `MidAvg44` (wrapper of Sub420
`fibreHeredity419_of_midAvg44`): the input §2 consumes at produced
tuples if `MidAvg44 S τ₁ 1 Mdbl 2` is available. (The restricted
`MidAvgExtRep44` package does *not* give this at `F`-scale,
Sub420 `tau44_F_lt_tau44_Mdbl419`.) -/
theorem heredity_of_midAvg488 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {τ₁ F Mdbl : ℝ} (hSpos : 0 < S.card) (hτpos : 0 < τ₁) (hFpos : 0 < F)
    (hMdbl1 : 1 ≤ Mdbl) (hMid : MidAvg44 S τ₁ 1 Mdbl 2) :
    Erdos787Analytic.Sub420Propagate.FibreHeredity419 S τ₁ F Mdbl :=
  Erdos787Analytic.Sub420Propagate.fibreHeredity419_of_midAvg44 hSpos hτpos
    hFpos hMdbl1 hMid

/-! ## §3. Budget arithmetic (eventually) -/

theorem loss488_pos488 {kf : ℕ} (hk : 1 ≤ kf) : (0 : ℝ) < loss488 kf := by
  have hMpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hk)
  unfold loss488
  exact mul_pos (by norm_num) (pow_pos hMpos 4)

theorem Fin488_pos488 {kf : ℕ} (hk : 1 ≤ kf) : (0 : ℝ) < Fin488 kf := by
  unfold Fin488
  exact div_pos (by positivity) (loss488_pos488 hk)

/-- `4·(Mdbl kf)⁴ · Fin488 kf = 8·exp(363·kf)` (the two-scale budget is
an equality, every `kf ≥ 1`). -/
theorem four_pow_mul_Fin488 {kf : ℕ} (hk : 1 ≤ kf) :
    4 * (Sub69MdblBound.Mdbl kf) ^ 4 * Fin488 kf
      = 8 * Real.exp (363 * (kf : ℝ)) := by
  have hloss : loss488 kf ≠ 0 := (loss488_pos488 hk).ne'
  have hMpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hk)
  unfold Fin488 loss488 at *
  field_simp [hMpos.ne']

/-- `log (4·Mdbl⁴) ≤ 1000·log kf + 2802` for `2 ≤ kf`
(from `log_Mdbl_le_sharp`: `2·log2 + 4·(250·log kf + 700)`, `log4 ≤ 2`). -/
theorem log_loss_le488 {kf : ℕ} (hk : 2 ≤ kf) :
    Real.log (loss488 kf) ≤ 1000 * Real.log (kf : ℝ) + 2802 := by
  have hMpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl (by omega))
  have hlogM := log_Mdbl_le488 hk
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have heq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [heq, Real.log_pow]
    have h := Real.log_two_lt_d9
    push_cast
    linarith [h]
  unfold loss488
  rw [Real.log_mul (by norm_num) (pow_pos hMpos 4).ne', Real.log_pow]
  push_cast
  linarith [hlogM, hlog4]

/-- Eventually `B237 kf ≤ kf` (from Sub237 `exists_kf0_scale237` at
`C = 1`: `(B + B¹² + 2)¹² ≤ kf` and `B ≤ B + B¹² + 2 ≤ (B + B¹² + 2)¹²`). -/
theorem eventually_B237_le_kf488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → B237 kf ≤ (kf : ℝ) := by
  obtain ⟨kf0, hk0⟩ := exists_kf0_scale237 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max kf0 2, fun kf hkf => ?_⟩
  have hkf2 : 2 ≤ kf := le_trans (le_max_right kf0 2) hkf
  have hk0kf : kf0 ≤ kf := le_trans (le_max_left kf0 2) hkf
  have hbig := (hk0 kf hk0kf).1
  simp only [one_mul] at hbig
  have hBnn : (0 : ℝ) ≤ B237 kf := B237_nonneg237 (by omega)
  have hΛge1 : (1 : ℝ) ≤ B237 kf + 1 * (B237 kf) ^ 12 + 2 := by
    have hnn : (0 : ℝ) ≤ (B237 kf) ^ 12 := pow_nonneg hBnn 12
    linarith [hnn, hBnn]
  have hΛle : B237 kf + 1 * (B237 kf) ^ 12 + 2
      ≤ (B237 kf + 1 * (B237 kf) ^ 12 + 2) ^ 12 := by
    calc B237 kf + 1 * (B237 kf) ^ 12 + 2
        = (B237 kf + 1 * (B237 kf) ^ 12 + 2) ^ 1 := by rw [pow_one]
      _ ≤ (B237 kf + 1 * (B237 kf) ^ 12 + 2) ^ 12 :=
          pow_le_pow_right₀ hΛge1 (by norm_num)
  have hBle : B237 kf ≤ B237 kf + 1 * (B237 kf) ^ 12 + 2 := by
    have hnn : (0 : ℝ) ≤ (B237 kf) ^ 12 := pow_nonneg hBnn 12
    linarith [hnn]
  linarith [hBle, hΛle, hbig]

/-- Eventually `log (4·Mdbl⁴) ≤ kf` (hence `≤ 363·kf`): the one-off
Sub420 log-loss is `O(log kf)`, absorbed by the `363·kf` scale with a
factor `kf/log kf` to spare. This is the precise sense in which the
budget (not the same-scale coefficient, §1) fits. -/
theorem eventually_log_loss_le_kf488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → Real.log (loss488 kf) ≤ (kf : ℝ) := by
  obtain ⟨kf0, hk0⟩ := eventually_B237_le_kf488
  refine ⟨max kf0 2, fun kf hkf => ?_⟩
  have hkf2 : 2 ≤ kf := le_trans (le_max_right kf0 2) hkf
  have hk0kf : kf0 ≤ kf := le_trans (le_max_left kf0 2) hkf
  have hB := hk0 kf hk0kf
  have hlog := log_loss_le488 hkf2
  unfold B237 at hB
  linarith [hlog, hB]

/-- Eventually `log (4·Mdbl⁴) ≤ 363·kf`. -/
theorem eventually_log_loss_le_363488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → Real.log (loss488 kf) ≤ 363 * (kf : ℝ) := by
  obtain ⟨kf0, hk0⟩ := eventually_log_loss_le_kf488
  refine ⟨kf0, fun kf hkf => ?_⟩
  have h1 := hk0 kf hkf
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  linarith [h1, hkR]

/-- Eventually the one-off log-loss fits the Sub237 margin at `r ≥ 2`:
`log (4·Mdbl⁴) ≤ kf·(360r - 367)` for all `2 ≤ r` (the coefficient is
`≥ 353` there). -/
theorem eventually_log_loss_le_margin488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → ∀ r : ℕ, 2 ≤ r →
      Real.log (loss488 kf) ≤ (kf : ℝ) * (360 * (r : ℝ) - 367) := by
  obtain ⟨kf0, hk0⟩ := eventually_log_loss_le_kf488
  refine ⟨kf0, fun kf hkf r hr => ?_⟩
  have h1 := hk0 kf hkf
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hcoeff : (kf : ℝ) * 1 ≤ (kf : ℝ) * (360 * (r : ℝ) - 367) := by
    apply mul_le_mul_of_nonneg_left _ hkR
    linarith [hrR]
  linarith [h1, hcoeff]

/-- Eventually even the *hypothetical iterated* loss fits the margin:
`(r-1)·log(4·Mdbl⁴) ≤ kf·(360r - 367)` for all `2 ≤ r` (no bound `r < kf`
needed). Sub420 itself loses only one factor (§1); this is the arithmetic
the task asked to check, and it passes because `log(4·Mdbl⁴) ≤ kf`
eventually while the margin grows like `360·kf` per level. -/
theorem eventually_iterated_log_loss_le_margin488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → ∀ r : ℕ, 2 ≤ r →
      ((r : ℝ) - 1) * Real.log (loss488 kf)
        ≤ (kf : ℝ) * (360 * (r : ℝ) - 367) := by
  obtain ⟨kf0, hk0⟩ := eventually_log_loss_le_kf488
  refine ⟨kf0, fun kf hkf r hr => ?_⟩
  have h1 := hk0 kf hkf
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfactor : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith [hrR]
  calc ((r : ℝ) - 1) * Real.log (loss488 kf)
      ≤ ((r : ℝ) - 1) * (kf : ℝ) := mul_le_mul_of_nonneg_left h1 hfactor
    _ ≤ (360 * (r : ℝ) - 367) * (kf : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hkR
        linarith [hrR]
    _ = (kf : ℝ) * (360 * (r : ℝ) - 367) := by ring

/-- **The margin formula fails at `r = 1`**: `kf·(360·1 - 367) = -7·kf < 0`
while `log (4·Mdbl⁴) > 0` (`Mdbl ≥ 2` for `kf ≥ 1`). The
`kf·(360r-367)` expression is the `r ≥ 2` slack of Sub237 `hlogineq`
(`Scale236_of_big237` assumes `2 ≤ r`); it is not a budget at `r = 1`,
and the one-off loss must be paid from the `363·kf` scale itself
(§2–§3), where it fits eventually. -/
theorem margin_r1_false488 {kf : ℕ} (hk : 1 ≤ kf) :
    ¬ (Real.log (loss488 kf) ≤ (kf : ℝ) * (360 * (1 : ℝ) - 367)) := by
  intro h
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd kf := Sub69MdblBound.one_le_Dd hk
  have hM2 : (2 : ℝ) ≤ Sub69MdblBound.Mdbl kf := by
    rw [mdbl_eq488]
    linarith [hDd1]
  have hloss1 : (1 : ℝ) < loss488 kf := by
    unfold loss488
    have hpow : (16 : ℝ) ≤ (Sub69MdblBound.Mdbl kf) ^ 4 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hM2 4
      norm_num at h ⊢
      exact h
    linarith [hpow]
  have hlogpos : (0 : ℝ) < Real.log (loss488 kf) := Real.log_pos hloss1
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  norm_num at h
  linarith [h, hlogpos, hkR]

/-- Eventually `1 ≤ 2·Fin488 kf`: `loss488 kf ≤ exp(kf) ≤ 16·exp(363·kf)`,
so `Fin488 kf ≥ 1/2`. (Hypothesis `h2Fin` of §2, discharged eventually.) -/
theorem eventually_one_le_two_Fin488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf → 1 ≤ 2 * Fin488 kf := by
  obtain ⟨kf0, hk0⟩ := eventually_log_loss_le_kf488
  refine ⟨max kf0 1, fun kf hkf => ?_⟩
  have hk1 : 1 ≤ kf := le_trans (le_max_right kf0 1) hkf
  have hk0kf : kf0 ≤ kf := le_trans (le_max_left kf0 1) hkf
  have hlog := hk0 kf hk0kf
  have hlosspos := loss488_pos488 hk1
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hloss_le_exp : loss488 kf ≤ Real.exp (kf : ℝ) := by
    have heq : loss488 kf = Real.exp (Real.log (loss488 kf)) :=
      (Real.exp_log hlosspos).symm
    rw [heq]
    exact Real.exp_le_exp.mpr hlog
  have hexp_le : Real.exp (kf : ℝ) ≤ 16 * Real.exp (363 * (kf : ℝ)) := by
    have h1 : Real.exp (kf : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [hkR])
    have hpos := Real.exp_pos (363 * (kf : ℝ))
    linarith [h1, hpos]
  have hloss_le : loss488 kf ≤ 16 * Real.exp (363 * (kf : ℝ)) :=
    le_trans hloss_le_exp hexp_le
  have hFin : (1 : ℝ) / 2 ≤ Fin488 kf := by
    unfold Fin488
    rw [le_div_iff₀ hlosspos]
    linarith [hloss_le, Real.exp_pos (363 * (kf : ℝ))]
  linarith [hFin]

/-- Eventually `log (Fin488 kf / 2) ≥ kf`: the strengthened coefficient
still leaves `≥ kf` of log-budget, so any budget of the form
`C·Λ₁¹² ≤ kf` (the `hkfBig` shape) transfers to `Fin488`-scale
eventually. `log(Fin/2) = 363·kf + log4 - log(loss) ≥ 363·kf + log4 - kf`. -/
theorem eventually_log_Fin_div_two_ge488 {C : ℝ} :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ) →
      C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12
        ≤ Real.log (Fin488 kf / 2) := by
  obtain ⟨kf0, hk0⟩ := eventually_log_loss_le_kf488
  refine ⟨max kf0 1, fun kf hkf hbud => ?_⟩
  have hk1 : 1 ≤ kf := le_trans (le_max_right kf0 1) hkf
  have hk0kf : kf0 ≤ kf := le_trans (le_max_left kf0 1) hkf
  have hlog := hk0 kf hk0kf
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hlogFin : Real.log (Fin488 kf / 2)
      = 363 * (kf : ℝ) + Real.log 4 - Real.log (loss488 kf) := by
    have hlosspos := loss488_pos488 hk1
    have heq : Fin488 kf / 2
        = (4 * Real.exp (363 * (kf : ℝ))) / loss488 kf := by
      unfold Fin488
      ring
    rw [heq, Real.log_div (by positivity) hlosspos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [hlogFin]
  linarith [hbud, hlog, hlog4nn, hkR]

/-! ## §4. Level-1 hybrid reality check (Sub493) -/

/-- Sub493 hybrid quoted (`avgPairWeak_level1_produced484`,
Sub493First:892-906): `KMInput230le265 C` + budget `C·Λ₁¹² ≤ kf` at a
produced tuple prove `AvgPairWeak` at `r = 1`, scale `8·exp(363·kf)`,
for *that* produced set `S = X''.image f`. This discharges `HNum1_483`
in Sub490's package; it is a statement about the single set `S`, not
the all-sets bound `H1F_419` that propagation (§2) consumes. -/
theorem level1_hybrid_quote488 {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hkfBig : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f) :
    (2 * tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) (1 + 1))
        * ((goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (8 * Real.exp (363 * (kf : ℝ)))) 1,
          ((pairEnergy38 (X''.image f) 1 y : ℕ) : ℝ)
            / ((extSet38 (X''.image f) 1 y).card : ℝ) :=
  Erdos787Analytic.Sub493First.avgPairWeak_level1_produced484 hC hKM hkfBig hprod

/-- **Stronger coefficient at the produced set itself** (Sub493
`hybrid484` at `K := Fin488 kf`): under KM + the transferred budget
`C·Λ₁¹² ≤ log(Fin488/2)`, the level-1 bound at `S = X''.image f` holds
with coefficient `1/Fin488` — i.e. `H1F` *for this one set `S`* (note
`tau44 τ₁ K 1 = τ₁` is `K`-independent, so `good_1` is the same).
The budget is affordable eventually (§3
`eventually_log_Fin_div_two_ge488`); what is missing for §2 is the
same statement for every fibre `T = E_y`, whose density floor is not
available (§5). -/
theorem level1_strong_produced488 {C : ℝ} (hC : 0 < C)
    (hKM : KMInput230le265 C)
    {kf N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    (hBudFin : C * (B237 kf + C * (B237 kf) ^ 12 + 2) ^ 12
      ≤ Real.log (Fin488 kf / 2)) :
    (2 * tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
          (Fin488 kf) (1 + 1))
        * ((goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (Fin488 kf)) 1).card : ℝ)
      ≤ ∑ y ∈ goodPrefixes (X''.image f)
            (tau44 (Sub57FinalAssembly.tau1Canon (X''.image f))
              (Fin488 kf)) 1,
          ((pairEnergy38 (X''.image f) 1 y : ℕ) : ℝ)
            / ((extSet38 (X''.image f) 1 y).card : ℝ) := by
  classical
  have hprod2 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  obtain ⟨_, hk2⟩ :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata)
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne
    hhalf hf hNbound
  have hkpos : 0 < kf := by omega
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens34]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  exact Erdos787Analytic.Sub493First.hybrid484 hC.le hKM hNodd hk2 hSpos
    hdens34 (Fin488_pos488 hkpos) hBudFin

/-! ## §5. Why the hybrid does not supply `H1F_419` for fibres:
the density floor is lost at `r ≥ 2` -/

/-- Eventually `34·Mdbl⁴ < 4·(8·exp(363·kf))` (i.e. the density-floor
denominator `34·Mdbl⁴` is eventually below `4K`, `K = 8·exp(363·kf)`):
`34·Mdbl⁴ = (17/2)·loss ≤ (17/2)·exp(363·kf) < 32·exp(363·kf)`. -/
theorem eventually_Mdbl_pow_lt_K488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      34 * (Sub69MdblBound.Mdbl kf) ^ 4
        < 4 * (8 * Real.exp (363 * (kf : ℝ))) := by
  obtain ⟨kf0, hk0⟩ := eventually_log_loss_le_kf488
  refine ⟨max kf0 1, fun kf hkf => ?_⟩
  have hk1 : 1 ≤ kf := le_trans (le_max_right kf0 1) hkf
  have hk0kf : kf0 ≤ kf := le_trans (le_max_left kf0 1) hkf
  have hlog := hk0 kf hk0kf
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hlosspos := loss488_pos488 hk1
  have hloss_le : loss488 kf ≤ Real.exp (363 * (kf : ℝ)) := by
    have heq : loss488 kf = Real.exp (Real.log (loss488 kf)) :=
      (Real.exp_log hlosspos).symm
    rw [heq]
    exact Real.exp_le_exp.mpr (by linarith [hlog, hkR])
  have hpos := Real.exp_pos (363 * (kf : ℝ))
  have heq34 : 34 * (Sub69MdblBound.Mdbl kf) ^ 4
      = (17 / 2) * loss488 kf := by
    unfold loss488
    ring
  rw [heq34]
  linarith [hloss_le, hpos]

/-- **Threshold below the density floor at `r = 2`** (generic form):
if `τ₁ ≤ N/2` and `34·Mdbl⁴ < 4K` (positive), then
`tau44 τ₁ K 2 < (1/(34·Mdbl⁴))·N`. Hence `y ∈ good_2` (which gives only
`|E_y| ≥ tau44 τ₁ K 2`) does *not* imply the density floor
`|E_y| ≥ (1/(34·Mdbl⁴))·N` that `hybrid484` consumes for its set;
applying the hybrid to a fibre `T = E_y` needs that floor proved
separately for `E_y`, not quoted from `good_2`. -/
theorem tau44_two_lt_density_floor488 {τ₁ N Mdbl K : ℝ}
    (hN : 0 < N) (_hτ₁nn : 0 ≤ τ₁) (hτ₁le : τ₁ ≤ N / 2)
    (hMdbl : 0 < Mdbl) (hK : 0 < K)
    (hdom : 34 * Mdbl ^ 4 < 4 * K) :
    tau44 τ₁ K 2 < (1 / (34 * Mdbl ^ 4)) * N := by
  have h2K : (0 : ℝ) < 2 * K := by linarith [hK]
  have h34 : (0 : ℝ) < 34 * Mdbl ^ 4 := by positivity
  have htau2 : tau44 τ₁ K 2 = τ₁ / (2 * K) := by
    simp only [tau44, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have hstep : τ₁ / (2 * K) ≤ (N / 2) / (2 * K) :=
    (div_le_div_iff_of_pos_right h2K).mpr hτ₁le
  have heq1 : (N / 2) / (2 * K) = N / (4 * K) := by ring
  have hstep2 : N / (4 * K) < N / (34 * Mdbl ^ 4) :=
    div_lt_div_of_pos_left hN h34 hdom
  have heq2 : (1 / (34 * Mdbl ^ 4)) * N = N / (34 * Mdbl ^ 4) := by ring
  rw [htau2, heq2]
  exact lt_of_le_of_lt (le_trans hstep (le_of_eq heq1)) hstep2

/-! ## §6. Main conditional: `WeightedAt` modulo global level-1 +
fibre heredity (the propagation package) -/

/-- **`WeightedAt kf` modulo the propagation package**: for every `kf`
(with `1 ≤ 2·Fin488 kf` assumed at this `kf`), the global level-1 bound
`H1F_419 (Fin488 kf)` (every set `T`, every ambient `N`) together with
fibre heredity at every produced tuple implies `WeightedAt kf`, via
§2 (`avgPairWeak231_of_H1F_two_scale488`, budget = equality
`4·Mdbl⁴·Fin488 = 8·exp(363·kf)`) and Sub416's
`weightedAt_iff_avgPairWeak416`. Compare Sub490's package
(`GapFibre247 + FirstMoment247 + HNum1_483`, `weightedAt483_of_package`)
and Sub493's improvement (`GapFibre247 + UniformInt252`, level-1 by
hybrid): the propagation package drops `GapFibre247`/`FirstMoment247`
entirely, at the cost of the all-sets `H1F_419 (Fin488 kf)` input,
which the Sub493 hybrid does *not* supply (§§4–5; it supplies the
`Fin488` coefficient only for the produced set `S` itself). -/
theorem weightedAt_of_level1_propagation488 {kf : ℕ}
    (hH1F : Erdos787Analytic.Sub420Propagate.H1F_419 (Fin488 kf))
    (h2Fin : 1 ≤ 2 * Fin488 kf)
    (hHered : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
      Erdos787Analytic.Sub420Propagate.FibreHeredity419 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363 * (kf : ℝ))) (Sub69MdblBound.Mdbl kf)) :
    Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  classical
  refine Erdos787Analytic.Sub416WeightedCheck.weightedAt_iff_avgPairWeak416.mpr ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  have hprod0 := hprod
  obtain ⟨hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag, hXpne,
    _hthrXp, _hXsub, hhalf, hf, _hNgt, _hNle, hNbound, hNodd⟩ := hprod
  obtain ⟨_, hk2⟩ :=
    (Erdos787Analytic.Sub215FourierPair.hk88_of_threshold215 hdata)
  have hkpos : 0 < kf := by omega
  have hdens34 := Erdos787Analytic.Sub230KMHp1.density34_min230 hk2 hXpne
    hhalf hf hNbound
  have hMdpos : (0 : ℝ) < Sub69MdblBound.Mdbl kf :=
    lt_of_lt_of_le one_pos (Sub69MdblBound.one_le_Mdbl hkpos)
  have hsposR : (0 : ℝ) < ((X''.image f).card : ℝ) := by
    have hpos : (0 : ℝ)
        < (1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)) * (N : ℝ) :=
      mul_pos (div_pos one_pos (mul_pos (by norm_num) (pow_pos hMdpos 4)))
        (by exact_mod_cast NeZero.pos N)
    linarith [hpos, hdens34]
  have hSpos : 0 < (X''.image f).card := by exact_mod_cast hsposR
  have hτpos : (0 : ℝ) < Sub57FinalAssembly.tau1Canon (X''.image f) :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (kf : ℝ)) := by positivity
  have hbudget : 4 * (Sub69MdblBound.Mdbl kf) ^ 4 * Fin488 kf
      ≤ 8 * Real.exp (363 * (kf : ℝ)) := le_of_eq (four_pow_mul_Fin488 hkpos)
  exact avgPairWeak231_of_H1F_two_scale488 hNodd hτpos hKpos
    (Fin488_pos488 hkpos) h2Fin hMdpos hH1F (hHered hprod0) hbudget

/-- **Eventual form**: there is `kf0` such that for every `kf ≥ kf0`,
the propagation package at `kf` (`H1F_419 (Fin488 kf)` + fibre heredity
at produced tuples) implies `WeightedAt kf` (`1 ≤ 2·Fin488 kf` is
discharged by §3). -/
theorem exists_kf0_weightedAt_of_level1_propagation488 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      Erdos787Analytic.Sub420Propagate.H1F_419 (Fin488 kf) →
      (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N) X Y Y0 Xp X'' d f →
        Erdos787Analytic.Sub420Propagate.FibreHeredity419 (X''.image f)
          (Sub57FinalAssembly.tau1Canon (X''.image f))
          (8 * Real.exp (363 * (kf : ℝ))) (Sub69MdblBound.Mdbl kf)) →
      Erdos787Analytic.Sub366Bridge.WeightedAt kf := by
  obtain ⟨kf0, hk0⟩ := eventually_one_le_two_Fin488
  exact ⟨kf0, fun kf hkf hH1F hHered =>
    weightedAt_of_level1_propagation488 hH1F (hk0 kf hkf) hHered⟩

end Erdos787Analytic.Sub513Prop

#print axioms Erdos787Analytic.Sub513Prop.two_tau488
#print axioms Erdos787Analytic.Sub513Prop.target_eq_loss_mul_propagated488
#print axioms Erdos787Analytic.Sub513Prop.same_scale_budget_false488
#print axioms Erdos787Analytic.Sub513Prop.avgPairWeak_level_of_H1F_two_scale488
#print axioms Erdos787Analytic.Sub513Prop.avgPairWeak231_of_H1F_two_scale488
#print axioms Erdos787Analytic.Sub513Prop.log_loss_le488
#print axioms Erdos787Analytic.Sub513Prop.eventually_log_loss_le_kf488
#print axioms Erdos787Analytic.Sub513Prop.eventually_log_loss_le_margin488
#print axioms Erdos787Analytic.Sub513Prop.eventually_iterated_log_loss_le_margin488
#print axioms Erdos787Analytic.Sub513Prop.margin_r1_false488
#print axioms Erdos787Analytic.Sub513Prop.eventually_one_le_two_Fin488
#print axioms Erdos787Analytic.Sub513Prop.eventually_log_Fin_div_two_ge488
#print axioms Erdos787Analytic.Sub513Prop.level1_strong_produced488
#print axioms Erdos787Analytic.Sub513Prop.eventually_Mdbl_pow_lt_K488
#print axioms Erdos787Analytic.Sub513Prop.tau44_two_lt_density_floor488
#print axioms Erdos787Analytic.Sub513Prop.weightedAt_of_level1_propagation488
#print axioms Erdos787Analytic.Sub513Prop.exists_kf0_weightedAt_of_level1_propagation488
