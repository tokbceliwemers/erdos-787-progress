import Erdos787Analytic.Sub440Config
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub481Ledger
import Erdos787Analytic.Sub406Step403
import Erdos787Analytic.Sub552Thin
import Erdos787Analytic.Sub450RankStep
import Erdos787Analytic.Sub474Vol
import Erdos787Analytic.Sub457Iter
import Erdos787Analytic.Sub540Moment2
import Erdos787Analytic.Sub437Scaled435

/-!
# Sub496 — KM-gain (1+1/32) recheck of the 435-iterator ledger

Scratch only: `C:\Temp\opencode\sub496_ledger.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub553Ledger`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub496_ledger.lean` (retry once).
No edits under `proofs/`.

## What is proved here

`GainKM496` (§2) is taken as a hypothesis: on failure of any of
Row/C2/G2k, some coordinate gains the uniform factor `1+1/32`
(the factor produced for a single density by Sub406
`nice_to_box`, line 66: `(1+1/32) * density ≤ density'`, with
rank `+K63_278*(d0+2)^8` and size loss `2^{-loss d0 r}`).
This replaces the weak gains audited in Sub481
(`config_not_reachable476`: G1 `min(ε²αδB,1/16)` at the Config
floor gives exponent `e=731`, resp. `1452`; G2 coset gives
`exp(cH²)`; required `e ≤ e_max = 13`).

Proved in this file, modulo `GainKM496` and the explicit
iterator-package hypotheses stated in `ledger496` (finite
sequences `γseq/rankseq/msize`, per-step size-loss step in exp
form, initial floors — the same package shape as Sub454
`Iter452`/`ledger452` and Sub457 §1):

* `gainKM496_to_gain438_288`: for `k ≥ 9216`, `GainKM496`
  implies Sub440 `Gain438 k 288` (Row/C2 factor
  `1+288/(9216k²) ≤ 1+1/32` for all `k ≥ 1`; G2k factor
  `1+288/k ≤ 1+1/32` iff `k ≥ 9216`).
* `steps_le_320000496`: product gains `(1+1/32)` with
  `γ0_j ≥ exp(-5000·H442 k)` (Sub447 `gamma442` floor,
  `C442g = 5000`) give at most `320000·k·H442 k` failing steps
  (Sub454 `ledger_fin452` at `δ = 1/32`; `64 · 5000kH`).
* `loss_le496`: with `d0 ≤ 8000·H442 k` and rank
  `r ≤ 10^68·k·H^9`, the Sub406 loss is
  `≤ 10^116·k·H^11`, using Sub552Thin upper bounds
  `K63_278 ≤ 10^27`, `localCoeff ≤ 10^33` and the loss
  definition (Sub406 line 18).
* `ledger496` (main): for `k ≥ 9216`, steps `≤ 320000·k·H`,
  total KM loss `≤ C1_496·k^10·H^7` with the explicit
  `C1_496 = 10^130`, and the terminal size satisfies
  `Vol438 C1_496` (Sub440 form, exponent `k^10·H^7`).
  Threshold then `C438Of C1_496 = C1_496 + 20000` by Sub440
  `config438_of_gains`/`dom438_arith`; see
  `exists_config496_of_terminalPkg` and the endpoint wrapper.
* Terminal existence wrapper `exists_terminal496` from the
  Sub457 dependent-choice machine at `δ = 1/32`, and Bohr-model
  cross-checks: Sub450 depth `r ≤ 11000H` / discharged
  `RankStep442`, Sub474 proved `/2` shrink
  (`volStep471_proved`), Sub540 sharp α-log
  `log α⁻¹ ≤ 724·log k + 2961`.

## Remaining (flagged, not hidden)

`GainKM496` itself is NOT in-tree for the Row/C2/G2k
coordinates: Sub406 proves `(1+1/32)` for one ℤ-box density;
transferring it to a coordinate gain on each failure mode
(Row/C2/G2k) is the sibling-agent task. The geometric step
spec feeding the Sub457 machine (common nested scales,
monotonicity of non-gaining coordinates, terminal `Z438`
data, `γ_j ≥ α²/2` floor for `dom438_arith`) is likewise a
hypothesis here, in the `Iter452`/`Terminal455` package shape.
-/

open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub481Ledger
open Erdos787Analytic.Sub399Capstone13
open Erdos787Analytic.Sub335Exponent
open Erdos787Analytic.Sub405Local403.Local

namespace Erdos787Analytic.Sub553Ledger

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

/-! ## §0. Explicit constants -/

/-- Volume constant of the KM ledger: `C1_496 = 10^130`
(very generous over the computed `≈10^125` total below). -/
noncomputable def C1_496 : ℝ := (10 : ℝ) ^ 130

/-- Threshold `k0_496 = 9216`: the point from which
`1 + 288/k ≤ 1 + 1/32` (G2k conversion to `Gain438 288`). -/
def k0_496 : ℕ := 9216

theorem C1_496_pos : 0 < C1_496 := by unfold C1_496; positivity

theorem C1_496_nonneg : 0 ≤ C1_496 := C1_496_pos.le

theorem one_le_C1_496 : (1 : ℝ) ≤ C1_496 := by
  unfold C1_496
  exact one_le_pow₀ (by norm_num)

theorem KHpow_nonneg496 (k a b : ℕ) :
    (0 : ℝ) ≤ (k : ℝ) ^ a * (H442 k) ^ b :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) a)
    (pow_nonneg (H442_pos k).le b)

/-- Sub552Thin upper bounds, cited (wrong-direction lower
bounds in Sub539 are not used): `Cstep265 ≤ 2000`,
`K63_278 ≤ 10^27`, `B407 ≤ 10^100`, `localCoeff ≤ 10^33`,
`Lb272 ≤ 10^32`. -/
theorem constants552_cited496 :
    Erdos787Analytic.Sub302KmAssembly.Cstep265 ≤ 2000 ∧
      (K63_278 : ℝ) ≤ (10 : ℝ) ^ 27 ∧
      Erdos787Analytic.Sub411ArbitraryBox.B407 ≤ (10 : ℝ) ^ 100 ∧
      localCoeff ≤ (10 : ℝ) ^ 33 ∧
      Lb272 K63_278 ≤ (10 : ℝ) ^ 32 :=
  ⟨Sub552Thin.Cstep265_le495, Sub552Thin.K63_278_le495,
    Sub552Thin.B407_le495, Sub552Thin.localCoeff_le495,
    Sub552Thin.Lb272_le495⟩

/-- Sub540 sharp α-log bound, cited:
`log α⁻¹ ≤ 724·log k + 2961` for `α ≥ 1/(17·Dd^4)`
(`724 = 4·181`, `Dd ≤ 2^739·k^181` from Sub481). -/
theorem log_alpha_inv_sharp496 {k : ℕ} {α : ℝ} (hk : 1 ≤ k)
    (hαpos : 0 < α)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) :
    Real.log α⁻¹ ≤ 724 * Real.log (k : ℝ) + 2961 :=
  Sub540Moment2.log_inv_alpha_le_sharp493 hk hαpos hαlow

/-- Sub481 death certificate, cited for contrast: with the
weak G1/G2 gains the budget `C·k^13·H^9` is eventually below
every available steps·H² cost scale (`e = 731/1452/… > 13`). -/
theorem config_not_reachable476_cited496 {C : ℝ} (hC : 0 ≤ C) (k0 : ℕ) :
    ∃ k ≥ k0,
      budget476 C k < stepsScale476 (gainAlphaDelta476 k) k * (H442 k) ^ 2 ∧
      budget476 C k < stepsScale476 (gainAlphaSq476 k) k * (H442 k) ^ 2 ∧
      budget476 C k < stepsScale476 (gainCoset476 k) k * (H442 k) ^ 2 ∧
      budget476 C k < stepsScale476 (gainCosetPoly476 k) k * (H442 k) ^ 2 :=
  Sub481Ledger.config_not_reachable476 hC k0

/-! ## §1. The `d0` form of the density floor -/

/--_density floor in KM `d0` form: `exp(-4000H) ≤ dens`
(Sub447 `log_alpha_inv_le442`: `log α⁻¹ ≤ 4000H`) gives
`2^{-8000H} ≤ dens` (rpow), since `log 2 ≥ 1/2`.  With
`d0 = 8000·H442 k` this is the hypothesis `d0 ≤ 8000H`
used below. -/
theorem two_rpow_neg_8000H_le496 {k : ℕ} {dens : ℝ}
    (h : Real.exp (-(4000 * H442 k)) ≤ dens) :
    (2 : ℝ) ^ (-(8000 * H442 k)) ≤ dens := by
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hlog2ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have h8000 : (4000 : ℝ) * H442 k ≤ (8000 * H442 k) * Real.log 2 := by
    calc (4000 : ℝ) * H442 k = (8000 * H442 k) * (1 / 2) := by ring
      _ ≤ (8000 * H442 k) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2ge
            (mul_nonneg (by norm_num) hHnn)
  calc (2 : ℝ) ^ (-(8000 * H442 k))
      = Real.exp (-((8000 * H442 k) * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
        congr 1
        ring
    _ ≤ Real.exp (-(4000 * H442 k)) :=
        Real.exp_le_exp.mpr (by linarith [h8000])
    _ ≤ dens := h

/-! ## §2. `GainKM496` and conversion to `Gain438` -/

/-- **KM gain hypothesis.**  Same shape as Sub440 `Gain438`,
but every failure mode gains the uniform factor `1+1/32` at
some coordinate (the Sub406 `nice_to_box` factor).  This is
an assumption of this file, not a proved in-tree statement
for Row/C2/G2k coordinates. -/
def GainKM496 (k : ℕ)
    (RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop) : Prop :=
  ∀ γ γ' : Fin k → ℝ,
    (∀ j, 0 < γ j) → (∀ j, γ' j ≤ 1) → (∀ j, γ j ≤ γ' j) →
      (RowFail γ → ∃ j, γ j * (1 + 1 / 32) ≤ γ' j) ∧
      (C2Fail γ → ∃ j, γ j * (1 + 1 / 32) ≤ γ' j) ∧
      (G2kFail γ → ∃ j, γ j * (1 + 1 / 32) ≤ γ' j)

/-- Product gain from `GainKM496` on any failure mode
(Sub440 `prod_gain_single438`). -/
theorem gainKM496_prod_gain496 {k : ℕ}
    {RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop}
    (hGain : GainKM496 k RowFail C2Fail G2kFail)
    {γ γ' : Fin k → ℝ}
    (hpos : ∀ j, 0 < γ j) (hle1 : ∀ j, γ' j ≤ 1)
    (hmono : ∀ j, γ j ≤ γ' j)
    (hfail : RowFail γ ∨ C2Fail γ ∨ G2kFail γ) :
    (∏ j, γ j) * (1 + (1 : ℝ) / 32) ≤ ∏ j, γ' j := by
  obtain ⟨hrow, hc2, hg2k⟩ := hGain γ γ' hpos hle1 hmono
  have hj : ∃ j, γ j * (1 + (1 : ℝ) / 32) ≤ γ' j := by
    rcases hfail with h | h | h
    · exact hrow h
    · exact hc2 h
    · exact hg2k h
  exact prod_gain_single438 hpos hmono hj

/-- Row/C2 comparison at `c = 288`: `1 + 288/(9216k²) ≤ 1+1/32`
for all `k ≥ 1` (since `288/9216 = 1/32` and `k² ≥ 1`). -/
theorem fac_row288_le496 {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) + 288 / (9216 * (k : ℝ) ^ 2) ≤ 1 + 1 / 32 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
  have hden : (9216 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
    calc (9216 : ℝ) = 9216 * 1 := by ring
      _ ≤ 9216 * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hksq (by norm_num)
  have hfrac : (288 : ℝ) / (9216 * (k : ℝ) ^ 2) ≤ 288 / 9216 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have h288 : (288 : ℝ) / 9216 = 1 / 32 := by norm_num
  linarith [hfrac, h288.le]

/-- G2k comparison at `c = 288`: `1 + 288/k ≤ 1 + 1/32` iff
`288 ≤ k/32` iff `k ≥ 9216`.  (Correcting the brief's
"`k ≤ 9`": `288/k ≤ 1/32` is decreasing in `k`.) -/
theorem fac_g2k288_le496 {k : ℕ} (hk : 9216 ≤ k) :
    (1 : ℝ) + 288 / (k : ℝ) ≤ 1 + 1 / 32 := by
  have hkposR : (0 : ℝ) < (k : ℝ) := by
    have h9216 : (0 : ℝ) < 9216 := by norm_num
    have hkR : (9216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkR : (9216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfrac : (288 : ℝ) / (k : ℝ) ≤ 1 / 32 := by
    rw [div_le_iff₀ hkposR]
    linarith [hkR]
  linarith [hfrac]

/-- **`GainKM496 ⇒ Gain438 k 288` for `k ≥ 9216`** (Sub440
form: Row/C2 factor `1+c/(9216k²)`, G2k factor `1+c/k`). -/
theorem gainKM496_to_gain438_288 {k : ℕ} (hk : 9216 ≤ k)
    {RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop}
    (hGain : GainKM496 k RowFail C2Fail G2kFail) :
    Gain438 k 288 RowFail C2Fail G2kFail := by
  have hk1 : 1 ≤ k := by omega
  intro γ γ' hpos hle1 hmono
  obtain ⟨hrow, hc2, hg2k⟩ := hGain γ γ' hpos hle1 hmono
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := hrow h
    exact ⟨j, le_trans
      (mul_le_mul_of_nonneg_left (fac_row288_le496 hk1) (hpos j).le) hj⟩
  · intro h
    obtain ⟨j, hj⟩ := hc2 h
    exact ⟨j, le_trans
      (mul_le_mul_of_nonneg_left (fac_row288_le496 hk1) (hpos j).le) hj⟩
  · intro h
    obtain ⟨j, hj⟩ := hg2k h
    exact ⟨j, le_trans
      (mul_le_mul_of_nonneg_left (fac_g2k288_le496 hk) (hpos j).le) hj⟩

/-! ## §3. Steps bound at `δ = 1/32` -/

/-- **Steps ≤ `320000·k·H442 k`** under product gains
`(1+1/32)` and the `gamma442` floor `γ0_j ≥ exp(-5000H)`
(Sub454 `ledger_fin452` at `δ = 1/32`: `64 · 5000kH`). -/
theorem steps_le_320000496 {k : ℕ} {γseq : ℕ → Fin k → ℝ} {n0 : ℕ}
    (hpos : ∀ n j, 0 < γseq n j) (hle1 : ∀ n j, γseq n j ≤ 1)
    (hγ0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γseq 0 j)
    (hstep : ∀ s, s < n0 →
      (∏ j, γseq s j) * (1 + (1 : ℝ) / 32) ≤ ∏ j, γseq (s + 1) j) :
    (n0 : ℝ) ≤ 320000 * (k : ℝ) * H442 k := by
  have hα0 : (Real.exp (-(5000 * H442 k))) ^ k ≤ ∏ j, γseq 0 j := by
    calc (Real.exp (-(5000 * H442 k))) ^ k
        = ∏ _j : Fin k, Real.exp (-(5000 * H442 k)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j, γseq 0 j :=
          Finset.prod_le_prod₀ (fun _j _ => (Real.exp_pos _).le)
            (fun j _ => hγ0 j)
  have hlog : Real.log ((Real.exp (-(5000 * H442 k))) ^ k)⁻¹ =
      5000 * (k : ℝ) * H442 k := by
    rw [← Real.exp_nat_mul]
    have heq : ((k : ℕ) : ℝ) * (-(5000 * H442 k)) =
        -(5000 * (k : ℝ) * H442 k) := by ring
    rw [heq, Real.exp_neg, inv_inv, Real.log_exp]
  have h := ledger_fin452 (γseq := γseq) (δ := (1 : ℝ) / 32)
    (αmin := (Real.exp (-(5000 * H442 k))) ^ k) (steps := n0)
    (by norm_num) (by norm_num) (pow_pos (Real.exp_pos _) k) hα0
    hpos hle1 hstep
  rw [hlog] at h
  have heq : (2 : ℝ) / (1 / 32) = 64 := by norm_num
  rw [heq] at h
  calc (n0 : ℝ) ≤ 64 * (5000 * (k : ℝ) * H442 k) := h
    _ = 320000 * (k : ℝ) * H442 k := by ring

/-- Scalar variant (Row `αseq` shape of Sub454 `Iter452`):
`α0 ≥ exp(-4000H)` gives `≤ 256000·H` steps at `δ = 1/32`. -/
theorem steps_le_256000H496 {k : ℕ} {αseq : ℕ → ℝ} {n0 : ℕ}
    (hαpos : ∀ n, 0 < αseq n) (hαle1 : ∀ n, αseq n ≤ 1)
    (hα0 : Real.exp (-(4000 * H442 k)) ≤ αseq 0)
    (hstep : ∀ s, s < n0 →
      αseq s * (1 + (1 : ℝ) / 32) ≤ αseq (s + 1)) :
    (n0 : ℝ) ≤ 256000 * H442 k := by
  have h := ledger_fin452 (γseq := fun i (_ : Fin 1) => αseq i)
    (δ := (1 : ℝ) / 32) (αmin := Real.exp (-(4000 * H442 k)))
    (steps := n0) (by norm_num) (by norm_num) (Real.exp_pos _)
    (by simpa using hα0) (fun i _ => hαpos i) (fun i _ => hαle1 i)
    (by intro i hi; simpa using hstep i hi)
  have hlog : Real.log (Real.exp (-(4000 * H442 k)))⁻¹ = 4000 * H442 k := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
  rw [hlog] at h
  have heq : (2 : ℝ) / (1 / 32) = 64 := by norm_num
  rw [heq] at h
  calc (n0 : ℝ) ≤ 64 * (4000 * H442 k) := h
    _ = 256000 * H442 k := by ring

/-- Terminal existence (Sub457 dependent-choice machine at
`δ = 1/32`): a step spec with terminal stutter and
nonterminal potential gain `(1+1/32)` reaches a terminal
state within `64·log Φ₀⁻¹` steps.  The geometric step spec
itself is the remaining hypothesis (see header). -/
theorem exists_terminal496 {State : Type*} {Inv Term : State → Prop}
    {StepR : State → State → Prop} {Φ : State → ℝ} {init : State}
    (hinit : Inv init)
    (hstep : ∀ s, Inv s → ∃ t, StepR s t ∧ Inv t ∧ (Term s → t = s) ∧
      (¬ Term s → Φ s * (1 + (1 : ℝ) / 32) ≤ Φ t))
    (hΦpos : ∀ s, Inv s → 0 < Φ s) (hΦ1 : ∀ s, Inv s → Φ s ≤ 1) :
    ∃ (seq : ℕ → State) (n0 : ℕ), seq 0 = init ∧ (∀ s, Inv (seq s)) ∧
      (∀ s, StepR (seq s) (seq (s + 1))) ∧ Term (seq n0) ∧
      (∀ s, s < n0 → ¬ Term (seq s)) ∧
      (n0 : ℝ) ≤ 64 * Real.log (Φ init)⁻¹ := by
  obtain ⟨seq, n0, h0, hInv, hStep, hterm, hbefore, hbound⟩ :=
    Erdos787Analytic.Sub457Iter.exists_terminal_seq455
      (δ := (1 : ℝ) / 32) hinit hstep
      (by norm_num) (by norm_num) hΦpos hΦ1
  have heq : (2 : ℝ) / (1 / 32) = 64 := by norm_num
  rw [heq] at hbound
  exact ⟨seq, n0, h0, hInv, hStep, hterm, hbefore, hbound⟩

/-! ## §4. KM rank growth and loss (Sub406 + Sub552) -/

/-- Rank after `s` steps from a per-step real bound
(Sub450 `cum_rank_le448` form, reproved for `ℕ` ranks). -/
theorem rank_le_of_step496 {rankseq : ℕ → ℕ} {Δ R0 : ℝ}
    (h0 : ((rankseq 0 : ℕ) : ℝ) ≤ R0)
    (hstep : ∀ s, ((rankseq (s + 1) : ℕ) : ℝ) ≤
      ((rankseq s : ℕ) : ℝ) + Δ) :
    ∀ s, ((rankseq s : ℕ) : ℝ) ≤ R0 + (s : ℝ) * Δ := by
  intro s
  induction s with
  | zero => simpa using h0
  | succ s ih =>
    calc ((rankseq (s + 1) : ℕ) : ℝ)
        ≤ ((rankseq s : ℕ) : ℝ) + Δ := hstep s
      _ ≤ (R0 + (s : ℝ) * Δ) + Δ := by linarith [ih]
      _ = R0 + ((s + 1 : ℕ) : ℝ) * Δ := by push_cast; ring

/-- Sub450 cumulative-rank wrapper (real sequences), cited. -/
theorem cum_rank_le448_cited496 {R : ℕ → ℝ} {D : ℝ}
    (h : ∀ s, R (s + 1) ≤ R s + D) :
    ∀ s, R s ≤ R 0 + (s : ℝ) * D :=
  Sub450RankStep.cum_rank_le448 h

/-- Per-step KM rank increment bound: `K63·(d0+2)^8 ≤ 10^59·H^8`
for `d0 ≤ 8000H` (Sub406 `nice_to_box` rank bound
`s ≤ r + K63·(d0+2)^8`; Sub552 `K63 ≤ 10^27`). -/
theorem rankInc_le496 {k : ℕ} (_hk : 1 ≤ k) {d0 : ℝ}
    (hd0 : 0 ≤ d0) (hd0le : d0 ≤ 8000 * H442 k) :
    (K63_278 : ℝ) * (d0 + 2) ^ 8 ≤ (10 : ℝ) ^ 59 * (H442 k) ^ 8 := by
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hd2nn : (0 : ℝ) ≤ d0 + 2 := by linarith [hd0]
  have hd2 : d0 + 2 ≤ 10000 * H442 k := by linarith [hd0le, hH1]
  calc (K63_278 : ℝ) * (d0 + 2) ^ 8
      ≤ (10 : ℝ) ^ 27 * (10000 * H442 k) ^ 8 :=
        mul_le_mul Sub552Thin.K63_278_le495
          (pow_le_pow_left₀ hd2nn hd2 8) (pow_nonneg hd2nn 8)
          (by norm_num)
    _ = (10 : ℝ) ^ 59 * (H442 k) ^ 8 := by
        rw [mul_pow, show (10000 : ℝ) ^ 8 = (10 : ℝ) ^ 32 by norm_num]
        ring

/-- Uniform KM loss bound.  `loss` is Sub406 line 18:
`localCoeff·K63·(d0+2)^10 + localCoeff·(d0+2)^2·(r+1)`.
With `localCoeff ≤ 10^33`, `K63 ≤ 10^27` (Sub552Thin),
`d0+2 ≤ 10000H`, `r ≤ 10^68·k·H^9`:
`loss ≤ 10^116·k·H^11`. -/
theorem loss_le496 {k : ℕ} (hk : 1 ≤ k) {d0 : ℝ} {r : ℕ}
    (hd0 : 0 ≤ d0) (hd0le : d0 ≤ 8000 * H442 k)
    (hr : (r : ℝ) ≤ (10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9) :
    Erdos787Analytic.Sub406Step403.loss d0 r ≤
      (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk1R]
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  have hd2nn : (0 : ℝ) ≤ d0 + 2 := by linarith [hd0]
  have hd2 : d0 + 2 ≤ 10000 * H442 k := by linarith [hd0le, hH1]
  have hLcnn : (0 : ℝ) ≤ localCoeff := by
    rw [localCoeff_eq]
    have h := Lb272_nonneg K63_278
    linarith [h]
  have hKnn : (0 : ℝ) ≤ (K63_278 : ℝ) := Nat.cast_nonneg _
  have hKH9ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9 := by
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 68 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (k : ℝ) := hk1R
    have h3 : (1 : ℝ) ≤ (H442 k) ^ 9 := one_le_pow₀ hH1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9 :=
          mul_le_mul (mul_le_mul h1 h2 zero_le_one (by norm_num))
            h3 zero_le_one (by positivity)
  have hr1 : (r : ℝ) + 1 ≤ 2 * ((10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9) := by
    linarith [hr, hKH9ge1]
  have hH10le : (H442 k) ^ 10 ≤ (k : ℝ) * (H442 k) ^ 11 := by
    calc (H442 k) ^ 10 ≤ (H442 k) ^ 11 :=
          pow_le_pow_right₀ hH1 (by norm_num)
      _ ≤ (k : ℝ) * (H442 k) ^ 11 :=
          le_mul_of_one_le_left (pow_nonneg hHnn 11) hk1R
  have ht1 : localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 10 ≤
      (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 := by
    calc localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 10
        ≤ ((10 : ℝ) ^ 33 * (10 : ℝ) ^ 27) * (10000 * H442 k) ^ 10 :=
          mul_le_mul (mul_le_mul Sub552Thin.localCoeff_le495
            Sub552Thin.K63_278_le495 hKnn (by norm_num))
            (pow_le_pow_left₀ hd2nn hd2 10) (pow_nonneg hd2nn 10)
            (by positivity)
      _ = (10 : ℝ) ^ 100 * (H442 k) ^ 10 := by
          rw [mul_pow, show (10000 : ℝ) ^ 10 = (10 : ℝ) ^ 40 by norm_num]
          ring
      _ ≤ (10 : ℝ) ^ 100 * ((k : ℝ) * (H442 k) ^ 11) :=
          mul_le_mul_of_nonneg_left hH10le (by norm_num)
      _ ≤ (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 := by
          have hnn : (0 : ℝ) ≤ (k : ℝ) * (H442 k) ^ 11 := by positivity
          calc (10 : ℝ) ^ 100 * ((k : ℝ) * (H442 k) ^ 11)
              ≤ (10 : ℝ) ^ 115 * ((k : ℝ) * (H442 k) ^ 11) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num) (by norm_num)) hnn
            _ = (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 := by ring
  have ht2 : localCoeff * (d0 + 2) ^ 2 * ((r : ℝ) + 1) ≤
      (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 := by
    calc localCoeff * (d0 + 2) ^ 2 * ((r : ℝ) + 1)
        ≤ ((10 : ℝ) ^ 33 * (10000 * H442 k) ^ 2) *
            (2 * ((10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9)) :=
          mul_le_mul (mul_le_mul Sub552Thin.localCoeff_le495
            (pow_le_pow_left₀ hd2nn hd2 2) (pow_nonneg hd2nn 2)
            (by norm_num)) hr1 (by positivity) (by positivity)
      _ = (2 * (10 : ℝ) ^ 109) * (k : ℝ) * (H442 k) ^ 11 := by
          rw [mul_pow, show (10000 : ℝ) ^ 2 = (10 : ℝ) ^ 8 by norm_num]
          ring
      _ ≤ (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 := by
          have hnn : (0 : ℝ) ≤ (k : ℝ) * (H442 k) ^ 11 := by positivity
          calc (2 * (10 : ℝ) ^ 109) * (k : ℝ) * (H442 k) ^ 11
              = (2 * (10 : ℝ) ^ 109) * ((k : ℝ) * (H442 k) ^ 11) := by ring
            _ ≤ (10 : ℝ) ^ 115 * ((k : ℝ) * (H442 k) ^ 11) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 := by ring
  unfold Erdos787Analytic.Sub406Step403.loss
  calc localCoeff * (K63_278 : ℝ) * (d0 + 2) ^ 10 +
        localCoeff * (d0 + 2) ^ 2 * ((r : ℝ) + 1)
      ≤ (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 +
          (10 : ℝ) ^ 115 * (k : ℝ) * (H442 k) ^ 11 :=
        add_le_add ht1 ht2
    _ = (2 * (10 : ℝ) ^ 115) * ((k : ℝ) * (H442 k) ^ 11) := by ring
    _ ≤ (10 : ℝ) ^ 116 * ((k : ℝ) * (H442 k) ^ 11) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11 := by ring

/-- Monomial absorption: `k²·H^12 ≤ 32·k^10·H^7` for `k ≥ 1`,
via `H ≤ 2k` (Sub481 `H442_le_two_mul`: `H^5 ≤ 32k^5`). -/
theorem mono_k2H12_le496 {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * (H442 k) ^ 12 ≤ 32 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk1R]
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hHle : H442 k ≤ 2 * (k : ℝ) := H442_le_two_mul hk
  have hH5 : (H442 k) ^ 5 ≤ 32 * (k : ℝ) ^ 5 := by
    calc (H442 k) ^ 5 ≤ (2 * (k : ℝ)) ^ 5 :=
          pow_le_pow_left₀ hHnn hHle 5
      _ = 32 * (k : ℝ) ^ 5 := by rw [mul_pow]; norm_num
  calc (k : ℝ) ^ 2 * (H442 k) ^ 12
      = ((k : ℝ) ^ 2 * (H442 k) ^ 5) * (H442 k) ^ 7 := by ring
    _ ≤ ((k : ℝ) ^ 2 * (32 * (k : ℝ) ^ 5)) * (H442 k) ^ 7 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH5 (pow_nonneg hkposR.le 2))
          (pow_nonneg hHnn 7)
    _ = 32 * ((k : ℝ) ^ 7 * (H442 k) ^ 7) := by ring
    _ ≤ 32 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_right₀ hk1R (by norm_num)) le_rfl
            (pow_nonneg hHnn 7) (pow_nonneg hkposR.le 10))
          (by norm_num)
    _ = 32 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring

/-- Total KM loss: `steps × per-step loss ≤ 10^125·k^10·H^7`
at the proved step bound `320000·k·H`. -/
theorem sum_loss_le496 {k n0 : ℕ} {costseq : ℕ → ℝ} (hk : 2 ≤ k)
    (hn0 : (n0 : ℝ) ≤ 320000 * (k : ℝ) * H442 k)
    (hcostbound : ∀ s, s < n0 → costseq s ≤
      (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11) :
    (∑ i ∈ Finset.range n0, costseq i) ≤
      (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hk1 : 1 ≤ k := by omega
  have hLnn : (0 : ℝ) ≤ (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11 :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 116)
      (Nat.cast_nonneg _)) (pow_nonneg (H442_pos k).le 11)
  calc (∑ i ∈ Finset.range n0, costseq i)
      ≤ ∑ _i ∈ Finset.range n0,
          (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11 :=
        Finset.sum_le_sum fun i hi =>
          hcostbound i (Finset.mem_range.mp hi)
    _ = (n0 : ℝ) * ((10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (320000 * (k : ℝ) * H442 k) *
          ((10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11) :=
        mul_le_mul_of_nonneg_right hn0 hLnn
    _ = (320000 * (10 : ℝ) ^ 116) * ((k : ℝ) ^ 2 * (H442 k) ^ 12) := by ring
    _ ≤ (320000 * (10 : ℝ) ^ 116) *
          (32 * (k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_left (mono_k2H12_le496 hk1) (by positivity)
    _ = ((320000 * (10 : ℝ) ^ 116) * 32) *
          ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by ring
    _ ≤ (10 : ℝ) ^ 125 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_right (by norm_num) (KHpow_nonneg496 k 10 7)
    _ = (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by ring

/-- `2^{-loss}` size factor dominates the exp factor:
`exp(-loss) ≤ 2^{-loss}` (rpow) since `log 2 ≤ 1` and
`loss ≥ 0` — the bridge from Sub406 size form to the
`iter_exp442` cost form. -/
theorem exp_neg_loss_le496 {d0 : ℝ} (hd0 : 0 ≤ d0) (r : ℕ) :
    Real.exp (-(Erdos787Analytic.Sub406Step403.loss d0 r)) ≤
      (2 : ℝ) ^ (-(Erdos787Analytic.Sub406Step403.loss d0 r)) := by
  have hx : (0 : ℝ) ≤ Erdos787Analytic.Sub406Step403.loss d0 r :=
    Erdos787Analytic.Sub406Step403.loss_nonneg hd0 r
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one442
  rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num)]
  apply Real.exp_le_exp.mpr
  have hmul : Erdos787Analytic.Sub406Step403.loss d0 r * Real.log 2 ≤
      Erdos787Analytic.Sub406Step403.loss d0 r * 1 :=
    mul_le_mul_of_nonneg_left hlog2 hx
  simp only [mul_one] at hmul
  linarith [hmul]

/-! ## §5. Bohr-model cross-checks (Sub450 depth/rank, Sub474 /2) -/

/-- Sub450 depth bound, cited: the A.5 depth
`r = depth448 (ε√(α₁α₂)/64)` satisfies `r ≤ 11000·H`
(`r` is a convolution depth, not `|Γ|`). -/
theorem depth_le_11000H_cited496 {k : ℕ} {ε α1 α2 : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hα1pos : 0 < α1) (hα2pos : 0 < α2)
    (hα1le : α1 ≤ 1) (hα2le : α2 ≤ 1)
    (hα1exp : Real.exp (-(5000 * H442 k)) ≤ α1)
    (hα2exp : Real.exp (-(5000 * H442 k)) ≤ α2) :
    ((Sub450RankStep.depth448 (Sub450RankStep.nu448 ε α1 α2) : ℕ) : ℝ) ≤
      11000 * H442 k :=
  Sub450RankStep.depth448_nu_le448 hk hε hε1 hεinv hα1pos hα2pos
    hα1le hα2le hα1exp hα2exp

/-- Sub450 discharged `RankStep442`, cited: the A.5 sample-size
budget satisfies `RankStep442` with the explicit
`Crank = 24000000·70000·11000²·9216 + 2` (= Sub454 `Crank452`). -/
theorem rankstep442_cited496 {k : ℕ} {p : ℕ} {ε : ℝ} {r : ℕ}
    (hk : 2 ≤ k) (hp : 1 ≤ p) (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ))
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hp_le : (p : ℝ) ≤ 70000 * (k : ℝ) * H442 k)
    (hr_le : (r : ℝ) ≤ 11000 * H442 k) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      RankStep442 (24000000 * 70000 * 11000 ^ 2 * 9216 + 2) k (m : ℝ) ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  Sub450RankStep.rankstep448442 hk hp hε hr hεinv hp_le hr_le

/-- Sub474 corrected volume step, cited: `VolStep471` is proved
unconditionally (`/2` shrink for active `χ`; `/10` is false). -/
theorem volStep471_cited496 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    Erdos787Analytic.Sub474Vol.VolStep471 (G := G) :=
  Erdos787Analytic.Sub474Vol.volStep471_proved

/-- Bohr-model total rank at KM step count: if each
`Δrank ≤ Crank452·k^5·H^2` (`RankStep442`, discharged above)
and steps `≤ 320000·k·H`, then
`ΣΔrank ≤ C1_496·k^10·H^7` (`Crank452 ≤ 10^25`). -/
theorem bohr_rank_total_le496 {k n0 : ℕ} {Δrank : ℕ → ℝ} (hk : 2 ≤ k)
    (hn0 : (n0 : ℝ) ≤ 320000 * (k : ℝ) * H442 k)
    (hΔ : ∀ s, Δrank s ≤ Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) :
    (∑ i ∈ Finset.range n0, Δrank i) ≤
      C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk1R]
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  have hCranknn : (0 : ℝ) ≤ Crank452 := by unfold Crank452; positivity
  have hCrank25 : Crank452 ≤ (10 : ℝ) ^ 25 := by
    unfold Crank452; norm_num
  have hper : Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2 ≤
      (10 : ℝ) ^ 25 * (k : ℝ) ^ 5 * (H442 k) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCrank25 (pow_nonneg hkposR.le 5))
      (pow_nonneg hHnn 2)
  have hmono : (k : ℝ) ^ 6 * (H442 k) ^ 3 ≤
      (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul (pow_le_pow_right₀ hk1R (by norm_num))
      (pow_le_pow_right₀ hH1 (by norm_num)) (pow_nonneg hHnn 3)
      (pow_nonneg hkposR.le 10)
  calc (∑ i ∈ Finset.range n0, Δrank i)
      ≤ ∑ _i ∈ Finset.range n0, Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2 :=
        Finset.sum_le_sum fun i _ => hΔ i
    _ = (n0 : ℝ) * (Crank452 * (k : ℝ) ^ 5 * (H442 k) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (320000 * (k : ℝ) * H442 k) *
          ((10 : ℝ) ^ 25 * (k : ℝ) ^ 5 * (H442 k) ^ 2) :=
        mul_le_mul hn0 hper
          (mul_nonneg (mul_nonneg hCranknn (pow_nonneg hkposR.le 5))
            (pow_nonneg hHnn 2))
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (H442_pos k).le)
    _ = (320000 * (10 : ℝ) ^ 25) * ((k : ℝ) ^ 6 * (H442 k) ^ 3) := by ring
    _ ≤ (320000 * (10 : ℝ) ^ 25) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ ((10 : ℝ) ^ 130) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_right (by norm_num) (KHpow_nonneg496 k 10 7)
    _ = C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
        unfold C1_496; ring

/-- Halving log-cost cross-check: at KM step count, the
Sub474 `/2` shrink contributes `steps·log 2 ≤ C1·k^10·H^7`. -/
theorem halving_log_cost_le496 {k n0 : ℕ} (hk : 1 ≤ k)
    (hn0 : (n0 : ℝ) ≤ 320000 * (k : ℝ) * H442 k) :
    (n0 : ℝ) * Real.log 2 ≤ C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ 10 := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk1R (by norm_num)
  have hHpow : H442 k ≤ (H442 k) ^ 7 := by
    calc H442 k = (H442 k) ^ 1 := (pow_one _).symm
      _ ≤ (H442 k) ^ 7 := pow_le_pow_right₀ hH1 (by norm_num)
  have hmono : (k : ℝ) * H442 k ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    mul_le_mul hkpow hHpow (H442_pos k).le (pow_nonneg (Nat.cast_nonneg _) 10)
  calc (n0 : ℝ) * Real.log 2 ≤ (n0 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left log_two_le_one442 (Nat.cast_nonneg n0)
    _ = (n0 : ℝ) := mul_one _
    _ ≤ 320000 * (k : ℝ) * H442 k := hn0
    _ = 320000 * ((k : ℝ) * H442 k) := by ring
    _ ≤ 320000 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ ≤ ((10 : ℝ) ^ 130) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
        mul_le_mul_of_nonneg_right (by norm_num) (KHpow_nonneg496 k 10 7)
    _ = C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
        unfold C1_496; ring

/-! ## §6. Volume closing and the main ledger -/

/-- Volume closing: initial floor `Nα·exp(-20000·H²)`
(Sub447 `C442vol = 20000`) plus summed KM loss
`≤ 10^125·k^10·H^7` gives `Vol438 C1_496` at the terminal
size, via Sub447 `iter_exp442`. -/
theorem vol438_of_sum_le496 {k N n0 m : ℕ} [NeZero N] {α : ℝ}
    {msize costseq : ℕ → ℝ} (hk : 1 ≤ k) (hαpos : 0 < α)
    (hInit : (N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2)) ≤ msize 0)
    (hstep : ∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1))
    (hcostnn : ∀ n, 0 ≤ costseq n)
    (hsum : (∑ i ∈ Finset.range n0, costseq i) ≤
      (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7)
    (hmsize : msize n0 = (m : ℝ)) :
    Vol438 C1_496 α k N m := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk1R]
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hKHnn : (0 : ℝ) ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 := by positivity
  have hH2le : (H442 k) ^ 2 ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    calc (H442 k) ^ 2 ≤ (H442 k) ^ 7 :=
          pow_le_pow_right₀ hH1 (by norm_num)
      _ ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
          le_mul_of_one_le_left (pow_nonneg hHnn 7) (one_le_pow₀ hk1R)
  have hE : 20000 * (H442 k) ^ 2 +
        (∑ i ∈ Finset.range n0, costseq i) ≤
      C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    have hinitE : 20000 * (H442 k) ^ 2 ≤
        20000 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
      mul_le_mul_of_nonneg_left hH2le (by norm_num)
    calc 20000 * (H442 k) ^ 2 + (∑ i ∈ Finset.range n0, costseq i)
        ≤ 20000 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) +
            (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
          add_le_add hinitE hsum
      _ = ((20000 : ℝ) + (10 : ℝ) ^ 125) *
            ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by ring
      _ ≤ ((10 : ℝ) ^ 130) * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_right (by norm_num) hKHnn
      _ = C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
          unfold C1_496; ring
  have hiter : msize 0 *
        Real.exp (-(∑ i ∈ Finset.range n0, costseq i)) ≤ msize n0 :=
    iter_exp442 hcostnn hstep rfl n0
  have hmsize0nn : (0 : ℝ) ≤ msize 0 :=
    le_trans (by positivity : (0 : ℝ) ≤
      (N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2))) hInit
  show (N : ℝ) * α *
      Real.exp (-(C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) ≤ (m : ℝ)
  calc (N : ℝ) * α *
        Real.exp (-(C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7))
      ≤ (N : ℝ) * α *
          Real.exp (-(20000 * (H442 k) ^ 2 +
            (∑ i ∈ Finset.range n0, costseq i))) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg hE))
          (mul_nonneg hNnn hαpos.le)
    _ = ((N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2))) *
          Real.exp (-(∑ i ∈ Finset.range n0, costseq i)) := by
        rw [show -(20000 * (H442 k) ^ 2 +
              (∑ i ∈ Finset.range n0, costseq i)) =
            -(20000 * (H442 k) ^ 2) +
              -(∑ i ∈ Finset.range n0, costseq i) by ring,
          Real.exp_add]
        ring
    _ ≤ msize 0 * Real.exp (-(∑ i ∈ Finset.range n0, costseq i)) :=
        mul_le_mul_of_nonneg_right hInit (Real.exp_pos _).le
    _ ≤ msize n0 := hiter
    _ = (m : ℝ) := hmsize

/-- **Main theorem (`ledger496`).**  Modulo `GainKM496`
(`1+1/32` coordinate gain on any failure) and the stated
finite iterator package (sequences with product gains on
failure, KM rank increments `≤ K63·(d0+2)^8` with
`d0 ≤ 8000H`, exp-form size steps at cost
`loss d0 (rankseq s)`, initial size floor), for every
`k ≥ 9216`:

* steps `n0 ≤ 320000·k·H442 k`;
* total KM loss `Σ loss ≤ C1_496·k^10·H442 k^7` with the
  explicit `C1_496 = 10^130`;
* terminal size satisfies `Vol438 C1_496` (Sub440);
* `Gain438 k 288` holds (conversion, Sub440 shape).

Here `H442 k = log(2k)+1`, so the volume exponent is
`C1_496·k^10·(log(2k)+1)^7` verbatim. -/
theorem ledger496 {k : ℕ} (hk : k0_496 ≤ k)
    {RowFail C2Fail G2kFail : (Fin k → ℝ) → Prop}
    (hGain : GainKM496 k RowFail C2Fail G2kFail)
    {γseq : ℕ → Fin k → ℝ} {rankseq : ℕ → ℕ}
    {msize : ℕ → ℝ} {d0 α : ℝ} {N n0 m : ℕ} [NeZero N]
    (hαpos : 0 < α)
    (hγpos : ∀ n j, 0 < γseq n j) (hγle1 : ∀ n j, γseq n j ≤ 1)
    (hγ0 : ∀ j, Real.exp (-(5000 * H442 k)) ≤ γseq 0 j)
    (hmono : ∀ s j, γseq s j ≤ γseq (s + 1) j)
    (hfail : ∀ s, s < n0 →
      RowFail (γseq s) ∨ C2Fail (γseq s) ∨ G2kFail (γseq s))
    (hd0 : 0 ≤ d0) (hd0le : d0 ≤ 8000 * H442 k)
    (hrank0 : ((rankseq 0 : ℕ) : ℝ) ≤ 100 * H442 k)
    (hrankstep : ∀ s, ((rankseq (s + 1) : ℕ) : ℝ) ≤
      ((rankseq s : ℕ) : ℝ) + (K63_278 : ℝ) * (d0 + 2) ^ 8)
    (hInit : (N : ℝ) * α * Real.exp (-(20000 * (H442 k) ^ 2)) ≤ msize 0)
    (hsize : ∀ s, Real.exp
        (-(Erdos787Analytic.Sub406Step403.loss d0 (rankseq s))) *
        msize s ≤ msize (s + 1))
    (hmsize : msize n0 = (m : ℝ)) :
    (n0 : ℝ) ≤ 320000 * (k : ℝ) * H442 k ∧
      (∑ i ∈ Finset.range n0,
        Erdos787Analytic.Sub406Step403.loss d0 (rankseq i)) ≤
        C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 ∧
      Vol438 C1_496 α k N m ∧
      Gain438 k 288 RowFail C2Fail G2kFail := by
  have hk9216 : 9216 ≤ k := hk
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkposR : (0 : ℝ) < (k : ℝ) := by linarith [hk1R]
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hXnn : (0 : ℝ) ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 := by positivity
  -- Product gains and step count.
  have hprodstep : ∀ s, s < n0 →
      (∏ j, γseq s j) * (1 + (1 : ℝ) / 32) ≤ ∏ j, γseq (s + 1) j :=
    fun s hs => gainKM496_prod_gain496 hGain (hγpos s) (hγle1 (s + 1))
      (hmono s) (hfail s hs)
  have hsteps : (n0 : ℝ) ≤ 320000 * (k : ℝ) * H442 k :=
    steps_le_320000496 hγpos hγle1 hγ0 hprodstep
  -- Rank bound over the run.
  have hΔle : (K63_278 : ℝ) * (d0 + 2) ^ 8 ≤
      (10 : ℝ) ^ 59 * (H442 k) ^ 8 :=
    rankInc_le496 hk1 hd0 hd0le
  have hΔnn : (0 : ℝ) ≤ (K63_278 : ℝ) * (d0 + 2) ^ 8 := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact pow_nonneg (by linarith [hd0]) 8
  have hrankle : ∀ s, ((rankseq s : ℕ) : ℝ) ≤
      100 * H442 k + (s : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) :=
    rank_le_of_step496 hrank0 hrankstep
  have hrankbound : ∀ s, s ≤ n0 →
      ((rankseq s : ℕ) : ℝ) ≤ (10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9 := by
    intro s hs
    have hsR : (s : ℝ) ≤ 320000 * (k : ℝ) * H442 k :=
      le_trans (by exact_mod_cast hs) hsteps
    have ha : 100 * H442 k ≤ (10 : ℝ) ^ 67 * (k : ℝ) * (H442 k) ^ 9 := by
      have hHleKH : H442 k ≤ (k : ℝ) * (H442 k) ^ 9 := by
        calc H442 k ≤ (H442 k) ^ 9 :=
              by simpa using pow_le_pow_right₀ hH1 (show 1 ≤ 9 by norm_num)
          _ ≤ (k : ℝ) * (H442 k) ^ 9 :=
              le_mul_of_one_le_left (pow_nonneg (H442_pos k).le 9) hk1R
      calc 100 * H442 k ≤ (10 : ℝ) ^ 67 * H442 k :=
            mul_le_mul_of_nonneg_right (by norm_num) (H442_pos k).le
        _ ≤ (10 : ℝ) ^ 67 * ((k : ℝ) * (H442 k) ^ 9) :=
            mul_le_mul_of_nonneg_left hHleKH (by norm_num)
        _ = (10 : ℝ) ^ 67 * (k : ℝ) * (H442 k) ^ 9 := by ring
    have hb : (s : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) ≤
        (10 : ℝ) ^ 67 * (k : ℝ) * (H442 k) ^ 9 := by
      calc (s : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8)
          ≤ (320000 * (k : ℝ) * H442 k) *
              ((10 : ℝ) ^ 59 * (H442 k) ^ 8) :=
            mul_le_mul hsR hΔle hΔnn (by positivity)
        _ = (320000 * (10 : ℝ) ^ 59) * ((k : ℝ) * (H442 k) ^ 9) := by ring
        _ ≤ (10 : ℝ) ^ 67 * ((k : ℝ) * (H442 k) ^ 9) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (10 : ℝ) ^ 67 * (k : ℝ) * (H442 k) ^ 9 := by ring
    calc ((rankseq s : ℕ) : ℝ)
        ≤ 100 * H442 k + (s : ℝ) * ((K63_278 : ℝ) * (d0 + 2) ^ 8) :=
          hrankle s
      _ ≤ (10 : ℝ) ^ 67 * (k : ℝ) * (H442 k) ^ 9 +
            (10 : ℝ) ^ 67 * (k : ℝ) * (H442 k) ^ 9 :=
          add_le_add ha hb
      _ = (2 * (10 : ℝ) ^ 67) * ((k : ℝ) * (H442 k) ^ 9) := by ring
      _ ≤ (10 : ℝ) ^ 68 * ((k : ℝ) * (H442 k) ^ 9) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 : ℝ) ^ 68 * (k : ℝ) * (H442 k) ^ 9 := by ring
  -- Per-step and total loss.
  have hlossstep : ∀ s, s < n0 →
      Erdos787Analytic.Sub406Step403.loss d0 (rankseq s) ≤
        (10 : ℝ) ^ 116 * (k : ℝ) * (H442 k) ^ 11 :=
    fun s hs => loss_le496 hk1 hd0 hd0le
      (hrankbound s (Nat.le_of_lt hs))
  have hsum125 : (∑ i ∈ Finset.range n0,
        Erdos787Analytic.Sub406Step403.loss d0 (rankseq i)) ≤
      (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
    sum_loss_le496 hk2 hsteps hlossstep
  have hsumC1 : (∑ i ∈ Finset.range n0,
        Erdos787Analytic.Sub406Step403.loss d0 (rankseq i)) ≤
      C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    refine le_trans hsum125 ?_
    calc (10 : ℝ) ^ 125 * (k : ℝ) ^ 10 * (H442 k) ^ 7
        = (10 : ℝ) ^ 125 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) := by ring
      _ ≤ (10 : ℝ) ^ 130 * ((k : ℝ) ^ 10 * (H442 k) ^ 7) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by norm_num)) hXnn
      _ = C1_496 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
          unfold C1_496; ring
  -- Volume at the terminal size.
  have hcostnn : ∀ s, (0 : ℝ) ≤
      Erdos787Analytic.Sub406Step403.loss d0 (rankseq s) :=
    fun s => Erdos787Analytic.Sub406Step403.loss_nonneg hd0 (rankseq s)
  have hVol : Vol438 C1_496 α k N m :=
    vol438_of_sum_le496 hk1 hαpos hInit hsize hcostnn hsum125 hmsize
  exact ⟨hsteps, hsumC1, hVol,
    gainKM496_to_gain438_288 hk9216 hGain⟩

/-! ## §7. Config assembly modulo terminal package; endpoint -/

/-- Config at `C438Of C1_496 = C1_496 + 20000`, modulo the
Sub440 `config438_of_gains` terminal-step package (`hStep`
verbatim shape, with `Vol438 C1_496` supplied by
`ledger496` above when run on the iterator sequences).
Stated for all `k ≥ 2`; in particular for `k ≥ k0_496`. -/
theorem exists_config496_of_terminalPkg
    (hStep : ∀ {k : ℕ}, 2 ≤ k →
      ∀ (N : ℕ) [NeZero N] (S : Finset (ZMod N)),
        (1 / (17 * (Sub69MdblBound.Dd k) ^ 4)) * (N : ℝ) ≤ (S.card : ℝ) →
        oneThirteenthThreshold (C438Of C1_496) k ≤ (N : ℝ) →
        ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (α : ℝ) (m : ℕ),
          0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧
          (∀ i, X' i ⊆ S) ∧
          (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
          1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧
          Vol438 C1_496 α k N m ∧
          1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α ∧ α ≤ 1 ∧
          (∀ j, α ^ 2 / 2 ≤ γ j)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0,
      Sub437Scaled435.Config C k := by
  refine ⟨C438Of C1_496, ?_, 2, fun k hk =>
    config438_of_gains hk C1_496_nonneg (hStep hk)⟩
  unfold C438Of
  have h := C1_496_pos
  linarith [h]

/-- Endpoint wrapper: Sub437 `endpoint` (arbitrary fixed `C`)
applied to the `∃ C` config statement above. -/
theorem endpoint496_of_config496
    (hconfig : ∃ C : ℝ, 0 < C ∧ ∃ k0, ∀ k ≥ k0,
      Sub437Scaled435.Config C k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13 : ℝ)) ≤
        ((Sub205Gdef.g787 n : ℕ) : ℝ) ∧
      c * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13 : ℝ)) ≤
        ((Sub205Gdef.g787Real n : ℕ) : ℝ) :=
  Sub437Scaled435.endpoint hconfig

#print axioms gainKM496_to_gain438_288
#print axioms steps_le_320000496
#print axioms loss_le496
#print axioms vol438_of_sum_le496
#print axioms ledger496
#print axioms exists_config496_of_terminalPkg
#print axioms endpoint496_of_config496

end
end Erdos787Analytic.Sub553Ledger
