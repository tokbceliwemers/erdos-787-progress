import Erdos787Analytic.Sub196InitCases
import Erdos787Analytic.Sub192WeakDenom

/-!
# Sub242: attempted discharge of `InitFirstOrWeak196` — sign/threshold audit,
# trace-weak transfer, and the exact remaining terminal hypothesis

Scratch only: `C:\Temp\opencode\sub242_initfirst.lean`. Built against in-tree
oleans (Sub186/Sub190/Sub192/Sub196/Sub209 exist in-tree); no in-tree file
edited. Verify with `lake env lean C:\Temp\opencode\sub242_initfirst.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## Verdict: the proposed unconditional discharge is NOT proved here,
because two load-bearing claims in the proposed strategy are false as stated.
Both are pinned down by proved lemmas below (§1). Everything downstream of the
strategy that *is* valid is proved (§2–§4), and the genuinely remaining case is
isolated as the explicit hypothesis `TraceAlt242` (§5), conditional on which
hp1 is proved unconditionally (`hp1_prime169_of_traceAlt242`, no
`InitFirstOrWeak196`, no `KMInput230`).

### §1. Audit of the proposed strategy (proved counter-lemmas)

* **Alt1b bracket direction is reversed.**  In `hstep161_discharge`
  (Sub161), Alt1b is the case `75α_T < 64α₀` (α₀ = |T0|/p the *original*
  density, α_T = |T|/p the current trace density).  The corrected bracket is
  `b(α_T) = 107α_T/256 − α₀/4`.  Then
  `b(α_T) ≥ α_T/8 ↔ 64α₀ ≤ 75α_T` (the Alt1**a** condition), and in Alt1b
  `b(α_T) < α_T/8` (`bracket_lt_eighth_of_alt1b242`).  Moreover
  `b(α_T) ≤ 0 ↔ 107α_T ≤ 64α₀` (`bracket_le_zero_of242`), which is compatible
  with Alt1b (α_T can be as low as `α₀·exp(−D)`, `D ≤ Loss161 ℓ`, along
  traces).  So Alt1b gives **no** `P40 ≥ |M||T|²α_T/8` bound and no weak bound;
  the proposed "`α/8` at any step" step is invalid.  Alt1a (`64α₀ ≤ 75α_T`)
  ⇒ first form is the only Alt1 case that stops quadratically
  (`first_of_alt1a_trace242`, §4; Sub196 `first_of_alt1a196` at init).
* **Fuel threshold is `α₀|M| ≥ 4`, not `α_T|M| ≥ 4`.**  Sub168's
  `corollary162'` / `terminal_at_fuel162` threshold is at the *original*
  density: `4 ≤ (|T0|/p)·|M|` (wrapped as `fuel_threshold_alpha0_242`).
  Sub186's `alt1_of_threshold186` (hence weak-at-trace) needs threshold at
  the *trace* density `4 ≤ α_T|M|`.  Along traces `α_T = |T|/p` only
  decreases (`T' ⊆ T`), and the floor invariant gives only
  `α_T ≥ α₀·exp(−D)`, `D ≤ Loss161 ℓ ≈ 2.1·10⁶(ℓ+1)⁴`; hence
  `α₀|M| ≥ 4` does **not** imply `α_T|M| ≥ 4`, and weak-at-`T_N` via Sub186
  at fuel exhaustion is unjustified.  (At fuel exhaustion `|Γ|` is large, but
  `exp(−D)` dominates `2^{|Γ|}` in the available invariants.)
* **Alt1a can fail at every step.**  Since `α_T ≤ α_init ≤ α₀` along the
  whole iteration, if `α_init < (64/75)α₀` (generic when `|Γ₀| ≥ 1`, as
  `α_init = β_init|B_init|/p` with `|B_init|/p` small) then Alt1a never
  fires; iteration162 terminates in its second (linear) form via dense /
  Alt1-small / fuel cases.  Those three terminal shapes are exactly the
  cases the proposed strategy needed weak-at-trace for, and no argument
  above (Sub186/Sub196 threshold, main-over-M, diagonal) supplies it in
  the subthreshold regime `α_T|M| < 4` (Sub196 §3: main-minus-tail is
  negative below `256/107`; half characters defeat uniformity at α_T).

### §2. Budget for a trace denominator via `|Γ| ≤ |Γ₀| + s` (proved)

The strategy's `log Dalt(|Γ_N|) ≤ 75ℓ(T_N)²` route blows up budget
(`ℓ(T_N)` is only `≤ ℓ₀ + Loss161 ℓ₀`), but it is also unnecessary: along
`iteration162` each step inserts one character, so
`|Γ| ≤ |Γ₀| + s ≤ 8ℓ + 1000(ℓ+1)² ≤ 4016ℓ²`.  Hence, with `ℓ' = 502ℓ² ≥ 1`
and Sub196's `log_Dalt196_le`,
`log Dalt196(|Γ|) ≤ 75·(502ℓ²)² = 18900300·ℓ⁴`, and
`2·Loss161 ℓ + (ℓ + 2s) + log Dalt196(|Γ|) ≤ 86108301·ℓ⁴ ≤ 363k`
(`budget_trace242` + `log_Dalt196_le_trace242`, via `budget149_ineq` exactly
as in Sub192; coefficient `86108301 ≤ 1.4·10⁹` with wide slack).  So **if**
weak-at-trace with denominator `Dalt196(|Γ|)` holds at a terminal trace,
its transfer to the hp1 target `|T0|²/(8·exp(363kf)) ≤ P40 T0` closes with
room — this is `hp1_of_trace_weak242` (§3).  Note the transfer target is the
hp1 conclusion (which has the kf budget), not weak-at-init (which has no kf
and does not follow from trace weak in general).

### §3. Trace-weak ⇒ hp1 (proved)

`hp1_of_trace_weak242`: given a trace `Tr ⊆ T0` with floor
`|T0|exp(−D) ≤ |Tr|`, `D ≤ Loss161 ℓ`, β-floor
`exp(−(ℓ+2s)) ≤ |Tr|/|B|`, `(s:ℝ) ≤ 1000(ℓ+1)²`, `(Γ.card:ℝ) ≤ 8ℓ + s`, and
`(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40 Tr`, the hp1 conclusion at `T0` follows
(SUB192-style cross-multiplication; the `log(Dalt/8)` slot is absorbed by
§2's budget instead of `75ℓ²`).

### §4. Terminal cases that do give trace weak / first form (proved)

* `first_of_alt1a_trace242`: corrected Alt1 at a trace with
  `64α₀ ≤ 75α_T` ⇒ iteration162 first form at `T0`
  (`eight_le_of_corrected161` + `alt1_stop161`, `3D + ℓ ≤ E162 ℓ` from
  `D ≤ Loss161 ℓ`).
* `weak_of_threshold_trace242`: at any aligned trace (dev ≤ 1/8, from
  `Inv161`) with `4 ≤ α_T|M|`, dissociativity, `Tr ⊆ B`, and the Bohr lower
  bound `((rho0160 Γ)/10)^{|Γ|}·p ≤ |B|`, weak-at-trace with
  `Dalt196(|Γ|)` holds (Sub196 `alt1_of_threshold196` +
  `weak_of_alt1_196`).  At init (`B = B_init`) the Bohr bound is
  `bohr_init_card_ge196`; at general traces it is an extra hypothesis (the
  trace `B` is a successive filter of `B_init`, not `bohrSet Γ (rho0160 Γ)`).
* Diagonal case and first-form case of hp1 are unchanged (Sub196/Sub192).

### §5. The exact remaining hypothesis and conditional hp1 (proved modulo it)

`TraceAlt242` (§5 def): at every init160 component tuple, **either** the
iteration162 first form at `T0`, **or** there is a trace
`(Γ, B, Tr, s, D)` with `Inv161 Γ0 Γ B`, `Tr ⊆ B ∩ T0` nonempty,
`Γ.card = Γ0.card + s`, `(s:ℝ) ≤ 1000(ℓ+1)²`, floor `|T0|exp(−D) ≤ |Tr|`,
`D ≤ Loss161 ℓ`, β-floor `exp(−(ℓ+2s)) ≤ |Tr|/|B|`, and weak-at-trace
`(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40 Tr`.
`hp1_prime169_of_traceAlt242`: `TraceAlt242` ⇒ hp1 prime conclusion
(`|T|²/(8·exp(363kf)) ≤ P40 T` under `2^88 ≤ kf`, `2 ≤ kf`, `|T|/p ≤ 1/2`,
`1/(34·(Mdbl kf)⁴) ≤ |T|/p`), with **no** `InitFirstOrWeak196` and **no**
`KMInput230`.  Proof: diagonal case; else `init160` package +
`TraceAlt242` at that package; first form via `hp1_first_363k_166` +
`budget162`; trace weak via §3.

**Not proved:** `TraceAlt242` itself in the dense / Alt1-small (`b ≤ 0`
possible) / fuel-exhaustion-with-`α_T|M| < 4` terminal shapes (§1).  In
particular `InitFirstOrWeak196` is **not** discharged here, and
`hp1_prime169_unconditional242` (no extra hypothesis) is **not** claimed:
the two proposed mechanisms for the remaining shapes are invalid by §1.
What downstream consumers (Sub209 `hp1_prod209`, Sub215, Sub219-chain)
need from this file is: replace their `InitFirstOrWeak196` hypothesis by
`TraceAlt242` and apply `hp1_prime169_of_traceAlt242` (§3 transfer) — but
`TraceAlt242` must still be established (it is weaker than
`InitFirstOrWeak196` in the hp1 regime, since trace weak + §2 budget gives
hp1 directly, whereas weak-at-init ⇏ trace weak), or KM (`KMInput230`,
Sub229/Sub230) must be formalized.  No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases

namespace Erdos787Analytic.Sub242InitFirst

/-! ## §1. Bracket audit: Alt1b direction and positivity threshold -/

/-- **Alt1b bracket is `< α_T/8`, not `≥`.**  If `75α_T < 64α₀` then
`107α_T/256 − α₀/4 < α_T/8`.  (The `≥ α_T/8` direction is exactly Alt1a.) -/
theorem bracket_lt_eighth_of_alt1b242 {a0 a : ℝ} (h : 75 * a < 64 * a0) :
    107 * a / 256 - a0 / 4 < a / 8 := by linarith

/-- **Bracket nonpositivity threshold.**  `107α_T/256 − α₀/4 ≤ 0` iff
`107α_T ≤ 64α₀`, i.e. iff `α_T ≤ (64/107)α₀ ≈ 0.598α₀`.  This range meets
Alt1b (`75α_T < 64α₀`), so corrected Alt1 can be vacuous in Alt1b. -/
theorem bracket_le_zero_iff242 {a0 a : ℝ} :
    107 * a / 256 - a0 / 4 ≤ 0 ↔ 107 * a ≤ 64 * a0 := by
  constructor <;> intro h <;> linarith

/-- **`α_T/8 ≤ bracket` iff Alt1a** (`64α₀ ≤ 75α_T`). -/
theorem eighth_le_bracket_iff242 {a0 a : ℝ} :
    a / 8 ≤ 107 * a / 256 - a0 / 4 ↔ 64 * a0 ≤ 75 * a := by
  constructor <;> intro h <;> linarith

/-- Corrected Alt1 can be vacuous (`≤ 0` RHS factor) in Alt1b: purely
real-number witness that `75a < 64a0` does not imply positive bracket.
E.g. `a0 = 1`, `a = 1/2`: `75/2 < 64` but `107/512 − 1/4 < 0`. -/
theorem alt1b_bracket_can_be_nonpos242 :
    ∃ a0 a : ℝ, 0 < a ∧ a ≤ a0 ∧ 75 * a < 64 * a0 ∧
      107 * a / 256 - a0 / 4 ≤ 0 := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Fuel threshold is at `α₀`, not `α_T`** (Sub168 `corollary162'`
verbatim): at an `Inv161` trace, `4 ≤ α₀|M| ∨ s ≤ 1000(ℓ+1)²` with
`α₀ = |T0|/p` the original density.  Sub186 trace weak needs
`4 ≤ α_T|M|`; `α_T ≤ α₀` along traces, so this does not supply it. -/
theorem fuel_threshold_alpha0_242 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 : Finset (ZMod p)}
    (Γ : Finset (AddChar (ZMod p) ℂ)) (B T : Finset (ZMod p)) (s : ℕ)
    (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hcard : Γ.card = Γ0.card + s)
    (hInv : Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B)
    (hTB : T ⊆ B) (hTT0 : T ⊆ T0) (hTne : T.Nonempty) :
    4 ≤ ((T0.card : ℝ) / (p : ℝ)) * ((signedSpan108 Γ).card : ℝ) ∨
      (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 :=
  Erdos787Analytic.Sub168Iteration162.corollary162' Γ B T s hT0ne hα0le
    hcard hInv hTB hTT0 hTne

/-! ## §2. Trace denominator budget via `|Γ| ≤ 8ℓ + s` -/

/-- **`log Dalt196(|Γ|)` at a trace**: if `1 ≤ ℓ`, `(s:ℝ) ≤ 1000(ℓ+1)²` and
`(d:ℝ) ≤ 8ℓ + s` (the trace shape `|Γ| ≤ |Γ₀| + s`, `|Γ₀| ≤ 8ℓ`), then
`log (Dalt196 d) ≤ 75·(502ℓ²)²`, by Sub196 `log_Dalt196_le` at
`ℓ' = 502ℓ²` (note `8ℓ' = 4016ℓ² ≥ 8ℓ + s`). -/
theorem log_Dalt196_le_trace242 {d : ℕ} {ℓ s : ℝ} (hℓ1 : 1 ≤ ℓ)
    (hsle : s ≤ 1000 * (ℓ + 1) ^ 2) (hd : (d : ℝ) ≤ 8 * ℓ + s) :
    Real.log (Dalt196 d) ≤ 75 * (502 * ℓ ^ 2) ^ 2 := by
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hℓ2ge1 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  have hℓle2 : ℓ ≤ ℓ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hℓ1 hℓnn
    nlinarith [h]
  have hsq4 : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 2 := by
    have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
    nlinarith [h1]
  have hℓ'1 : (1 : ℝ) ≤ 502 * ℓ ^ 2 := by linarith [hℓ2ge1]
  have hdle : (d : ℝ) ≤ 8 * (502 * ℓ ^ 2) := by
    have h1 : 8 * ℓ + s ≤ 8 * ℓ + 1000 * (ℓ + 1) ^ 2 := by linarith [hsle]
    have h2 : 8 * ℓ + 1000 * (ℓ + 1) ^ 2 ≤ 4016 * ℓ ^ 2 := by
      nlinarith [hsq4, hℓle2]
    have h3 : (4016 : ℝ) * ℓ ^ 2 = 8 * (502 * ℓ ^ 2) := by ring
    linarith [hd, h1, h2, h3.le]
  exact log_Dalt196_le hℓ'1 hdle

/-- **Trace budget**: `2·Loss161 ℓ + (ℓ + 2s) + 75·(502ℓ²)² ≤ 363k` for
`ℓ = log(2/α₀)`, `(s:ℝ) ≤ 1000(ℓ+1)²`, under exactly `budget149_ineq`'s
hypotheses.  Coefficient: `2·Loss161 ≤ 67200000·ℓ⁴`,
`ℓ + 2s ≤ 8001·ℓ⁴`, `75·(502ℓ²)² = 18900300·ℓ⁴`; total `86108301·ℓ⁴`,
`86108301 ≤ 1.4·10⁹`, so `budget149_ineq` (Sub192 pattern) applies. -/
theorem budget_trace242 {α0 Mdbl k s : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2)
    (_hs0 : 0 ≤ s) (hsle : s ≤ 1000 * (Real.log (2 / α0) + 1) ^ 2) :
    2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 (Real.log (2 / α0))
      + (Real.log (2 / α0) + 2 * s)
      + 75 * (502 * (Real.log (2 / α0)) ^ 2) ^ 2 ≤ 363 * k := by
  have hℓ1 : (1 : ℝ) ≤ Real.log (2 / α0) :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  set ℓ : ℝ := Real.log (2 / α0) with hℓdef
  have hℓnn : (0 : ℝ) ≤ ℓ := by linarith
  have hpow4 : (ℓ + 1) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ ℓ + 1 by linarith)
      (show ℓ + 1 ≤ 2 * ℓ by linarith [hℓ1]) 4
    have e : (2 * ℓ) ^ 4 = 16 * ℓ ^ 4 := by ring
    rwa [e] at h
  have hsq : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 2 := by
    have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
    nlinarith [h1]
  have hℓ2le4 : ℓ ^ 2 ≤ ℓ ^ 4 :=
    pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
  have hℓle4 : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hLossle : Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
      ≤ 33600000 * ℓ ^ 4 := by
    unfold Erdos787Analytic.Sub161HstepDischarge.Loss161
    nlinarith [hpow4]
  have hsle' : s ≤ 4000 * ℓ ^ 2 := by linarith [hsle, hsq]
  have hsumle : 2 * Erdos787Analytic.Sub161HstepDischarge.Loss161 ℓ
        + (ℓ + 2 * s) + 75 * (502 * ℓ ^ 2) ^ 2
      ≤ 86108301 * ℓ ^ 4 := by
    have h1 : ℓ + 2 * s ≤ 8001 * ℓ ^ 4 := by linarith [hsle', hℓle4, hℓ2le4]
    have h2 : (75 : ℝ) * (502 * ℓ ^ 2) ^ 2 = 18900300 * ℓ ^ 4 := by ring
    linarith [hLossle, h1, h2.le]
  refine le_trans hsumle ?_
  exact Erdos787Analytic.Sub149SectorIteration.budget149_ineq
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)

/-! ## §3. Trace weak ⇒ hp1 conclusion (transfer) -/

/-- **Trace-weak transfer (`hp1_of_trace_weak242`).**  Given a trace
`Tr ⊆ T0`, `Tr ⊆ B` nonempty, with floor `|T0|·exp(−D) ≤ |Tr|` (`D ≤ Loss161 ℓ`),
β-floor `exp(−(ℓ+2s)) ≤ |Tr|/|B|`, `(s:ℝ) ≤ 1000(ℓ+1)²`,
`(Γ.card:ℝ) ≤ 8ℓ + s` (`ℓ = ℓ160 T0`), and weak-at-trace
`(|Tr|²·β_Tr)/Dalt196(|Γ|) ≤ P40 Tr`, then
`|T0|²/(8·exp(363kf)) ≤ P40 T0` under the hp1 scale hypotheses
(`2^88 ≤ kf`, `2 ≤ kf`, `0 < α₀ ≤ 1/2`, `1/(34(Mdbl kf)⁴) ≤ α₀`).
Proof: §2 budget gives `2D + (ℓ+2s) + log(Dalt196(|Γ|)/8) ≤ 363kf`;
cross-multiplication as in Sub192 (`hinner`), with `Tr, D, β`-floor in
place of `T_init, 1000(ℓ+1)², β_init ≥ α₀`, then `P40_mono`. -/
theorem hp1_of_trace_weak242 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    {T0 Tr B : Finset (ZMod p)} {Γ : Finset (AddChar (ZMod p) ℂ)}
    {s : ℕ} {D : ℝ}
    (hT0ne : T0.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hαpos : 0 < (T0.card : ℝ) / (p : ℝ))
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T0.card : ℝ) / (p : ℝ))
    (hα0le : (T0.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hTrT0 : Tr ⊆ T0) (hTrB : Tr ⊆ B) (hTrne : Tr.Nonempty)
    (hΓcard : (Γ.card : ℝ)
      ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + (s : ℝ))
    (hs : (s : ℝ)
      ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2)
    (hfloor : (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ))
    (hDle : D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
    (hβfloor : Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
        + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) / (B.card : ℝ))
    (hweak : ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        / Dalt196 Γ.card ≤ ((P40 Tr : ℕ) : ℝ)) :
    (T0.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hT0posR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hTrposR : (0 : ℝ) < (Tr.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTrne
  have hBne : B.Nonempty := hTrne.mono hTrB
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  set ℓ : ℝ := Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 with hℓdef
  have hℓ1 : (1 : ℝ) ≤ ℓ :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
  have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
    Sub69MdblBound.one_le_Mdbl (by omega)
  have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
      ≤ 250 * Real.log (kf : ℝ) + 700 :=
    Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
  have hDpos : (0 : ℝ) < Dalt196 Γ.card := Dalt196_pos Γ.card
  -- Budget: 2D + (ℓ + 2s) + log(Dalt/8) ≤ 363kf.
  have hlogDalt : Real.log (Dalt196 Γ.card) ≤ 75 * (502 * ℓ ^ 2) ^ 2 :=
    log_Dalt196_le_trace242 hℓ1 hs hΓcard
  have hlogDalt8 : Real.log (Dalt196 Γ.card / 8)
      ≤ 75 * (502 * ℓ ^ 2) ^ 2 := by
    have hle1 : Real.log (Dalt196 Γ.card / 8)
        ≤ Real.log (Dalt196 Γ.card) :=
      Real.log_le_log (div_pos hDpos (by norm_num)) (by linarith [hDpos])
    linarith [hle1, hlogDalt]
  have hℓeq : ℓ = Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) := rfl
  have hbudget : 2 * D + (ℓ + 2 * (s : ℝ))
      + Real.log (Dalt196 Γ.card / 8) ≤ 363 * (kf : ℝ) := by
    have hstrong := budget_trace242 hk88 hk2R hMdbl1 hlogMdbl
      hαpos hαfloor hα0le (Nat.cast_nonneg s) (by rw [← hℓeq]; exact hs)
    rw [← hℓeq] at hstrong
    linarith [hstrong, hlogDalt8, hDle]
  -- Geometric step: |T0|²e^{−2D}·e^{−(ℓ+2s)} ≤ |Tr|²β_Tr.
  have hβnn : (0 : ℝ) ≤ (Tr.card : ℝ) / (B.card : ℝ) :=
    div_nonneg hTrposR.le hBposR.le
  have hTr2 : (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D)) ≤ (Tr.card : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hfloor 2
    have e : Real.exp (-(2 * D)) = (Real.exp (-D)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [e, ← mul_pow]
    exact hsq
  have hgeom : (T0.card : ℝ) ^ 2 * Real.exp (-(2 * D))
        * Real.exp (-(ℓ + 2 * (s : ℝ)))
      ≤ (Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)) :=
    mul_le_mul hTr2 hβfloor (Real.exp_pos _).le (sq_nonneg _)
  -- Cross-multiplied key inequality.
  have hlogle : Real.log (Dalt196 Γ.card / 8)
      ≤ 363 * (kf : ℝ) - (2 * D + (ℓ + 2 * (s : ℝ))) := by linarith [hbudget]
  have hkey : (T0.card : ℝ) ^ 2 * Dalt196 Γ.card
      ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        * (8 * Real.exp (363 * (kf : ℝ))) := by
    have eexp : Real.exp (-(2 * D)) * Real.exp (-(ℓ + 2 * (s : ℝ)))
          * Real.exp (363 * (kf : ℝ))
        = Real.exp (363 * (kf : ℝ) - (2 * D + (ℓ + 2 * (s : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (T0.card : ℝ) ^ 2 * Dalt196 Γ.card
        = (T0.card : ℝ) ^ 2 * (8 * Real.exp (Real.log (Dalt196 Γ.card / 8))) := by
          rw [Real.exp_log (div_pos hDpos (by norm_num))]; ring
      _ ≤ (T0.card : ℝ) ^ 2 * (8
            * Real.exp (363 * (kf : ℝ) - (2 * D + (ℓ + 2 * (s : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlogle)
              (by norm_num)) (sq_nonneg _)
      _ = ((T0.card : ℝ) ^ 2 * Real.exp (-(2 * D))
            * Real.exp (-(ℓ + 2 * (s : ℝ))))
          * (8 * Real.exp (363 * (kf : ℝ))) := by
          rw [← eexp]; ring
      _ ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
          * (8 * Real.exp (363 * (kf : ℝ))) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
  have hPmono : ((P40 Tr : ℕ) : ℝ) ≤ ((P40 T0 : ℕ) : ℝ) := by
    exact_mod_cast P40_mono hTrT0
  refine le_trans ?_ (le_trans hweak hPmono)
  rw [div_le_div_iff₀ (by positivity) hDpos]
  calc (T0.card : ℝ) ^ 2 * Dalt196 Γ.card
      ≤ ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        * (8 * Real.exp (363 * (kf : ℝ))) := hkey
    _ = ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ)))
        * (8 * Real.exp (363 * (kf : ℝ))) := rfl

/-! ## §4. Terminal cases that do close: Alt1a ⇒ first, threshold ⇒ trace weak -/

/-- **Alt1a at a trace ⇒ first form at `T0`** (`first_of_alt1a_trace242`):
corrected Alt1 at `Tr` with `64α₀ ≤ 75α_Tr` converts
(`eight_le_of_corrected161`) and stops (`alt1_stop161` with
`3D + ℓ ≤ E162 ℓ` from `D ≤ Loss161 ℓ`): gives iteration162's first form
`|T0|²exp(−E162 ℓ)/8 ≤ P40 T0`. -/
theorem first_of_alt1a_trace242 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T0 Tr : Finset (ZMod p)} {D : ℝ}
    (hT0ne : T0.Nonempty) (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hsubT : Tr ⊆ T0)
    (hfloor : (T0.card : ℝ)
        * Real.exp (-D) ≤ (Tr.card : ℝ))
    (hDle : D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))
    (haltcorr : ((signedSpan108 Γ).card : ℝ) * (Tr.card : ℝ) ^ 2 *
        (107 * ((Tr.card : ℝ) / (p : ℝ)) / 256 - ((T0.card : ℝ) / (p : ℝ)) / 4)
      ≤ ((P40 Tr : ℕ) : ℝ))
    (h64 : 64 * ((T0.card : ℝ) / (p : ℝ)) ≤ 75 * ((Tr.card : ℝ) / (p : ℝ))) :
    (T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ) := by
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have htposR : (0 : ℝ) < (T0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hT0ne
  have hαpos : (0 : ℝ) < (T0.card : ℝ) / (p : ℝ) := div_pos htposR hpposR
  have hℓ1 : (1 : ℝ) ≤ Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 :=
    Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
      hαpos hα0le
  have hα0eq : ((T0.card : ℝ) / (p : ℝ)) =
      2 * Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by
    have hℓdef : Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 =
        Real.log (2 / ((T0.card : ℝ) / (p : ℝ))) := rfl
    have hexpℓ : Real.exp (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) =
        2 / ((T0.card : ℝ) / (p : ℝ)) := by
      rw [hℓdef]
      exact Real.exp_log (div_pos (by norm_num) hαpos)
    have hhalf : ((T0.card : ℝ) / (p : ℝ)) / 2 =
        Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)) := by
      rw [Real.exp_neg, hexpℓ, inv_div]
    linarith [hhalf]
  have hM1 : (1 : ℝ) ≤ ((signedSpan108 Γ).card : ℝ) := by
    have h0mem : (signedSpan108 Γ).card ≠ 0 :=
      (Finset.card_pos.mpr ⟨0, zero_mem_signedSpan108 Γ⟩).ne'
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0mem
  have h8 : (Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (p : ℝ)) / 8
      ≤ ((P40 Tr : ℕ) : ℝ) :=
    Erdos787Analytic.Sub161HstepDischarge.eight_le_of_corrected161
      hM1 h64 haltcorr
  have hE : 3 * D + Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
      ≤ Erdos787Analytic.Sub168Iteration162.E162
        (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) := by
    rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
    unfold Erdos787Analytic.Sub161HstepDischarge.E161
    have hLnn := Erdos787Analytic.Sub161HstepDischarge.Loss161_nonneg
      (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0)
    linarith [hDle, hLnn, hℓ1]
  exact Erdos787Analytic.Sub161HstepDischarge.alt1_stop161
    hsubT hα0eq hfloor hE h8

/-- **Threshold at a trace ⇒ weak-at-trace** (`weak_of_threshold_trace242`):
aligned trace (dev ≤ 1/8), `Tr ⊆ B` nonempty, dissociated `Γ`, Bohr lower
bound `((rho0160 Γ)/10)^{|Γ|}·p ≤ |B|`, and `4 ≤ α_Tr|M|` give
`(|Tr|²β_Tr)/Dalt196(|Γ|) ≤ P40 Tr` (Sub196 `alt1_of_threshold196` +
`weak_of_alt1_196`).  At init the Bohr bound is
`bohr_init_card_ge196`; at general traces it must be supplied. -/
theorem weak_of_threshold_trace242 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {dev : ℝ} {B Tr : Finset (ZMod p)}
    (hdis : DissociatedSet Γ)
    (hAlign : Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 dev Γ B)
    (hdev0 : 0 ≤ dev) (hdev8 : dev ≤ 1 / 8)
    (hsub : Tr ⊆ B) (hTne : Tr.Nonempty)
    (hBge : (((Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ) / 10)
        ^ Γ.card) * (p : ℝ) ≤ (B.card : ℝ))
    (hthresh : 4 ≤ ((Tr.card : ℝ) / (p : ℝ))
      * ((signedSpan108 Γ).card : ℝ)) :
    ((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
      ≤ ((P40 Tr : ℕ) : ℝ) :=
  weak_of_alt1_196 hdis hTne hsub hBge
    (alt1_of_threshold196 hAlign hdev0 hdev8 hsub hTne hthresh)

/-! ## §5. The isolated remaining hypothesis and conditional hp1 -/

/-- **`TraceAlt242`**: at every init160 component tuple, either the
iteration162 first form at `T0`, or a trace `Tr` as in §3 with weak-at-trace
with denominator `Dalt196(|Γ|)`.  This is the exact terminal-trace statement
that §1 shows is *not* supplied by dense / Alt1-small / fuel cases via
Sub186/Sub196 threshold or main-over-M; it is strictly the remaining input.
(Components (1)–(11)+(5′) as in Sub196 `InitFirstOrWeak196`.) -/
def TraceAlt242 : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p)
      (T0 : Finset (ZMod p)),
    Odd p →
    T0.Nonempty →
    ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2 →
    DissociatedSet Γ0 →
    (∀ γ ∈ Γ0, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) γ‖) →
    (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
      ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) →
    (Γ0.card : ℝ) ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 →
    Erdos787Analytic.Sub160AlignedIteration.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    Erdos787Analytic.Sub159AlignedTrichotomy.AlignInv159 (1 / 8) Γ0
      ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    ((T0.card : ℝ) / (p : ℝ))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (p : ℝ)) ≤ ((T0.card : ℝ) / (p : ℝ)) →
    (T0.card : ℝ)
      * Real.exp (-(1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2))
      ≤ ((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ ((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) ⊆ T0 →
    (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).Nonempty →
    (((T0.card : ℝ) ^ 2 *
        Real.exp (-(Erdos787Analytic.Sub168Iteration162.E162
          (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0))) / 8
      ≤ ((P40 T0 : ℕ) : ℝ)) ∨
    (∃ (Γ : Finset (AddChar (ZMod p) ℂ)) (B Tr : Finset (ZMod p)) (s : ℕ) (D : ℝ),
      Erdos787Analytic.Sub161HstepDischarge.Inv161 Γ0 Γ B ∧
      Tr ⊆ B ∧ Tr ⊆ T0 ∧ Tr.Nonempty ∧
      Γ.card = Γ0.card + s ∧
      (s : ℝ) ≤ 1000 * (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0 + 1) ^ 2 ∧
      (T0.card : ℝ) * Real.exp (-D) ≤ (Tr.card : ℝ) ∧
      D ≤ Erdos787Analytic.Sub161HstepDischarge.Loss161
        (Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0) ∧
      Real.exp (-(Erdos787Analytic.Sub160AlignedIteration.ℓ160 T0
          + 2 * (s : ℝ))) ≤ (Tr.card : ℝ) / (B.card : ℝ) ∧
      (((Tr.card : ℝ) ^ 2 * ((Tr.card : ℝ) / (B.card : ℝ))) / Dalt196 Γ.card
        ≤ ((P40 Tr : ℕ) : ℝ))))

set_option maxHeartbeats 1600000 in
/-- **`hp1_prime169_of_traceAlt242`**: hp1 prime conclusion from
`TraceAlt242` (no `InitFirstOrWeak196`, no `KMInput230`).  Proof: diagonal
case (`hp1_diag_166`); else `init160` package at `T`, apply `TraceAlt242`;
first form via `hp1_first_363k_166` + `budget162`; trace weak via
`hp1_of_trace_weak242` (§3, §2 budget). -/
theorem hp1_prime169_of_traceAlt242 {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hTrace : TraceAlt242) {T : Finset (ZMod p)} (hTne : T.Nonempty)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hα0le : (T.card : ℝ) / (p : ℝ) ≤ 1 / 2)
    (hαfloor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ (T.card : ℝ) / (p : ℝ)) :
    (T.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ ((P40 T : ℕ) : ℝ) := by
  have hpprime : p.Prime := Fact.out
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hTposR : (0 : ℝ) < (T.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hTne
  have hαpos : (0 : ℝ) < (T.card : ℝ) / (p : ℝ) := div_pos hTposR hpposR
  by_cases hdiag : (T.card : ℝ) ≤ 8 * Real.exp (363 * (kf : ℝ))
  · have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T
    have hd := Sub166AssemblyScale.hp1_diag_166
      (K := 8 * Real.exp (363 * (kf : ℝ))) (by positivity) hdiag
    rwa [hcast]
  · push_neg at hdiag
    have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by exact_mod_cast hk2
    have hMdbl1 : (1 : ℝ) ≤ Sub69MdblBound.Mdbl kf :=
      Sub69MdblBound.one_le_Mdbl (by omega)
    have hlogMdbl : Real.log (Sub69MdblBound.Mdbl kf)
        ≤ 250 * Real.log (kf : ℝ) + 700 :=
      Sub166AssemblyScale.log_Mdbl_le_166 kf hk2
    have hcardle : (T.card : ℝ) ≤ (p : ℝ) := by
      have h := Finset.card_le_univ T
      rw [ZMod.card p] at h
      exact_mod_cast h
    have hexpge1 : (1 : ℝ) ≤ Real.exp (363 * (kf : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hTgt8 : (8 : ℝ) < (T.card : ℝ) :=
      lt_of_le_of_lt (by linarith [hexpge1]) hdiag
    have hpgt2 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by linarith) hcardle
    have hpne2 : p ≠ 2 := by
      have h2p : (2 : ℕ) < p := by exact_mod_cast hpgt2
      omega
    have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
    obtain ⟨Γ0, z0, hΓdis, hspec, hmax, hΓ0le, hAlign160, hβinit,
      hαinit, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Erdos787Analytic.Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169
      (p := p) (Γ0 := Γ0) (z0 := z0)
    have hAlign8 := Erdos787Analytic.Sub159AlignedTrichotomy.alignInv_mono_dev159
      (by norm_num : (1 / 42 : ℝ) ≤ 1 / 8) hAlign42
    have hEbudget := Erdos787Analytic.Sub168Iteration162.budget162
      hk88 hk2R hMdbl1 hlogMdbl hαpos hαfloor hα0le
    obtain hfirst | htrace := hTrace Γ0 z0 T hpodd hTne hα0le hΓdis hspec
      hmax hΓ0le hAlign160 hAlign8 hβinit hαinit hInitFloor
      hTinitB hTinitT0 hTinitne
    · exact Sub166AssemblyScale.hp1_first_363k_166 hfirst hEbudget
    · obtain ⟨Γ, B, Tr, s, D, _hInv, hTrB, hTrT0, hTrne, hΓcardN, hs,
        hfloor, hDle, hβfloor, hweak⟩ := htrace
      have hΓcard : (Γ.card : ℝ)
          ≤ 8 * Erdos787Analytic.Sub160AlignedIteration.ℓ160 T + (s : ℝ) := by
        have heq : (Γ.card : ℝ) = (Γ0.card : ℝ) + (s : ℝ) := by
          exact_mod_cast hΓcardN
        linarith [heq, hΓ0le]
      exact hp1_of_trace_weak242 hTne hk88 hk2 hαpos hαfloor hα0le
        hTrT0 hTrB hTrne hΓcard hs hfloor hDle hβfloor hweak

end Erdos787Analytic.Sub242InitFirst

#print axioms Erdos787Analytic.Sub242InitFirst.bracket_lt_eighth_of_alt1b242
#print axioms Erdos787Analytic.Sub242InitFirst.bracket_le_zero_iff242
#print axioms Erdos787Analytic.Sub242InitFirst.eighth_le_bracket_iff242
#print axioms Erdos787Analytic.Sub242InitFirst.alt1b_bracket_can_be_nonpos242
#print axioms Erdos787Analytic.Sub242InitFirst.fuel_threshold_alpha0_242
#print axioms Erdos787Analytic.Sub242InitFirst.log_Dalt196_le_trace242
#print axioms Erdos787Analytic.Sub242InitFirst.budget_trace242
#print axioms Erdos787Analytic.Sub242InitFirst.hp1_of_trace_weak242
#print axioms Erdos787Analytic.Sub242InitFirst.first_of_alt1a_trace242
#print axioms Erdos787Analytic.Sub242InitFirst.weak_of_threshold_trace242
#print axioms Erdos787Analytic.Sub242InitFirst.hp1_prime169_of_traceAlt242
