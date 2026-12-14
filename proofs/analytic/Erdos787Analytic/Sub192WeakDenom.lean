import Erdos787Analytic.Sub169Hp1Midpoint

/-!
# Sub192: can hp1's downstream budget absorb Sub186's weaker Alt1 denominator?

Scratch file only: `C:\Temp\opencode\sub192_weakdenom.lean`.
Built against in-tree oleans (`lake env lean` from `proofs\analytic`);
no in-tree file edited. **`InitMid167Weak186` itself is NOT proved here**
(that is Sub186's Alt1-at-init job, in its threshold/trichotomy forms);
this file is the downstream-budget verdict + transport only.

## Verdict: YES, it closes, with large slack. No obstruction.

## Exact trace: where `8·10^{2|Γ₀|}` is consumed (Sub169 in-tree)

* `Mid167Hyp` (`Sub169Hp1Midpoint.lean:94-100`): conclusion
  `(|T|²·(|T|/|B|))/(8·10^{2|Γ|}) ≤ P40 T`.
* `hp1_prime169` (`:206-430`) consumes it at **exactly one instance**
  (`:261`): `hMid167 Γ0 _ _ hAlign8 hTinitB hTinitne` at the init pair
  `B_init = (bohrSet Γ0 (rho0160 Γ0)).image (· z₀ + ·)`,
  `T_init = T ∩ B_init`, then only `P40_mono` (`:262-265`).
* The denominator then enters the arithmetic at exactly three places:
  (1) the exponent budget `hXle` (`:276-300`)
  `2000(ℓ+1)² + ℓ + 2|Γ₀|·log 10 ≤ 363·kf`, where `ℓ = ℓ160 T`,
  `|Γ₀| ≤ 8ℓ` is `init160` component (4) (`hΓ0le`, `Sub160:1490`),
  `log 10 ≤ 3`, hence the term `2|Γ₀|·log 10 ≤ 48ℓ` (`hterm`, `:292`);
  this is fed by `budget161_strong169` (`:152-192`):
  `E162 ℓ + (2000(ℓ+1)² + ℓ + 48ℓ) ≤ 363k` (drop `E162 ≥ 0`);
  (2) `h10eq` (`:352-356`): `10^{2|Γ₀|} = exp(2|Γ₀|·log 10)`;
  (3) `hinner` (`:368` ff.) + final cross-multiplication (`:411-429`),
  where the two `8`s cancel. The other losses are denominator-free:
  init floor squared `2000(ℓ+1)²` (`hA2`, from `|T_init| ≥ |T|exp(−1000(ℓ+1)²)`)
  and `ℓ` (`hαexp`/`hβinit`: `exp(−ℓ) ≤ α₀ ≤ β_init`).
* `budget161_strong169`'s proof (`:152-192`): `E162 ℓ ≤ 134400006·ℓ⁴`
  (as `budget161`, Sub161) and init bracket `≤ 8049·ℓ⁴`
  (`(ℓ+1)² ≤ 4ℓ⁴`, `ℓ ≤ ℓ⁴`), total coefficient `134408055`, then
  `budget149_ineq` (`MidpointCount:23115`, requires `C ≤ 1400000000`,
  `k ≥ 2^88`, `2 ≤ k`, `log Mdbl ≤ 250 log k + 700`,
  `1/(34·Mdbl⁴) ≤ α₀ ≤ 1/2`, `0 < α₀`): `C·ℓ⁴ ≤ 363k`.
  `ℓ ≥ 1` from `α₀ ≤ 1/2` (`one_le_log_two_div_of_le_half`).

## Replacement arithmetic (proved here)

* `Dalt186 d := (256/43)·(210(d+1))^d` (verbatim Sub186 scratch
  `sub186_alt1_init.lean:98-99`; its Alt1 conclusion form
  `weak_of_alt1_186` there: `(|T|²β)/Dalt186(|Γ|) ≤ P40 T`).
  `Dalt186_gt_target192` below (verbatim Sub186 `:113-145`):
  `d ≥ 1 → 8·10^{2d} < Dalt186 d` — so the weak hypothesis really is
  weaker, and no monotone weakening of Sub190's `InitMid167` gives it.
* `log_Dalt186_le192`: `1 ≤ ℓ`, `(d:ℝ) ≤ 8ℓ` ⇒
  `log (Dalt186 d) ≤ 75·ℓ²`. Proof: `log(256/43) ≤ log 8 = 3 log 2 ≤ 3`;
  `210(d+1) ≤ 1890ℓ`, so `log(210(d+1)) ≤ log 1890 + log ℓ ≤ 8 + ℓ ≤ 9ℓ`
  (`log 1890 ≤ log 2048 = 11 log 2 ≤ 8`, `log ℓ ≤ ℓ−1`);
  product `≤ (8ℓ)(9ℓ) = 72ℓ²`; total `≤ 3 + 72ℓ² ≤ 75ℓ²`.
  In particular `≤ 104ℓ²` (`log_Dalt186_le_104192`, the form Sub186's
  header claimed).
* `budget161_strong_weak192`: `E162 ℓ + (2000(ℓ+1)² + ℓ + 75ℓ²) ≤ 363k`
  under exactly `budget161_strong169`'s hypotheses. Proof identical
  except the init bracket now `≤ 8076·ℓ⁴` (`ℓ² ≤ ℓ⁴` for `ℓ ≥ 1`),
  total coefficient `134408082 ≤ 1400000000`: `budget149_ineq` applies
  unchanged (slack `1265591918` in the coefficient). The `48ℓ` slot was
  never tight: `log Dalt = O(ℓ log ℓ)` is absorbed by the `ℓ⁴` budget.
* Transport: `hp1_prime169_from_init_weak` below is Sub190's
  `hp1_prime169_from_init` proof with only (i) hypothesis type
  `InitMid167Weak186` (Sub190's `InitMid167` components (1)–(11)+(5′),
  denominator `Dalt186 |Γ₀|`), (ii) `hlog10le`/`hterm` replaced by
  `log (Dalt186 |Γ₀|/8) ≤ log Dalt186 |Γ₀| ≤ 75ℓ²` and
  `budget161_strong_weak192` in `hXle`, (iii) `h10eq` replaced by
  `hDeq : Dalt186|Γ₀|/8 = exp(log (Dalt186|Γ₀|/8))`, and the final
  cross-multiplication with `10^{2|Γ₀|}` replaced by `Dalt186|Γ₀|/8`
  (the `8` bookkeeping is otherwise identical). Diagonal case,
  `iteration162` first disjunct, `hαexp`/`hA2`/`hgeom` verbatim.
  `hp1_169_from_init_weak` / `final_conditional169_from_init_weak`
  transport Sub190's tuple/final forms the same way (only the forwarded
  prime lemma + hypothesis type change).

## Caveat (unchanged, Sub186's job)

This proves `InitMid167Weak186 ⇒ hp1_prime169` conclusion. It does NOT
prove `InitMid167Weak186`: Sub186 shows Alt1-at-init gives the weak bound
only in the threshold case `4 ≤ α_init·|M|` unconditionally
(`init160_threshold_weak186`), with a half-character obstruction in the
subthreshold regime. No strengthened Alt1 precision is needed downstream:
any denominator with `log D = O(ℓ²)` (e.g. `(C(d+1))^d` for any fixed `C`,
or `10^{2d}·poly(d)`) would also be absorbed by the same `ℓ⁴` budget;
the binding constraint was `d ≤ 8ℓ` (init160 (4)), not the `10^{2d}` form.

No `sorry`/`admit`/`axiom`/`native_decide`. `#print axioms` at end.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub92RothZMod
open Erdos787Analytic.Sub108LocalizedGamma
open scoped Pointwise

namespace Erdos787Analytic.Sub192WeakDenom

/-- The exact denominator Alt1-at-init gives (verbatim Sub186):
`(256/43)·(210(d+1))^d`. -/
noncomputable def Dalt186 (d : ℕ) : ℝ :=
  (256 / 43) * (210 * ((d : ℝ) + 1)) ^ d

theorem Dalt186_pos192 (d : ℕ) : (0 : ℝ) < Dalt186 d := by
  unfold Dalt186
  positivity


/-- For `d ≥ 1`, Alt1's denominator strictly exceeds the target
`8·10^{2d}`: the Alt1 coefficient does **not** dominate the target. -/
theorem Dalt186_gt_target192 {d : ℕ} (hd : 1 ≤ d) :
    8 * (10 : ℝ) ^ (2 * d) < Dalt186 d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hbase : (420 : ℝ) ≤ 210 * (((e + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow : (420 : ℝ) ^ (e + 1) ≤ (210 * (((e + 1 : ℕ) : ℝ) + 1)) ^ (e + 1) :=
    pow_le_pow_left₀ (by norm_num) hbase _
  have h420 : (100 : ℝ) ^ e ≤ (420 : ℝ) ^ e :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos100 : (0 : ℝ) < (100 : ℝ) ^ e := by positivity
  have hlt800 : (800 : ℝ) * (100 : ℝ) ^ e < (256 / 43) * (420 : ℝ) ^ (e + 1) := by
    have step1 : (256 / 43) * (420 : ℝ) ^ (e + 1)
        = ((256 / 43) * 420) * (420 : ℝ) ^ e := by
      rw [pow_succ']; ring
    rw [step1]
    have step3 : ((256 / 43) * 420) * (100 : ℝ) ^ e
        ≤ ((256 / 43) * 420) * (420 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left h420 (by norm_num)
    exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (show (800 : ℝ) < (256 / 43) * 420 by norm_num) hpos100)
      step3
  have heq : (8 : ℝ) * (10 : ℝ) ^ (2 * (e + 1)) = 800 * (100 : ℝ) ^ e := by
    have e1 : (10 : ℝ) ^ (2 * (e + 1)) = (100 : ℝ) ^ (e + 1) := by
      have h100 : (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      rw [h100, ← pow_mul]
    rw [e1, pow_succ']
    ring
  rw [heq]
  unfold Dalt186
  exact lt_of_lt_of_le hlt800
    (mul_le_mul_of_nonneg_left hpow (by norm_num))


/-- **Log-denominator bound (`log_Dalt186_le192`).** For `ℓ ≥ 1` and
`(d : ℝ) ≤ 8ℓ` (the `init160` component (4) shape `|Γ₀| ≤ 8·ℓ160 T₀`):
`log (Dalt186 d) ≤ 75·ℓ²`. Proof: `log(256/43) ≤ 3`;
`log(210(d+1)) ≤ log(1890ℓ) = log 1890 + log ℓ ≤ 8 + ℓ ≤ 9ℓ`;
product `≤ 72ℓ²`; constant `3 ≤ 3ℓ²`. -/
theorem log_Dalt186_le192 {d : ℕ} {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ)
    (hdle : (d : ℝ) ≤ 8 * ℓ) :
    Real.log (Dalt186 d) ≤ 75 * ℓ ^ 2 := by
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hbasepos : (0 : ℝ) < 210 * ((d : ℝ) + 1) := by positivity
  have hbasege1 : (1 : ℝ) ≤ 210 * ((d : ℝ) + 1) := by linarith [hdnn]
  have hlogbase_nn : (0 : ℝ) ≤ Real.log (210 * ((d : ℝ) + 1)) :=
    Real.log_nonneg hbasege1
  have hlogcoef : Real.log (256 / 43 : ℝ) ≤ 3 := by
    calc Real.log (256 / 43 : ℝ) ≤ Real.log 8 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 3 := by linarith [Real.log_two_lt_d9]
  have hbasele : 210 * ((d : ℝ) + 1) ≤ 1890 * ℓ := by
    linarith [hdle, hdnn, hℓ1]
  have hlog1890 : Real.log 1890 ≤ 8 := by
    calc Real.log (1890 : ℝ) ≤ Real.log 2048 :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 11 * Real.log 2 := by
          rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, Real.log_pow]
          norm_num
      _ ≤ 8 := by linarith [Real.log_two_lt_d9]
  have hlogℓle : Real.log ℓ ≤ ℓ := by
    have h := Real.log_le_sub_one_of_pos hℓpos
    linarith
  have hlogbasele : Real.log (210 * ((d : ℝ) + 1)) ≤ 9 * ℓ := by
    calc Real.log (210 * ((d : ℝ) + 1)) ≤ Real.log (1890 * ℓ) :=
          Real.log_le_log hbasepos hbasele
      _ = Real.log 1890 + Real.log ℓ :=
          Real.log_mul (by norm_num) hℓpos.ne'
      _ ≤ 9 * ℓ := by linarith [hlog1890, hlogℓle, hℓ1]
  have hprod : (d : ℝ) * Real.log (210 * ((d : ℝ) + 1)) ≤ 72 * ℓ ^ 2 := by
    have hmul := mul_le_mul hdle hlogbasele hlogbase_nn
      (by linarith [hℓpos] : (0 : ℝ) ≤ 8 * ℓ)
    have heq : (8 * ℓ) * (9 * ℓ) = 72 * ℓ ^ 2 := by ring
    rwa [heq] at hmul
  have hlogDalt : Real.log (Dalt186 d)
      = Real.log (256 / 43 : ℝ) + (d : ℝ) * Real.log (210 * ((d : ℝ) + 1)) := by
    unfold Dalt186
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbasepos.ne'), Real.log_pow]
  have hℓ2ge1 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  rw [hlogDalt]
  linarith [hlogcoef, hprod, hℓ2ge1]

/-- Corollary in the `104ℓ²` form claimed in Sub186's header
(`log_Dalt186_le186` there): immediate from the `75ℓ²` bound. -/
theorem log_Dalt186_le_104192 {d : ℕ} {ℓ : ℝ} (hℓ1 : 1 ≤ ℓ)
    (hdle : (d : ℝ) ≤ 8 * ℓ) :
    Real.log (Dalt186 d) ≤ 104 * ℓ ^ 2 := by
  have h75 := log_Dalt186_le192 hℓ1 hdle
  have hnn : (0 : ℝ) ≤ ℓ ^ 2 := by positivity
  linarith [h75, hnn]



/-- **`InitMid167Weak186`**: Sub190's `InitMid167` (init160 components
(1) dissociated, (2) spec₁⧸₂, (3) span/maximality,
(4) `|Γ₀| ≤ 8ℓ160 T0`, (5) centre-form alignment at `1/8`,
(5′) phase-form alignment at `1/8`, (6) `β_init ≥ α0`,
(7) `α_init ≤ α0`, (8) init floor, (9)–(11) subsets/nonempty, at
`B_init`, `T_init` as in Sub190) but concluding
`(|T_init|²·β_init)/Dalt186(|Γ₀|) ≤ P40 T_init` — exactly the form
Sub186's Alt1 route gives (`weak_of_alt1_186` there). NOT proved here. -/

def InitMid167Weak186 : Prop :=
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
    (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) ^ 2
      * (((T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) / (((bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ)))
      / Dalt186 Γ0.card
      ≤ ((P40 (T0 ∩ (bohrSet Γ0 (Erdos787Analytic.Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)


/-- **Strong budget, weak denominator (`budget161_strong_weak192`):**
`E162 ℓ + (2000(ℓ+1)² + ℓ + 75ℓ²) ≤ 363k` for `ℓ = log(2/α₀)`, under
exactly `budget161_strong169`'s hypotheses (`2^88 ≤ k`, `2 ≤ k`,
`1 ≤ Mdbl`, `log Mdbl ≤ 250·log k + 700`, `α₀ ≥ 1/(34·Mdbl⁴)`,
`0 < α₀ ≤ 1/2`). Proof verbatim from `budget161_strong169`
(Sub169:152-192) except the init bracket is now
`2000(ℓ+1)² + ℓ + 75ℓ² ≤ 8076·ℓ⁴` (`ℓ² ≤ ℓ⁴`), total coefficient
`134408082 ≤ 1400000000`, so `budget149_ineq` applies unchanged.
This is the exact replacement for the `48ℓ` slot: `75ℓ² ≥ log Dalt(|Γ₀|)`
(at `|Γ₀| ≤ 8ℓ`, `ℓ ≥ 1`) absorbs Sub186's denominator. -/
theorem budget161_strong_weak192 {α0 Mdbl k : ℝ}
    (hk88 : (2 : ℝ) ^ 88 ≤ k) (hk2 : 2 ≤ k) (hMdbl1 : 1 ≤ Mdbl)
    (hlogMdbl : Real.log Mdbl ≤ 250 * Real.log k + 700)
    (hαpos : 0 < α0) (hα : 1 / (34 * Mdbl ^ 4) ≤ α0) (hα0le : α0 ≤ 1 / 2) :
    Erdos787Analytic.Sub168Iteration162.E162 (Real.log (2 / α0))
      + (2000 * (Real.log (2 / α0) + 1) ^ 2 + Real.log (2 / α0)
        + 75 * (Real.log (2 / α0)) ^ 2) ≤ 363 * k := by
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
  have hℓ4ge1 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ hℓ1
  have hℓle4 : ℓ ≤ ℓ ^ 4 := by
    have h := pow_le_pow_right₀ hℓ1 (show 1 ≤ 4 by norm_num)
    simpa using h
  have hEle : Erdos787Analytic.Sub168Iteration162.E162 ℓ
      ≤ 134400006 * ℓ ^ 4 := by
    rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
    unfold Erdos787Analytic.Sub161HstepDischarge.E161
      Erdos787Analytic.Sub161HstepDischarge.Loss161
    nlinarith [hpow4, hℓ4ge1, hℓle4]
  have hInitLe : 2000 * (ℓ + 1) ^ 2 + ℓ + 75 * ℓ ^ 2 ≤ 8076 * ℓ ^ 4 := by
    have hsq : (ℓ + 1) ^ 2 ≤ 4 * ℓ ^ 4 := by
      have h1 : (ℓ + 1) ^ 2 ≤ (2 * ℓ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hℓ1]) 2
      have h2 : ℓ ^ 2 ≤ ℓ ^ 4 :=
        pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
      nlinarith [h1, h2]
    have hℓ2le4 : ℓ ^ 2 ≤ ℓ ^ 4 :=
      pow_le_pow_right₀ hℓ1 (show 2 ≤ 4 by norm_num)
    nlinarith [hsq, hℓle4, hℓ2le4]
  have hsum : Erdos787Analytic.Sub168Iteration162.E162 ℓ
        + (2000 * (ℓ + 1) ^ 2 + ℓ + 75 * ℓ ^ 2)
      ≤ 134408082 * ℓ ^ 4 := by linarith [hEle, hInitLe]
  refine le_trans hsum ?_
  exact Erdos787Analytic.Sub149SectorIteration.budget149_ineq
    hk88 hk2 hMdbl1 hlogMdbl hαpos hα0le hα (by norm_num) (by norm_num)



/-! ## Transported `hp1_prime169` with the weak denominator -/
/-- **`hp1_prime169_from_init_weak`**: same conclusion as Sub169's
`hp1_prime169` / Sub190's `hp1_prime169_from_init`
(`|T|²/(8·exp(363·kf)) ≤ P40 T` under `2^88 ≤ kf`, `2 ≤ kf`,
`|T|/p ≤ 1/2`, `1/(34·(Mdbl kf)⁴) ≤ |T|/p`), assuming only
`InitMid167Weak186` (init-pair bound with denominator
`Dalt186 |Γ₀| = (256/43)(210(|Γ₀|+1))^{|Γ₀|}`) instead of Sub190's
`InitMid167`. Proof: Sub190's transported proof verbatim except the
second-disjunct exponent budget (`budget161_strong_weak192` +
`log (Dalt186|Γ₀|/8) ≤ 75ℓ²`) and `10^{2|Γ₀|} ↦ Dalt186|Γ₀|/8`. -/

theorem hp1_prime169_from_init_weak {p kf : ℕ} [Fact p.Prime] [NeZero p]
    (hInitMid167 : InitMid167Weak186) {T : Finset (ZMod p)} (hTne : T.Nonempty)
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
  · -- Diagonal: `|T|²/(8exp) ≤ |T| ≤ P40 T`.
    have hcast := Sub152FinalAssembly.P40_cast_eq_midRepSum44_152 T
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
    -- `p` is odd: `|T| ≤ p` and `|T| > 8·exp(363kf) ≥ 8`.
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
    -- Init package at `T₀ := T`.
    obtain ⟨Γ0, z0, hΓdis, hspec, hmax, hΓ0le, hAlign160, hβinit,
      hαinit, hInitFloor, hTinitB, hTinitT0, hTinitne⟩ :=
      Sub160AlignedIteration.init160 hpodd hTne hα0le
    have hAlign42 := Erdos787Analytic.Sub169Hp1Midpoint.align159_init169 (p := p) (Γ0 := Γ0) (z0 := z0)
    have hAlign8 := Sub159AlignedTrichotomy.alignInv_mono_dev159
      (by norm_num : (1 / 42 : ℝ) ≤ 1 / 8) hAlign42
    have hiter := Sub168Iteration162.iteration162 hpodd hΓdis hTne hα0le
      hΓ0le (by norm_num : (0 : ℝ) ≤ 1 / 42) (le_refl _)
      hAlign42 hTinitB hTinitT0 hTinitne hβinit hInitFloor
    have hEbudget := Sub168Iteration162.budget162 hk88 hk2R hMdbl1 hlogMdbl
      hαpos hαfloor hα0le
    rcases hiter with hfirst | _hsecond
    · exact Sub166AssemblyScale.hp1_first_363k_166 hfirst hEbudget
    · -- Second disjunct: β-midpoint bound at the init pair.
      have hMid := hInitMid167 Γ0 z0 T hpodd hTne hα0le hΓdis hspec hmax
        hΓ0le hAlign160 hAlign8 hβinit hαinit hInitFloor hTinitB hTinitT0
        hTinitne
      have hPmono : ((P40 (T ∩ (bohrSet Γ0
            (Sub160AlignedIteration.rho0160 Γ0)).image (fun b => z0 + b)) : ℕ) : ℝ)
          ≤ ((P40 T : ℕ) : ℝ) := by
        exact_mod_cast P40_mono hTinitT0
      have hℓ1 : (1 : ℝ) ≤ Sub160AlignedIteration.ℓ160 T :=
        Erdos787Analytic.Sub116RothMultIteration.one_le_log_two_div_of_le_half
          hαpos hα0le

      have hDpos192 : (0 : ℝ) < Dalt186 Γ0.card := Dalt186_pos192 Γ0.card
      have hlogDalt8 : Real.log (Dalt186 Γ0.card / 8)
          ≤ 75 * (Sub160AlignedIteration.ℓ160 T) ^ 2 := by
        have hle1 : Real.log (Dalt186 Γ0.card / 8)
            ≤ Real.log (Dalt186 Γ0.card) :=
          Real.log_le_log (div_pos hDpos192 (by norm_num)) (by linarith [hDpos192])
        have hle2 := log_Dalt186_le192 hℓ1 hΓ0le
        linarith [hle1, hle2]
      have hXle : 2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
            + Sub160AlignedIteration.ℓ160 T
            + Real.log (Dalt186 Γ0.card / 8) ≤ 363 * (kf : ℝ) := by
        have hstrong := budget161_strong_weak192 hk88 hk2R hMdbl1 hlogMdbl
          hαpos hαfloor hα0le
        have hEnn : (0 : ℝ) ≤ Erdos787Analytic.Sub168Iteration162.E162
            (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) := by
          rw [Erdos787Analytic.Sub168Iteration162.E162_eq_E161]
          unfold Erdos787Analytic.Sub161HstepDischarge.E161
            Erdos787Analytic.Sub161HstepDischarge.Loss161
          have hlog1 : (1 : ℝ)
              ≤ Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := hℓ1
          have hnn : (0 : ℝ)
              ≤ (Real.log (2 / ((T.card : ℝ) / (p : ℝ))) + 1) ^ 4 := by
            positivity
          linarith [hnn, hlog1]
        have hterm : Real.log (Dalt186 Γ0.card / 8)
            ≤ 75 * (Real.log (2 / ((T.card : ℝ) / (p : ℝ)))) ^ 2 := by
          have hℓeq2 : Sub160AlignedIteration.ℓ160 T
              = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
          rw [← hℓeq2]
          exact hlogDalt8
        have hℓeq : Sub160AlignedIteration.ℓ160 T
            = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
        rw [hℓeq]
        linarith [hstrong, hEnn, hterm]

      have hαexp : Real.exp (-(Sub160AlignedIteration.ℓ160 T))
          ≤ (T.card : ℝ) / (p : ℝ) := by
        have hℓdef : Sub160AlignedIteration.ℓ160 T
            = Real.log (2 / ((T.card : ℝ) / (p : ℝ))) := rfl
        have hexpℓ : Real.exp (Sub160AlignedIteration.ℓ160 T)
            = 2 / ((T.card : ℝ) / (p : ℝ)) := by
          rw [hℓdef]
          exact Real.exp_log (div_pos (by norm_num) hαpos)
        have hhalf : ((T.card : ℝ) / (p : ℝ)) / 2
            = Real.exp (-(Sub160AlignedIteration.ℓ160 T)) := by
          rw [Real.exp_neg, hexpℓ, inv_div]
        linarith [(Real.exp_pos (-(Sub160AlignedIteration.ℓ160 T))).le]
      have hA2 : (T.card : ℝ) ^ 2
            * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
          ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀
          (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hInitFloor 2
        have e : Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            = (Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))) ^ 2 := by
          rw [pow_two (Real.exp (-(1000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))),
            ← Real.exp_add]
          congr 1
          ring
        rw [e, ← mul_pow]
        exact hsq
      have hgeom : (T.card : ℝ) ^ 2
            * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
          ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)) := by
        calc (T.card : ℝ) ^ 2
              * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
              * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
            ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * ((T.card : ℝ) / (p : ℝ)) :=
              mul_le_mul hA2 hαexp (Real.exp_pos _).le
                (pow_nonneg (Nat.cast_nonneg _) 2)
          _ ≤ ((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hβinit (pow_nonneg (Nat.cast_nonneg _) 2)

      have hDeq : (Dalt186 Γ0.card / 8)
          = Real.exp (Real.log (Dalt186 Γ0.card / 8)) :=
        (Real.exp_log (div_pos hDpos192 (by norm_num))).symm

      have hβnn : (0 : ℝ) ≤ ((T ∩ (bohrSet Γ0
            (Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ)
          / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
            (fun b => z0 + b)).card : ℝ) :=
        le_trans hαpos.le hβinit

      have hexp363ge : Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
            + Sub160AlignedIteration.ℓ160 T
            + Real.log (Dalt186 Γ0.card / 8))
          ≤ Real.exp (363 * (kf : ℝ)) := Real.exp_le_exp.mpr hXle
      have hinner : (T.card : ℝ) ^ 2 * (Dalt186 Γ0.card / 8)
          ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
            * Real.exp (363 * (kf : ℝ)) := by
        have eexp : Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
            * Real.exp (-(Sub160AlignedIteration.ℓ160 T))
            * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
              + Sub160AlignedIteration.ℓ160 T
              + Real.log (Dalt186 Γ0.card / 8))
            = Real.exp (Real.log (Dalt186 Γ0.card / 8)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc (T.card : ℝ) ^ 2 * (Dalt186 Γ0.card / 8)
            = ((T.card : ℝ) ^ 2
                * Real.exp (-(2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2))
                * Real.exp (-(Sub160AlignedIteration.ℓ160 T)))
              * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                + Sub160AlignedIteration.ℓ160 T
                + Real.log (Dalt186 Γ0.card / 8)) := by
              conv_lhs => rw [hDeq]
              rw [← eexp]; ring
          _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)))
              * Real.exp (2000 * (Sub160AlignedIteration.ℓ160 T + 1) ^ 2
                + Sub160AlignedIteration.ℓ160 T
                + Real.log (Dalt186 Γ0.card / 8)) :=
              mul_le_mul_of_nonneg_right hgeom (Real.exp_pos _).le
          _ ≤ (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ) ^ 2
              * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)
                / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                  (fun b => z0 + b)).card : ℝ)))
              * Real.exp (363 * (kf : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp363ge
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) hβnn)
      refine le_trans ?_ (le_trans hMid hPmono)
      rw [div_le_div_iff₀ (by positivity) (Dalt186_pos192 Γ0.card)]
      calc (T.card : ℝ) ^ 2 * Dalt186 Γ0.card
          = 8 * ((T.card : ℝ) ^ 2 * (Dalt186 Γ0.card / 8)) := by ring
        _ ≤ 8 * ((((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
            * Real.exp (363 * (kf : ℝ))) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ = (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ) ^ 2
            * (((T ∩ (bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
              (fun b => z0 + b)).card : ℝ)
              / (((bohrSet Γ0 (Sub160AlignedIteration.rho0160 Γ0)).image
                (fun b => z0 + b)).card : ℝ)))
            * (8 * Real.exp (363 * (kf : ℝ))) := by ring

theorem hp1_169_from_init_weak {N kf : ℕ} [NeZero N] {Xp X'' : Finset ℤ} {Dr : ℝ}
    {f : ℤ → ZMod N}
    (hInitMid167Weak186 : InitMid167Weak186)
    (hk88 : (2 : ℝ) ^ 88 ≤ (kf : ℝ)) (hk2 : 2 ≤ kf)
    (hXpne : Xp.Nonempty)
    (hdouble : ((Xp + Xp).card : ℝ)
      ≤ Sub69MdblBound.Dd kf * (Xp.card : ℝ))
    (hXsub : X'' ⊆ Xp) (hhalf : (Xp.card : ℝ) / 2 ≤ (X''.card : ℝ))
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f)
    (hNbound : (N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) (hNodd : Odd N)
    (hBnd : ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensityDd : (1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ)
      ≤ ((X''.image f).card : ℝ)) :
    ((X''.image f).card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 (X''.image f) := by
  have hNpos : 0 < N := by
    obtain ⟨m, hm⟩ := hNodd
    omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  obtain ⟨p, hpprime, hpgt, hple⟩ :=
    Sub166AssemblyScale.prime_exists_166 N hNpos
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero p := ⟨hpprime.pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hpB : 4 * (N : ℤ) < (p : ℤ) := by exact_mod_cast hpgt
  obtain ⟨hmid, hcard⟩ := Sub166AssemblyScale.midRepSum44_transfer_prime_166
    hf hBnd hpB
  have hS'card : (X''.image (fun x : ℤ => (x : ZMod p))).card
      = (X''.image f).card := hcard.symm
  have hX''ne : X''.Nonempty := by
    have hXpposR : (0 : ℝ) < (Xp.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hXpne
    have hpos : (0 : ℝ) < (X''.card : ℝ) :=
      lt_of_lt_of_le (by linarith [hXpposR]) hhalf
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hS'ne : (X''.image (fun x : ℤ => (x : ZMod p))).Nonempty := by
    have hc := Sub166AssemblyScale.card_image_cast_166 hBnd hpB
    have hcpos : 0 < (X''.image (fun x : ℤ => (x : ZMod p))).card := by
      rw [hc]
      exact Finset.card_pos.mpr hX''ne
    exact Finset.card_pos.mp hcpos
  have hS'leN : ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) ≤ (N : ℝ) := by
    rw [hS'card]
    have h := Finset.card_le_univ (X''.image f)
    rw [ZMod.card N] at h
    exact_mod_cast h
  have hα'le : ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) / (p : ℝ)
      ≤ 1 / 2 := by
    rw [div_le_iff₀ hpposR]
    have hpgtR : (4 : ℝ) * (N : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
    linarith [hS'leN, hpgtR, hNposR.le]
  have hDdpos : (0 : ℝ) < Sub69MdblBound.Dd kf :=
    lt_of_lt_of_le zero_lt_one (Sub69MdblBound.one_le_Dd (by omega))
  have hα'floor : 1 / (34 * (Sub69MdblBound.Mdbl kf) ^ 4)
      ≤ ((X''.image (fun x : ℤ => (x : ZMod p))).card : ℝ) / (p : ℝ) := by
    rw [hS'card]
    have hp_le8N : (p : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hple
    have hsnn : (0 : ℝ) ≤ ((X''.image f).card : ℝ) := Nat.cast_nonneg _
    have hstep1 : ((X''.image f).card : ℝ) / (8 * (N : ℝ))
        ≤ ((X''.image f).card : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_left hsnn hpposR hp_le8N
    refine le_trans ?_ hstep1
    have hMdblEq : Sub69MdblBound.Mdbl kf = 2 * Sub69MdblBound.Dd kf := rfl
    rw [hMdblEq]
    have h8Npos : (0 : ℝ) < 8 * (N : ℝ) := mul_pos (by norm_num) hNposR
    rw [le_div_iff₀ h8Npos]
    have hsN : (N : ℝ)
        ≤ ((X''.image f).card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_right hdensityDd
        (show (0 : ℝ) ≤ 17 * (Sub69MdblBound.Dd kf) ^ 4 by positivity)
      have hne : (17 * (Sub69MdblBound.Dd kf) ^ 4 : ℝ) ≠ 0 :=
        (mul_pos (by norm_num) (pow_pos hDdpos 4)).ne'
      have heq : ((1 / (17 * (Sub69MdblBound.Dd kf) ^ 4)) * (N : ℝ))
          * (17 * (Sub69MdblBound.Dd kf) ^ 4) = (N : ℝ) := by
        field_simp
      rwa [heq] at hmul
    have hDd4pos : (0 : ℝ) < (Sub69MdblBound.Dd kf) ^ 4 := pow_pos hDdpos 4
    have heq2 : (1 / (34 * (2 * Sub69MdblBound.Dd kf) ^ 4)) * (8 * (N : ℝ))
        = (8 * (N : ℝ)) / (544 * (Sub69MdblBound.Dd kf) ^ 4) := by
      have hne : ((Sub69MdblBound.Dd kf) ^ 4 : ℝ) ≠ 0 := hDd4pos.ne'
      field_simp
      ring
    rw [heq2, div_le_iff₀ (by positivity : (0 : ℝ)
      < 544 * (Sub69MdblBound.Dd kf) ^ 4)]
    calc (8 : ℝ) * (N : ℝ)
        ≤ 8 * (((X''.image f).card : ℝ) * (17 * (Sub69MdblBound.Dd kf) ^ 4)) :=
          mul_le_mul_of_nonneg_left hsN (by norm_num)
      _ = ((X''.image f).card : ℝ) * (136 * (Sub69MdblBound.Dd kf) ^ 4) := by
          ring
      _ ≤ ((X''.image f).card : ℝ) * (544 * (Sub69MdblBound.Dd kf) ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith [hDd4pos.le]) hsnn
  have hprime := hp1_prime169_from_init_weak hInitMid167Weak186 hS'ne hk88 hk2 hα'le hα'floor
  rw [Sub152FinalAssembly.P40_cast_eq_midRepSum44_152] at hprime
  exact Sub166AssemblyScale.hp1_166_of_prime hf hBnd hpB hprime

/-- **`final_conditional169_from_init_weak`**: `final_conditional169`
with `InitMid167Weak186` in place of `Mid167Hyp` (all other flagged inputs
`hBnd169`, `hdensity169`, `hRep166`, scale hyps verbatim); proof
verbatim from `Sub169:553-611` modulo hypothesis type/name and the
forwarded `hp1_169_from_init_weak` call. Conclusion unchanged:
`(c/4)·x^(14/13)·(log x)^(-(22/13)) ≤ Mr`. -/
theorem final_conditional169_from_init_weak {x c Mr : ℝ}
    (hx : 640000 ≤ x)
    (hx61 : (115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2
        ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ)
      ∧ 2 ≤ oneThirteenthScale x
      ∧ 1 ≤ Nat.floor (oneThirteenthScale x))
    (hc0 : 0 < c) (hc800 : c ≤ 1 / 800)
    (hMboundReal : ∀ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ) →
      Sub42PrefixBridge.SumFreeWrt S
        (Finset.Icc (1 : ℤ) ((Nat.floor (Real.exp x) : ℕ) : ℤ)) →
      (S.card : ℝ) ≤ Mr)
    (hInitMid167Weak186 : InitMid167Weak186)
    (hk88_169 : (2 : ℝ) ^ 88
      ≤ ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))
    (hk2_169 : 2 ≤ Nat.floor (oneThirteenthScale x))
    (hBnd169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      ∀ x ∈ X'', |x| ≤ (N : ℤ))
    (hdensity169 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      (1 / (17 * (Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))) ^ 4))
        * (N : ℝ) ≤ ((X''.image f).card : ℝ))
    (hRep166 : ∀ (Xp : Finset ℤ) (Dr : ℝ) (N : ℕ) [NeZero N] (X'' : Finset ℤ)
        (f : ℤ → ZMod N),
      Xp.Nonempty →
      ((Xp + Xp).card : ℝ)
        ≤ Sub69MdblBound.Dd (Nat.floor (oneThirteenthScale x))
          * (Xp.card : ℝ) →
      X'' ⊆ Xp → ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) →
      IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f →
      ((N : ℝ) ≤ 8 * Dr ^ 4 * (Xp.card : ℝ) + 1) → Odd N →
      Sub59MidAvgExt.MidAvgExtRep44 (X''.image f)
        (Sub57FinalAssembly.tau1Canon (X''.image f))
        (8 * Real.exp (363
            * ((Nat.floor (oneThirteenthScale x) : ℕ) : ℝ))) 1 0) :
    (c / 4) * x ^ (14 / 13 : ℝ) * (Real.log x) ^ (-(22 / 13) : ℝ) ≤ Mr :=
  Sub166AssemblyScale.final_interval_bound166 hx hx61 hc0 hc800 hMboundReal
    (by
      intro Xp Dr N _inst X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd
      exact hp1_169_from_init_weak hInitMid167Weak186 hk88_169 hk2_169 hXpne hdouble hXsub hhalf hf
        hNbound hNodd
        (hBnd169 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd)
        (hdensity169 Xp Dr N X'' f hXpne hdouble hXsub hhalf hf hNbound hNodd))
    hRep166


end Erdos787Analytic.Sub192WeakDenom

#print axioms Erdos787Analytic.Sub192WeakDenom.Dalt186_gt_target192
#print axioms Erdos787Analytic.Sub192WeakDenom.log_Dalt186_le192
#print axioms Erdos787Analytic.Sub192WeakDenom.log_Dalt186_le_104192
#print axioms Erdos787Analytic.Sub192WeakDenom.budget161_strong_weak192
#print axioms Erdos787Analytic.Sub192WeakDenom.hp1_prime169_from_init_weak
#print axioms Erdos787Analytic.Sub192WeakDenom.hp1_169_from_init_weak
#print axioms Erdos787Analytic.Sub192WeakDenom.final_conditional169_from_init_weak
