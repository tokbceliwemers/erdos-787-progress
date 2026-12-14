import Erdos787Analytic.Sub337PrimeEff
import Erdos787Analytic.Sub335Exponent

/-!
# Sub273: strong-form prime threshold `log X₀^S(r) = O(log r)`

Scratch only: `C:\Temp\opencode\sub273_primeStrong.lean`. No edits to `proofs/`.

## Inputs (exact, audited)

* π-diff bound (Sub337PrimeEff, line 376):
  `primeCounting_half_sub_ge272 {x : ℝ} (hx : 16384 ≤ x) :
     x / (20 * Real.log x)
       ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)`.
* Hall/cardinality segment (Sub309PrimeSupply):
  `card_halfIntervalPrimes267_ge`, `halfIntervalPrimes267_spec`,
  `halfIntervalPrimes267`; same argument as Sub337
  `primeSupply810_of_X0nat272` (lines 712-759 of Sub337).
* Strong hypothesis consumed by Sub335Exponent
  `final_arith271_strong12` (lines 918-922):
  `hTboundS : ∀ r, Real.log (T271 r) ≤ C_T * Real.log ((r : ℝ) + 2)`,
  where Sub335's `T271` is Sub331Prop810V3's
  `T271 r = ∑ k ∈ range (r+1), (X0fam271 k + 1)` with
  `X0fam271 k = Classical.choose (exists_primeSupply810_threshold270 k)`
  (Sub331 lines 105-118; the Sub324 threshold itself is a normalised
  `max X₁ 128` of Sub309's PNT threshold, Sub324 lines 148-154).

## Definition alignment (important)

This file proves the strong bound for the *new* strong threshold
`X0S273` and its associated `T271Strong273`
(`∑ k ≤ r, (X0S273 k + 1)`), **not** for Sub331's nonconstructive
`T271`.  Hence `log_T271Strong273_le273` below is exactly
`hTboundS`-shaped (with `C_T = 40`, in fact for all `r`, hence for
`r ≥ 2`) for `T271Strong273`, but it does **not** by itself discharge
Sub335's `hTboundS` for Sub331's `T271`: that would require first
redefining Sub331's `X0fam271` to be `X0S273` (the interface
`X0fam271_spec` is replaced here by `X0S273_spec273`: `≥ 128` and the
same `PrimeSupply810` discharge).  No claim about Sub331's
`Classical.choose` threshold growth is made or provable from Sub309.

## Strong threshold

`X0S273 r := 16384 + 1000 * ((r+2) * (log (r+2) + 1))` (real).
For `x ≥ X0S273 r` we prove `(r+1) ≤ x / (20 log x)` directly from
`primeCounting_half_sub_ge272`, by the elementary split, for
`Y = X0S273 r` and `x ≥ Y`:
`log x = log Y + log (x/Y) ≤ log Y + x/Y`, where
`log Y ≤ Y / (40 (r+1))` (since `log Y ≤ 14 + 2 log(r+2) ≤ 25 (log(r+2)+1)
≤ Y / (40 (r+1))`) and `x/Y ≤ x / (40 (r+1))` (since `Y ≥ 40 (r+1)`).
So `log x ≤ x / (20 (r+1))`, i.e. `(r+1) ≤ x / (20 log x)`.
Consequently `π(⌊x⌋₊) - π(⌊x/2⌋₊) ≥ r + 1` for `x ≥ X0S273 r`, with
`log X0S273 r ≤ 40 log (r+2)` and
`log T271Strong273 r ≤ 40 log (r+2)` (explicit `C_T = 40`).
-/

namespace Erdos787Analytic.Sub338PrimeStrong

/-! ## §1. The strong threshold `X₀^S(r)` -/

/-- Strong real threshold: `16384 + 1000·(r+2)·(log(r+2)+1)`. -/
noncomputable def X0S273 (r : ℕ) : ℝ :=
  16384 + 1000 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1))

/-- Associated monotone sum `T271Strong273 r = ∑_{k ≤ r} (X0S273 k + 1)`. -/
noncomputable def T271Strong273 (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (X0S273 k + 1)

theorem two_le_base273 (r : ℕ) : (2 : ℝ) ≤ (r : ℝ) + 2 := by
  have hr : (0 : ℝ) ≤ r := by positivity
  linarith

theorem half_le_log_base273 (r : ℕ) :
    (1 / 2 : ℝ) ≤ Real.log ((r : ℝ) + 2) :=
  Erdos787Analytic.Sub337PrimeEff.half_le_log_T272 r

theorem log_base_nonneg273 (r : ℕ) :
    (0 : ℝ) ≤ Real.log ((r : ℝ) + 2) := by
  have h := half_le_log_base273 r
  linarith

theorem prod_base_ge_two273 (r : ℕ) :
    (2 : ℝ) ≤ ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) := by
  calc (2 : ℝ) = 2 * 1 := by ring
    _ ≤ ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) :=
        mul_le_mul (two_le_base273 r) (by linarith [half_le_log_base273 r])
          (by norm_num) (by linarith [two_le_base273 r])

theorem X0S273_ge_16384273 (r : ℕ) : (16384 : ℝ) ≤ X0S273 r := by
  have hprod : (0 : ℝ) ≤ ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) :=
    le_trans (by norm_num) (prod_base_ge_two273 r)
  unfold X0S273
  linarith

theorem X0S273_pos273 (r : ℕ) : (0 : ℝ) < X0S273 r := by
  have h := X0S273_ge_16384273 r
  linarith

theorem X0S273_ge_one273 (r : ℕ) : (1 : ℝ) ≤ X0S273 r := by
  have h := X0S273_ge_16384273 r
  linarith

theorem forty_mul_rplus1_le_X0S273 (r : ℕ) :
    40 * ((r : ℝ) + 1) ≤ X0S273 r := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hL1 : (1 : ℝ) ≤ Real.log ((r : ℝ) + 2) + 1 := by
    linarith [half_le_log_base273 r]
  have hprod : 40 * ((r : ℝ) + 1)
      ≤ 1000 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by
    calc 40 * ((r : ℝ) + 1) = (40 * ((r : ℝ) + 1)) * 1 := by ring
      _ ≤ (1000 * ((r : ℝ) + 2)) * (Real.log ((r : ℝ) + 2) + 1) :=
          mul_le_mul (by linarith) hL1 (by norm_num) (by linarith)
      _ = 1000 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by ring
  unfold X0S273
  linarith

theorem X0S273_le273 (r : ℕ) :
    X0S273 r
      ≤ 9192 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by
  have h8192 : (16384 : ℝ)
      ≤ 8192 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by
    linarith [prod_base_ge_two273 r]
  calc X0S273 r
      = 16384 + 1000 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := rfl
    _ ≤ 8192 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1))
        + 1000 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by
        linarith
    _ = 9192 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by ring

/-- `log X0S273 r ≤ 14 + 2 log(r+2)`: from
`X0S273 r ≤ 9192·(r+2)·(log(r+2)+1)`, `log 9192 ≤ log 16384 = 14 log 2 ≤ 14`,
and `log (log(r+2)+1) ≤ log(r+2)`. -/
theorem log_X0S273_le_add273 (r : ℕ) :
    Real.log (X0S273 r) ≤ 14 + 2 * Real.log ((r : ℝ) + 2) := by
  have ha2 := two_le_base273 r
  have hLhalf := half_le_log_base273 r
  have hPpos : (0 : ℝ) < ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) := by
    linarith [prod_base_ge_two273 r]
  have hlog9192 : Real.log (9192 : ℝ) ≤ 14 := by
    have hlog16384 : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
      have h : (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) := by norm_num
      rw [h, Real.log_pow]; norm_num
    calc Real.log (9192 : ℝ) ≤ Real.log (16384 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
      _ = 14 * Real.log 2 := hlog16384
      _ ≤ 14 * 1 :=
          mul_le_mul_of_nonneg_left
            Erdos787Analytic.Sub337PrimeEff.log_two_le_one272 (by norm_num)
      _ = 14 := by ring
  have hlogL1 : Real.log (Real.log ((r : ℝ) + 2) + 1)
      ≤ Real.log ((r : ℝ) + 2) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < Real.log ((r : ℝ) + 2) + 1 by linarith)
    linarith
  calc Real.log (X0S273 r)
      ≤ Real.log (9192 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1))) :=
        Real.log_le_log (X0S273_pos273 r) (X0S273_le273 r)
    _ = Real.log (9192 : ℝ)
        + (Real.log ((r : ℝ) + 2) + Real.log (Real.log ((r : ℝ) + 2) + 1)) := by
        rw [Real.log_mul (by norm_num) hPpos.ne',
          Real.log_mul (by linarith) (by linarith)]
    _ ≤ 14 + 2 * Real.log ((r : ℝ) + 2) := by linarith

/-- `log X0S273 r ≤ X0S273 r / (40 (r+1))`: the numerator bound
`14 + 2L ≤ 25 (L+1)` and `25 (L+1) ≤ X0S273 r / (40 (r+1))`. -/
theorem log_X0S273_le_div273 (r : ℕ) :
    Real.log (X0S273 r) ≤ X0S273 r / (40 * ((r : ℝ) + 1)) := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hLhalf := half_le_log_base273 r
  have hdenpos : (0 : ℝ) < 40 * ((r : ℝ) + 1) := by linarith
  have h25 : (25 : ℝ) * (Real.log ((r : ℝ) + 2) + 1)
      ≤ X0S273 r / (40 * ((r : ℝ) + 1)) := by
    rw [le_div_iff₀ hdenpos]
    calc (25 : ℝ) * (Real.log ((r : ℝ) + 2) + 1) * (40 * ((r : ℝ) + 1))
        = 1000 * (Real.log ((r : ℝ) + 2) + 1) * ((r : ℝ) + 1) := by ring
      _ ≤ 1000 * (Real.log ((r : ℝ) + 2) + 1) * ((r : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (by norm_num) (by linarith))
      _ = 1000 * (((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1)) := by ring
      _ ≤ X0S273 r := by
          unfold X0S273
          linarith
  have h14 : 14 + 2 * Real.log ((r : ℝ) + 2)
      ≤ 25 * (Real.log ((r : ℝ) + 2) + 1) := by linarith
  exact le_trans (le_trans (log_X0S273_le_add273 r) h14) h25

/-- Strong `log X₀^S` bound with explicit constant `40` (all `r`). -/
theorem log_X0S273_le273 (r : ℕ) :
    Real.log (X0S273 r) ≤ 40 * Real.log ((r : ℝ) + 2) := by
  have hLhalf := half_le_log_base273 r
  have h := log_X0S273_le_add273 r
  linarith

theorem X0S273_mono273 : Monotone X0S273 := by
  intro k r hkr
  have ha : ((k : ℝ) + 2) ≤ ((r : ℝ) + 2) := by
    have h : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
    linarith
  have hlog : Real.log ((k : ℝ) + 2) ≤ Real.log ((r : ℝ) + 2) :=
    Real.log_le_log (by linarith [two_le_base273 k]) ha
  have hprod : ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 1)
      ≤ ((r : ℝ) + 2) * (Real.log ((r : ℝ) + 2) + 1) :=
    mul_le_mul ha (by linarith) (by linarith [half_le_log_base273 k])
      (by linarith [two_le_base273 r])
  unfold X0S273
  linarith

/-! ## §2. Solving `x / (20 log x) ≥ r + 1` for `x ≥ X0S273 r` -/

/-- **Key real inequality**: for `x ≥ X0S273 r`,
`(r+1) ≤ x / (20 log x)`.  Proof by the split
`log x ≤ log Y + x/Y ≤ x/(40(r+1)) + x/(40(r+1)) = x/(20(r+1))`
(`Y = X0S273 r`), using `log (x/Y) ≤ x/Y - 1`. -/
theorem rplus1_le_div273 {r : ℕ} {x : ℝ} (hx : X0S273 r ≤ x) :
    ((r : ℝ) + 1) ≤ x / (20 * Real.log x) := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hY16384 := X0S273_ge_16384273 r
  have hYpos : (0 : ℝ) < X0S273 r := X0S273_pos273 r
  have hxpos : (0 : ℝ) < x := by linarith
  have hspos : (0 : ℝ) < ((r : ℝ) + 1) := by linarith
  have h40spos : (0 : ℝ) < 40 * ((r : ℝ) + 1) := by linarith
  have h20spos : (0 : ℝ) < 20 * ((r : ℝ) + 1) := by linarith
  have hlogxpos : (0 : ℝ) < Real.log x :=
    Real.log_pos (by linarith)
  have h40leY : 40 * ((r : ℝ) + 1) ≤ X0S273 r :=
    forty_mul_rplus1_le_X0S273 r
  -- `log x ≤ log Y + x / Y`
  have hlog_split : Real.log x ≤ Real.log (X0S273 r) + x / X0S273 r := by
    have hdivpos : (0 : ℝ) < x / X0S273 r := div_pos hxpos hYpos
    have hlogdiv_le : Real.log (x / X0S273 r) ≤ x / X0S273 r :=
      le_trans (Real.log_le_sub_one_of_pos hdivpos) (by linarith)
    have hlogdiv_eq : Real.log (x / X0S273 r)
        = Real.log x - Real.log (X0S273 r) :=
      Real.log_div hxpos.ne' hYpos.ne'
    linarith
  -- `log Y ≤ x / (40 (r+1))`
  have hterm1 : Real.log (X0S273 r) ≤ x / (40 * ((r : ℝ) + 1)) :=
    le_trans (log_X0S273_le_div273 r) (div_le_div_of_nonneg_right hx h40spos.le)
  -- `x / Y ≤ x / (40 (r+1))`
  have hterm2 : x / X0S273 r ≤ x / (40 * ((r : ℝ) + 1)) := by
    rw [div_le_iff₀ hYpos, div_mul_eq_mul_div, le_div_iff₀ h40spos]
    exact mul_le_mul_of_nonneg_left h40leY hxpos.le
  have hsum : x / (40 * ((r : ℝ) + 1)) + x / (40 * ((r : ℝ) + 1))
      = x / (20 * ((r : ℝ) + 1)) := by
    calc x / (40 * ((r : ℝ) + 1)) + x / (40 * ((r : ℝ) + 1))
        = (x + x) / (40 * ((r : ℝ) + 1)) := (add_div x x _).symm
      _ = (2 * x) / (40 * ((r : ℝ) + 1)) := by ring_nf
      _ = x / (20 * ((r : ℝ) + 1)) := by
          rw [div_eq_div_iff h40spos.ne' h20spos.ne']
          ring
  have hlogx_le : Real.log x ≤ x / (20 * ((r : ℝ) + 1)) := by
    linarith [hlog_split, hterm1, hterm2, hsum]
  -- multiply through by `20 (r+1)`
  rw [le_div_iff₀ (show (0 : ℝ) < 20 * Real.log x by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hlogx_le
    (show (0 : ℝ) ≤ 20 * ((r : ℝ) + 1) by linarith)
  have heq2 : (20 * ((r : ℝ) + 1)) * (x / (20 * ((r : ℝ) + 1))) = x := by
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ x h20spos.ne'
  calc ((r : ℝ) + 1) * (20 * Real.log x)
      = (20 * ((r : ℝ) + 1)) * Real.log x := by ring
    _ ≤ (20 * ((r : ℝ) + 1)) * (x / (20 * ((r : ℝ) + 1))) := hmul
    _ = x := heq2

/-- **Strong prime count** (natural subtraction): for `x ≥ X0S273 r`,
`r + 1 ≤ π(⌊x⌋₊) - π(⌊x/2⌋₊)`, from Sub337's
`primeCounting_half_sub_ge272` and `rplus1_le_div273`. -/
theorem primeCounting_nat_sub_ge_X0S273 {r : ℕ} {x : ℝ}
    (hx : X0S273 r ≤ x) :
    r + 1 ≤ Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ := by
  have hx16384 : (16384 : ℝ) ≤ x := le_trans (X0S273_ge_16384273 r) hx
  have hpi := Erdos787Analytic.Sub337PrimeEff.primeCounting_half_sub_ge272 hx16384
  have hkey := rplus1_le_div273 hx
  have hreal : (((r + 1 : ℕ)) : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) := by
    push_cast
    exact le_trans hkey hpi
  exact_mod_cast hreal

/-- Real-subtraction form of the strong prime count. -/
theorem primeCounting_real_sub_ge_X0S273 {r : ℕ} {x : ℝ}
    (hx : X0S273 r ≤ x) :
    ((r : ℝ) + 1)
      ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
  have hnat := primeCounting_nat_sub_ge_X0S273 hx
  have hx0 : (0 : ℝ) ≤ x := by
    have h := X0S273_ge_16384273 r
    linarith
  have hmono : Nat.primeCounting ⌊x / 2⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
  have hcast : ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ)
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) :=
    Nat.cast_sub hmono
  rw [← hcast]
  have hreal : (((r + 1 : ℕ)) : ℝ)
      ≤ ((Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x / 2⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-! ## §3. `PrimeSupply810` at the strong threshold (Sub309 Hall segment) -/

/-- `X0S273` meets the Sub331 `X0fam271_spec` interface shape:
`≥ 128` and `PrimeSupply810` whenever every `δ·Ns i ≥ X0S273 r`. -/
theorem X0S273_spec273 (r : ℕ) :
    128 ≤ X0S273 r ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ),
      (∀ i, X0S273 r ≤ δ * (Ns i : ℝ)) →
        Erdos787Analytic.Sub307Prop810.PrimeSupply810 δ Ns := by
  refine ⟨by linarith [X0S273_ge_16384273 r], fun δ Ns hlarge => ?_⟩
  have hX128 : (128 : ℝ) ≤ X0S273 r := by linarith [X0S273_ge_16384273 r]
  have hthr : ∀ y : ℝ, X0S273 r ≤ y →
      (r : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ)
        - (Nat.primeCounting ⌊y / 2⌋₊ : ℝ) := by
    intro y hy
    have h := primeCounting_real_sub_ge_X0S273 hy
    have hr0 : (0 : ℝ) ≤ r := by positivity
    linarith
  have hcardt : ∀ i, r ≤ (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
      (δ * (Ns i : ℝ))).card := by
    intro i
    exact Erdos787Analytic.Sub309PrimeSupply.card_halfIntervalPrimes267_ge
      hX128 hthr (hlarge i)
  have hhall : ∀ s : Finset (Fin r),
      s.card ≤ (s.biUnion (fun i =>
        Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
          (δ * (Ns i : ℝ)))).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      calc s.card ≤ r := by
            have h := Finset.card_le_univ s
            simpa [Fintype.card_fin] using h
        _ ≤ (Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
              (δ * (Ns i₀ : ℝ))).card := hcardt i₀
        _ ≤ (s.biUnion (fun i =>
              Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
                (δ * (Ns i : ℝ)))).card :=
            Finset.card_le_card
              (Finset.subset_biUnion_of_mem
                (fun i => Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
                  (δ * (Ns i : ℝ))) hi₀)
  obtain ⟨p, hpinj, hpmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267
        (δ * (Ns i : ℝ)))).mp hhall
  unfold Erdos787Analytic.Sub307Prop810.PrimeSupply810
  refine ⟨p, hpinj, fun i => ?_⟩
  have hspec := Erdos787Analytic.Sub309PrimeSupply.halfIntervalPrimes267_spec
    (x := δ * (Ns i : ℝ)) (le_trans hX128 (hlarge i)) (hpmem i)
  exact hspec

/-- **Strong-threshold `PrimeSupply810`** (∀-form, as assigned). -/
theorem exists_primeSupply810_threshold_strong273 (r : ℕ) (δ : ℝ)
    (Ns : Fin r → ℕ) (hlarge : ∀ i, X0S273 r ≤ δ * (Ns i : ℝ)) :
    Erdos787Analytic.Sub307Prop810.PrimeSupply810 δ Ns :=
  (X0S273_spec273 r).2 δ Ns hlarge

/-- Existential form, mirroring Sub337
`exists_primeSupply810_threshold_explicit272`. -/
theorem exists_primeSupply810_threshold_strong273_ex (r : ℕ) :
    ∃ X₀ : ℝ, X₀ = X0S273 r ∧ ∀ (δ : ℝ) (Ns : Fin r → ℕ),
      (∀ i, X₀ ≤ δ * (Ns i : ℝ)) →
        Erdos787Analytic.Sub307Prop810.PrimeSupply810 δ Ns :=
  ⟨X0S273 r, rfl, exists_primeSupply810_threshold_strong273 r⟩

/-! ## §4. `T271Strong273` and the `hTboundS` instantiation (`C_T = 40`) -/

theorem T271Strong273_le273 (r : ℕ) :
    T271Strong273 r ≤ ((r : ℝ) + 1) * (X0S273 r + 1) := by
  calc T271Strong273 r
      ≤ ∑ _k ∈ Finset.range (r + 1), (X0S273 r + 1) := by
        rw [T271Strong273]
        apply Finset.sum_le_sum
        intro k hk
        have hkr : k ≤ r := by
          have h := Finset.mem_range.mp hk
          omega
        have hmono : X0S273 k ≤ X0S273 r := X0S273_mono273 hkr
        linarith
    _ = ((r : ℝ) + 1) * (X0S273 r + 1) := by
        rw [Finset.sum_const, Finset.card_range]
        simp [nsmul_eq_mul]
        ring

theorem T271Strong273_pos273 (r : ℕ) : (0 : ℝ) < T271Strong273 r := by
  rw [T271Strong273]
  apply Finset.sum_pos
  · intro k _
    have hk : (0 : ℝ) ≤ X0S273 k := (X0S273_pos273 k).le
    linarith
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩

/-- **Strong `hTboundS` for `T271Strong273`**, explicit `C_T = 40`,
for all `r` (hence in particular for `r ≥ 2`):
`log T271Strong273 r ≤ 40 · log (r+2)`.
Proof: `T271Strong273 r ≤ (r+1)(X0S273 r + 1)`,
`log T271Strong273 r ≤ log(r+1) + log(X0S273 r + 1)
 ≤ L + (1 + 14 + 2L) = 15 + 3L ≤ 40L` (using `L = log(r+2) ≥ 1/2`). -/
theorem log_T271Strong273_le273 (r : ℕ) :
    Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2) := by
  have hLhalf := half_le_log_base273 r
  have hXpos := X0S273_pos273 r
  have hX1ge : (1 : ℝ) ≤ X0S273 r := X0S273_ge_one273 r
  have hlogX1 : Real.log (X0S273 r + 1)
      ≤ 15 + 2 * Real.log ((r : ℝ) + 2) := by
    have hle1 : X0S273 r + 1 ≤ 2 * X0S273 r := by linarith
    calc Real.log (X0S273 r + 1)
        ≤ Real.log (2 * X0S273 r) :=
          Real.log_le_log (by linarith) hle1
      _ = Real.log 2 + Real.log (X0S273 r) := by
          rw [Real.log_mul (by norm_num) hXpos.ne']
      _ ≤ 15 + 2 * Real.log ((r : ℝ) + 2) := by
          linarith [Erdos787Analytic.Sub337PrimeEff.log_two_le_one272,
            log_X0S273_le_add273 r]
  have hlog_rplus1 : Real.log ((r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 2) :=
    Real.log_le_log (by
      have hr0 : (0 : ℝ) ≤ r := by positivity
      linarith) (by linarith)
  have hlogle : Real.log (T271Strong273 r)
      ≤ Real.log ((r : ℝ) + 1) + Real.log (X0S273 r + 1) := by
    calc Real.log (T271Strong273 r)
        ≤ Real.log (((r : ℝ) + 1) * (X0S273 r + 1)) :=
          Real.log_le_log (T271Strong273_pos273 r) (T271Strong273_le273 r)
      _ = Real.log ((r : ℝ) + 1) + Real.log (X0S273 r + 1) := by
          rw [Real.log_mul (by
            have hr0 : (0 : ℝ) ≤ r := by positivity
            linarith) (by linarith)]
  linarith [hlogle, hlog_rplus1, hlogX1, hLhalf]

/-- `hTboundS` instantiation in the `r ≥ 2` form, `C_T = 40`
(for `T271Strong273`; see the alignment note in the file header). -/
theorem hTboundS_instantiation273 {r : ℕ} (_hr : 2 ≤ r) :
    Real.log (T271Strong273 r) ≤ 40 * Real.log ((r : ℝ) + 2) :=
  log_T271Strong273_le273 r

/-- Existential `hTboundS`-shaped statement for `T271Strong273`
with explicit `C_T = 40 ≥ 1`, for all `r`. -/
theorem hTboundSStrong273 :
    ∃ C_T : ℝ, (1 : ℝ) ≤ C_T ∧ ∀ r : ℕ,
      Real.log (T271Strong273 r) ≤ C_T * Real.log ((r : ℝ) + 2) :=
  ⟨40, by norm_num, fun r => log_T271Strong273_le273 r⟩

end Erdos787Analytic.Sub338PrimeStrong

-- Inventory / evidence checks.
#check @Erdos787Analytic.Sub337PrimeEff.primeCounting_half_sub_ge272
#check @Erdos787Analytic.Sub338PrimeStrong.X0S273
#check @Erdos787Analytic.Sub338PrimeStrong.rplus1_le_div273
#check @Erdos787Analytic.Sub338PrimeStrong.primeCounting_nat_sub_ge_X0S273
#check @Erdos787Analytic.Sub338PrimeStrong.exists_primeSupply810_threshold_strong273
#check @Erdos787Analytic.Sub338PrimeStrong.log_T271Strong273_le273
#check @Erdos787Analytic.Sub338PrimeStrong.hTboundS_instantiation273

#print axioms Erdos787Analytic.Sub338PrimeStrong.primeCounting_nat_sub_ge_X0S273
#print axioms Erdos787Analytic.Sub338PrimeStrong.exists_primeSupply810_threshold_strong273
#print axioms Erdos787Analytic.Sub338PrimeStrong.log_T271Strong273_le273
