import Erdos787Analytic.Sub436Prefix435
import Erdos787Analytic.Sub317Sampling
import Erdos787Analytic.Sub299Ss51
import Erdos787Analytic.Sub298CrootSisask

/-!
# Sub438: C2 audit — in-tree sampler vs the improved `ε⁻¹` Prop. 3.4 sampler

Scratch only: `C:\Temp\opencode\sub438_c2audit.lean`.
Namespace `Erdos787Analytic.Sub439C2Audit`.
Verify with `lake env lean C:\Temp\opencode\sub438_c2audit.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic`. No `lake build`.

## Verdict (see `sub438_c2audit.md` for the full audit table)

* **Sub317 `LpSampling267` is free-`ε`, not fixed `ε = 1/2`.**
  `lpSampling267_proved268` proves it for every real `p ≥ 2` and every
  `epsp ∈ (0,1]` at the absolute constant `C0268 = 4096001`
  (`Sub317Sampling.lean:1896,1905-1907`), with density budget
  `Dexp317 = C0268 * p * kk^2 * log(2K) / epsp^2 + 1`.
  In particular `epsp = 2^{-s}` is allowed (`audit_lp_eps_pow438`).
* **But the cost is `epsp⁻²`, plus factors `p * kk²`.**
  `not_dexp317_le_eps_inv438` shows no bound `Dexp317 ≤ C/epsp`
  (uniform in `epsp`) can hold for the Sub317 budget formula.
  So Sub317 alone does **not** give the improved `ε⁻¹` rank form
  needed for the C2 branch in Handoff435 §4.
* The `ε⁻¹` improvement in the literature note
  (`paper/relative_periods_configuration_bound.md` §2) is a
  *different* sampler: multiplicative Bernstein sampling of the
  rare defect indicator `1_Q`.  Its in-tree core is
  `SamplerAssembly.exists_good_shift_set` /
  `exists_moment_param_a5` (sample size `m ≳ p/(uζ)`, `uζ ~ ε`),
  giving the A.5 smoothed pairing bound
  `SamplerAssembly.a5_smoothed_lower_of_good_shift_endtoend`.
  That in-tree chain still stops at the pairing bound
  `1 + ε/2 ≤ μ(B₁) * (smoothed pairing)`; the Fourier bootstrap
  from pairing to a density increment on the first endpoint
  (Beker Thm A.5 (18)-(19), specialized to `W_j, T ⊆ B_j`) is
  **not** packaged in Sub317/Sub298/Sub299.  It is isolated below
  as the transfer clause of `Sampler438`.
* `c2_gain438` is therefore proved **modulo `Sampler438`**
  (exactly stated): row extraction and the root-gain arithmetic
  (`Ω(p/s)`, hence `Ω(1/d)` for `s = d(p+1)`) are proved here;
  the sampler+bootstrap transfer from a high row to a regular
  sub-Bohr density is the hypothesis.  Rank accounting
  (`rank_total_improved438` vs `rank_total_published438`) is
  proved from per-step bounds as hypotheses.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub317Sampling
open Erdos787Analytic.Sub298CrootSisask
open Erdos787Analytic.Sub299Ss51

namespace Erdos787Analytic.Sub439C2Audit

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Audit: exact in-tree sampler statements -/

/-- The Sub317 density budget `Dexp317(p, epsp, K, kk)`. -/
noncomputable def dex317438 (p epsp K : ℝ) (kk : ℕ) : ℝ :=
  C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / epsp ^ 2 + 1

/-- **Audit (Sub317): `LpSampling267` at `C0268`, free `epsp`.**
Verbatim type of `Sub317Sampling.lpSampling267_proved268`
(`Sub317Sampling.lean:1905-1907`); the defect bound inside
`LpSampling267` (`Sub311SsP.lean:375-388`) is
`lpAvgPow267 (τ_t(1_A*1_L) - 1_A*1_L) p ≤ epsp^p * a^p * l`
for tuple shifts `t = ∑ⱼ(bⱼ - aⱼ)`, `aⱼ,bⱼ ∈ T`, with
`T ⊆ bohrSet Γ₀ ρ` of relative density `≥ exp(-Dexp)`. -/
theorem audit_lp_free438 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (p epsp K Dexp : ℝ) (kk : ℕ) :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L) p epsp K C0268 Dexp kk :=
  lpSampling267_proved268 p epsp K Dexp kk

/-- **Audit: free `ε = 2^{-s}` is allowed by Sub317.**  For every
`s : ℕ`, `epsp = (1/2)^s ∈ (0,1]`, so `LpSampling267` holds at
`epsp = 2^{-s}` with budget `dex317438 p (2^{-s}) K kk`, which is
`≍ 2^{2s}` in `s` — free defect, exponential-in-`s` cost. -/
theorem audit_lp_eps_pow438 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (p K : ℝ) (kk : ℕ) (s : ℕ) :
    LpSampling267 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      p ((1 / 2 : ℝ) ^ s) K C0268 (dex317438 p ((1 / 2 : ℝ) ^ s) K kk) kk :=
  lpSampling267_proved268 p ((1 / 2 : ℝ) ^ s) K
    (dex317438 p ((1 / 2 : ℝ) ^ s) K kk) kk

/-- **Audit: the Sub317 budget is not `O(1/epsp)`.**  Fix
`p, kk, K` with `A := C0268 * p * kk^2 * log(2K) > 0`.  For every
`C > 0` and every `0 < epsp < A / C` (with `epsp ≤ 1`),
`C / epsp < dex317438 p epsp K kk`.  Hence no uniform bound
`dex317438 ≤ C/epsp` exists: Sub317's rank/density cost is
genuinely `epsp⁻²` (times `p * kk² * log(2K)`), not `epsp⁻¹`. -/
theorem not_dexp317_le_eps_inv438 {p K C epsp : ℝ} {kk : ℕ}
    (hC : 0 < C) (heps : 0 < epsp)
    (hlog : 0 < Real.log (2 * K)) (hp : 0 < p) (hkk : 0 < (kk : ℝ))
    (hlt : epsp < (C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K)) / C) :
    C / epsp < dex317438 p epsp K kk := by
  set A : ℝ := C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) with hAdef
  have hA : 0 < A := by
    rw [hAdef]
    have hC0 : (0 : ℝ) < C0268 := C0268_pos268
    positivity
  have h1 : C * epsp < A := by
    have h := (lt_div_iff₀ hC).mp hlt
    nlinarith [h]
  have h3 : C / epsp < A / epsp ^ 2 := by
    rw [div_lt_div_iff₀ heps (pow_pos heps 2)]
    nlinarith [mul_lt_mul_of_pos_left h1 heps]
  unfold dex317438
  rw [← hAdef]
  linarith [h3]

/-- **Audit (Sub317): `Ss51Output264` unconditionally, L∞ form.**
Verbatim type of `Sub317Sampling.ss51_unconditional268`
(`Sub317Sampling.lean:2093-2105`): at `p = 3 log(2/η)`,
`η = |M|/|L|`, `epsp = ε/2`, the conclusion is
`Ss51Output264 kk ε (C0268 * p * kk^2 * log(2K)/(ε/2)^2 + 1)`:
a set `T ⊆ bohrSet Γ₀ ρ` of relative density `≥ exp(-Dexp)` with
pointwise tuple invariance
`‖F₀(x + ∑ⱼ(bⱼ - aⱼ)) - F₀ x‖ ≤ ε * (|A|/|G|) * (|M|/|G|)`
for `F₀ = 1_A * 1_M * 1_L` (tree `convExp` normalization,
`Sub298CrootSisask.lean:278-287`).  Note the budget is still
`ε⁻²` (through `(ε/2)⁻²`), with extra factor `p = 3log(2/η)`. -/
theorem audit_ss51_438 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} (hρ : 0 ≤ ρ)
    {ε K η p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : M.Nonempty) (hL : L.Nonempty)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hpdef : p = 3 * Real.log (2 / η))
    (hηle : (M.card : ℝ) ≤ (L.card : ℝ)) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {kk : ℕ} :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) kk ε
      (C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) / (ε / 2) ^ 2 + 1) :=
  ss51_unconditional268 hρ hε hε1 hM hL hηdef hpdef hηle hK1 hdbl

/-- **Audit (Sub299): the `p = 2` variant modulo `L2Sampling265`.**
Verbatim type of `Sub299Ss51.ss51Output264_of_L2Sampling265`
(`Sub299Ss51.lean:388-401`): defect parameter
`eps2 = ε√η / (2(2k+1))`, budget
`2 * C0 * log(2K) / eps2^2 + 1 ≤ Dexp`.  This is Sub299's route:
`L²` sampling (`L2Sampling265`, §5 there) + Cauchy--Schwarz +
tuple iteration.  Its exponent is `≍ k²log(2K)/(ε²η)` — worse
(`1/η`) than the Sub317 `p = 3log(2/η)` route above, which is
the one consumed by `ss51_unconditional268`. -/
theorem audit_ss51_p2_438 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A M L : Finset G} (hρ : 0 ≤ ρ)
    {ε K C0 Dexp : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC0 : 0 < C0)
    (hM : M.Nonempty) (hL : L.Nonempty)
    (hηle : (M.card : ℝ) ≤ (L.card : ℝ)) (hK1 : (1 : ℝ) ≤ K)
    (hdbl : ((sumset265 A (bohrSet Γ₀ ρ)).card : ℝ) ≤ K * (A.card : ℝ))
    {k : ℕ}
    (hDexp : 2 * C0 * Real.log (2 * K) /
        ((ε * Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) /
          (2 * (2 * (k : ℝ) + 1))) ^ 2) + 1 ≤ Dexp)
    (hsub : L2Sampling265 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (L := L)
      (ε * Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) /
        (2 * (2 * (k : ℝ) + 1))) K C0 Dexp) :
    Ss51Output264 (Γ₀ := Γ₀) (ρ := ρ) (A := A) (M := M) (L := L) k ε Dexp :=
  ss51Output264_of_L2Sampling265 hρ hε hε1 hC0 hM hL hηle hK1 hdbl hDexp hsub

/-- **Audit (Sub436): grid-to-set size ratio.**  From
`Sub436Prefix435.grid_to_set` the output `T = box E xs` satisfies
`(card Y) ≤ B^(r+1) * (card T)` with `r < R`.  With
`B = 1/γ`, `0 < γ ≤ 1`, this gives `γ^R ≤ |T|/|Y|`
(because `r+1 ≤ R` and `B ≥ 1`).  For C2 (`R = 2`) this is the
`|T|/|X'_j| ≥ γ_j^2` bound. -/
theorem audit_grid_ratio438 {γ Ycard Tcard : ℝ} {r R : ℕ}
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1) (hY : 0 < Ycard) (hTnn : 0 ≤ Tcard)
    (hcard : Ycard ≤ (γ⁻¹) ^ (r + 1) * Tcard) (hrR : r + 1 ≤ R) :
    γ ^ R ≤ Tcard / Ycard := by
  have hB1 : (1 : ℝ) ≤ γ⁻¹ := by
    have h := inv_anti₀ hγpos hγ1
    simpa using h
  have hpow : (γ⁻¹) ^ (r + 1) ≤ (γ⁻¹) ^ R :=
    pow_le_pow_right₀ hB1 hrR
  have hY2 : Ycard ≤ (γ⁻¹) ^ R * Tcard :=
    le_trans hcard (mul_le_mul_of_nonneg_right hpow hTnn)
  have hγB : γ ^ R * (γ⁻¹) ^ R = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hγpos.ne', one_pow]
  rw [le_div_iff₀ hY]
  calc γ ^ R * Ycard ≤ γ ^ R * ((γ⁻¹) ^ R * Tcard) :=
        mul_le_mul_of_nonneg_left hY2 (pow_nonneg hγpos.le R)
    _ = Tcard := by
        have heq : γ ^ R * ((γ⁻¹) ^ R * Tcard) = (γ ^ R * (γ⁻¹) ^ R) * Tcard := by ring
        rw [heq, hγB, one_mul]

/-- **Audit (relative sampler core, in-tree `SamplerAssembly`).**
The `ε⁻¹` sampler of `relative_periods` §2 is *not* Sub317: it
samples tuples from `D = -A₂` and keeps the empirical frequency
of the rare defect set `Q` within multiplicative error `u`
plus additive error measured by `samplerE`.  The moment-budget
choice (verbatim `SamplerAssembly.exists_moment_param_a5`,
`SamplerAssembly.lean:3345-3350`): at `u = 1/(100r)`,
`ζ = ε/(1000r)`, some `m ≥ 1` satisfies
`2 * (120 * p / (m * u))^p ≤ ζ^p`, i.e. `m ≳ p/(uζ) ≍ p r²/ε`.
This `ε⁻¹` (not `ε⁻²`) is the source of the improved rank. -/
theorem audit_relative_moment438 {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  Erdos787Analytic.exists_moment_param_a5 hp hε hr

/-! ## §2. Elementary core: row extraction and root gain -/

/-- Row average `E_{y∈T} 1_W(x+y)` (unnormalized `F`). -/
noncomputable def rowAvg438 (W T : Finset G) (x : G) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ y ∈ T, (if x + y ∈ W then (1 : ℝ) else 0)

/-- Uniform average over a finset. -/
noncomputable def avg438 (S : Finset G) (f : G → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

/-- Relative density of `W` in `B`. -/
noncomputable def density438 (W B : Finset G) : ℝ :=
  ((W ∩ B).card : ℝ) / (B.card : ℝ)

theorem rowAvg438_nonneg (W T : Finset G) (x : G) : 0 ≤ rowAvg438 W T x := by
  unfold rowAvg438
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)

theorem rowAvg438_le_one {T : Finset G} (hT : T.Nonempty) (W : Finset G) (x : G) :
    rowAvg438 W T x ≤ 1 := by
  have hcard : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  unfold rowAvg438
  have hsum : (∑ y ∈ T, (if x + y ∈ W then (1 : ℝ) else 0)) ≤ (T.card : ℝ) := by
    calc (∑ y ∈ T, (if x + y ∈ W then (1 : ℝ) else 0))
        ≤ ∑ _y ∈ T, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => by split_ifs <;> norm_num
      _ = (T.card : ℝ) := by simp
  calc (T.card : ℝ)⁻¹ * (∑ y ∈ T, (if x + y ∈ W then (1 : ℝ) else 0))
      ≤ (T.card : ℝ)⁻¹ * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hcard.ne'

/-- **Row extraction.**  If the `s`-moment of the normalized row
average `rowAvg/γ` over `X` exceeds `V`, some row `x₀ ∈ X` does.
This is the elementary pigeonhole behind `grid_to_set`'s output
being used at a single high row. -/
theorem exists_high_row438 {W T X : Finset G} {γ V : ℝ} {s : ℕ}
    (hX : X.Nonempty)
    (hmom : V < avg438 X (fun x => (rowAvg438 W T x / γ) ^ s)) :
    ∃ x₀ ∈ X, V < (rowAvg438 W T x₀ / γ) ^ s := by
  by_contra hcon
  push_neg at hcon
  have hcard : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have hsum : (∑ x ∈ X, (rowAvg438 W T x / γ) ^ s) ≤ (X.card : ℝ) * V := by
    calc (∑ x ∈ X, (rowAvg438 W T x / γ) ^ s)
        ≤ ∑ _x ∈ X, V := Finset.sum_le_sum fun x hx => hcon x hx
      _ = (X.card : ℝ) * V := by simp [Finset.sum_const, nsmul_eq_mul]
  have havg : avg438 X (fun x => (rowAvg438 W T x / γ) ^ s) ≤ V := by
    unfold avg438
    calc (X.card : ℝ)⁻¹ * (∑ x ∈ X, (rowAvg438 W T x / γ) ^ s)
        ≤ (X.card : ℝ)⁻¹ * ((X.card : ℝ) * V) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = V := by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  linarith [hmom, havg]

/-- **Root gain.**  For `p ≥ 16`, `s ≥ 1`, if `E ≥ 0` and
`E^s > 2^{p/2} - 1`, then `E > 1 + (log 2) * p / (8s)`.
Proof: otherwise `E^s ≤ exp((log 2) p/8) = 2^{p/8} ≤ 2^{p/2} - 1`
(using `2^{p/8} ≥ 4`).  With `s = d(p+1)` this gain is
`≥ (log 2)/(16d)`-order — the `p/s` residual gain of
Handoff435 §3B. -/
theorem gain_root438 {p s : ℕ} {E : ℝ}
    (hp : 16 ≤ p) (hs : 0 < s) (hE : 0 ≤ E)
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 < E ^ s) :
    1 + Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) < E := by
  by_contra hcon
  push_neg at hcon
  set u : ℝ := Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) with hudef
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hpR : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hstep1 : E ^ s ≤ (1 + u) ^ s :=
    pow_le_pow_left₀ hE (by linarith [hcon]) s
  have hstep2 : (1 + u) ^ s ≤ (Real.exp u) ^ s := by
    refine pow_le_pow_left₀ (by linarith [hu0]) ?_ s
    have h := Real.add_one_le_exp u
    linarith [h]
  have hus : u * (s : ℝ) = Real.log 2 * (p : ℝ) / 8 := by
    rw [hudef]
    field_simp [hsR.ne']
  have hstep3 : (Real.exp u) ^ s = (2 : ℝ) ^ ((p : ℝ) / 8) := by
    rw [← Real.exp_nat_mul]
    have heq : (s : ℝ) * u = Real.log 2 * ((p : ℝ) / 8) := by
      have h := hus
      rw [mul_comm] at h
      rw [h]; ring
    rw [heq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / 8) := by
    have hle : (2 : ℝ) ≤ (p : ℝ) / 8 := by linarith [hpR]
    have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hle
    have heq : (2 : ℝ) ^ (2 : ℝ) = 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rwa [heq] at h
  have hpow4 : ((2 : ℝ) ^ ((p : ℝ) / 8)) ^ 4 = (2 : ℝ) ^ ((p : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  set a : ℝ := (2 : ℝ) ^ ((p : ℝ) / 8) with hadef
  have ha3 : (64 : ℝ) ≤ a ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ha4 3
    norm_num at h ⊢
    exact h
  have h64a : (64 : ℝ) * a ≤ a ^ 4 := by
    calc (64 : ℝ) * a ≤ a ^ 3 * a :=
          mul_le_mul_of_nonneg_right ha3 (by linarith [ha4])
      _ = a ^ 4 := by ring
  have hale : a ≤ (2 : ℝ) ^ ((p : ℝ) / 2) - 1 := by
    rw [← hpow4]
    nlinarith [h64a, ha4]
  have hle : E ^ s ≤ a := by
    calc E ^ s ≤ (Real.exp u) ^ s := le_trans hstep1 hstep2
      _ = a := hstep3
  linarith [hmom, hale, hle]

/-- Gain conversion: for `s = d(p+1)`, `1 ≤ p`, the root gain
`u/2 = (log 2)p/(16s)` is at least `(log 2)/(32d)`. -/
theorem gain_d438 {p s d : ℕ}
    (hsd : s = d * (p + 1)) (hd : 1 ≤ d) (hp : 1 ≤ p) :
    Real.log 2 / (32 * (d : ℝ)) ≤ Real.log 2 * (p : ℝ) / (16 * (s : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsR : (s : ℝ) = (d : ℝ) * ((p : ℝ) + 1) := by
    rw [hsd]; push_cast; ring
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [hsR]
  have hpos1 : (0 : ℝ) < 32 * (d : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < 16 * ((d : ℝ) * ((p : ℝ) + 1)) := by positivity
  rw [div_le_iff₀ hpos1, div_mul_eq_mul_div, le_div_iff₀ hpos2]
  have hkey : (0 : ℝ) ≤ Real.log 2 * (d : ℝ) * ((p : ℝ) - 1) := by
    refine mul_nonneg (mul_nonneg hlog2.le hdR.le) (by linarith [hpR])
  nlinarith [hkey]

/-! ## §3. The isolated sampler hypothesis and `c2_gain438` -/

/-- **Sampler438 (the isolated gap, improved `ε⁻¹` form).**
For every high row `x₀ ∈ X`, there is a regular sub-Bohr set
`bohrSet Γ' ρ' ⊆ bohrSet Γ_j ρ_j` with `Γ_j ⊆ Γ'`,
`rank Γ' ≤ rank Γ_j + rankBd`, whose `W`-density captures the
row average at `x₀` up to the multiplicative loss `(1 - δs)`:
`(1 - δs) * rowAvg_W,T(x₀) ≤ density_{B'}(W)`.

This packages Beker Thm A.5's sampler + Fourier bootstrap
(`a5_smoothed_lower_of_good_shift_endtoend` gives the pairing
half in-tree; the pairing ⇒ density half is not packaged in
Sub317/Sub298/Sub299) together with the `ε⁻¹` rank bound
(`rankBd` is left abstract here and instantiated in §4).
It is **not** proved in this file. -/
def Sampler438 (Γj : Finset (AddChar G ℂ)) (ρj : ℝ)
    (W T X : Finset G) (δs rankBd : ℝ) : Prop :=
  ∀ x₀ ∈ X, ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
    Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
    bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
    ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
    (1 - δs) * rowAvg438 W T x₀ ≤ density438 W (bohrSet Γ' ρ')

/-- Bohr sets shrink when frequencies grow and radius shrinks. -/
theorem bohrSet_subset438 {Γ Γ' : Finset (AddChar G ℂ)} {ρ ρ' : ℝ}
    (hΓ : Γ ⊆ Γ') (hρ : ρ' ≤ ρ) :
    bohrSet Γ' ρ' ⊆ bohrSet Γ ρ := by
  intro x hx
  rw [mem_bohrSet] at hx ⊢
  intro γ hγ
  exact le_trans (hx γ (hΓ hγ)) hρ

/-- **C2 gain modulo `Sampler438`.**  Setup (Handoff435 §3B):
`B_j = bohrSet Γ_j ρ_j`, `W = W_j`, `γ = γ_j ∈ (0,1]`,
`T ⊆ X'_j` with `|T| ≥ γ_j^R |X'_j|` (from
`audit_grid_ratio438`), `X = X'_i`, moment
`E_{x∈X} (E_{y∈T} F(x,y))^s > 2^{p/2} - 1` with `F = rowAvg/γ`,
`s = d(p+1)`, `p ≥ 16`.  If `Sampler438` holds with loss
`δs ≤ (log 2)p/(32s)` (half the root gain), then there is a
regular sub-Bohr `B'_j ⊆ B_j` of rank `≤ rank B_j + rankBd`
with `density_{B'_j}(W) ≥ (1 + (log 2)/(32d)) γ` — an
`Ω(1/d)` relative gain on the **first** endpoint `W_j`.
Row extraction, root gain, and loss absorption are proved
here; the sampler+bootstrap transfer is `Sampler438`. -/
theorem c2_gain438 {Γj : Finset (AddChar G ℂ)} {ρj : ℝ}
    {W T X : Finset G} {γ δs rankBd : ℝ} {p s d : ℕ}
    (hX : X.Nonempty) (hT : T.Nonempty)
    (hγpos : 0 < γ) (hγ1 : γ ≤ 1)
    (hp16 : 16 ≤ p) (hd : 1 ≤ d) (hsd : s = d * (p + 1))
    (hmom : (2 : ℝ) ^ ((p : ℝ) / 2) - 1 <
      avg438 X (fun x => (rowAvg438 W T x / γ) ^ s))
    (hsamp : Sampler438 Γj ρj W T X δs rankBd)
    (hδs : δs ≤ Real.log 2 * (p : ℝ) / (32 * (s : ℝ))) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ),
      Γj ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρj ∧ IsRegularBohr Γ' ρ' ∧
      bohrSet Γ' ρ' ⊆ bohrSet Γj ρj ∧
      ((Γ'.card : ℝ) ≤ (Γj.card : ℝ) + rankBd) ∧
      (1 + Real.log 2 / (32 * (d : ℝ))) * γ ≤
        density438 W (bohrSet Γ' ρ') := by
  obtain ⟨x₀, hx₀, hrow⟩ := exists_high_row438 hX hmom
  have hspos : 0 < s := by
    rw [hsd]
    exact Nat.mul_pos hd (by omega)
  have hE0 : 0 ≤ rowAvg438 W T x₀ / γ :=
    div_nonneg (rowAvg438_nonneg W T x₀) hγpos.le
  have hgain := gain_root438 hp16 hspos hE0 hrow
  set u : ℝ := Real.log 2 * (p : ℝ) / (8 * (s : ℝ)) with hudef
  set E : ℝ := rowAvg438 W T x₀ / γ with hEdef
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hps : (p : ℝ) ≤ (s : ℝ) := by
    have hseq : (s : ℝ) = (d : ℝ) * ((p : ℝ) + 1) := by
      rw [hsd]; push_cast; ring
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [hseq]
    nlinarith [hdR, hpR, mul_nonneg (show (0:ℝ) ≤ (d:ℝ) - 1 by linarith [hdR]) (by linarith [hpR] : (0:ℝ) ≤ (p:ℝ) + 1)]
  have hu1 : u ≤ 1 := by
    rw [hudef, div_le_one (by positivity : (0 : ℝ) < 8 * (s : ℝ))]
    calc Real.log 2 * (p : ℝ) ≤ 1 * (p : ℝ) :=
          mul_le_mul_of_nonneg_right hlog2le (by linarith [hpR])
      _ = (p : ℝ) := one_mul _
      _ ≤ (s : ℝ) := hps
      _ ≤ 8 * (s : ℝ) := by nlinarith [hsR.le]
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hγE : γ * (1 + u) < rowAvg438 W T x₀ := by
    have h1 : γ * (1 + u) < γ * E := mul_lt_mul_of_pos_left hgain hγpos
    have h2 : γ * E = rowAvg438 W T x₀ := by
      rw [hEdef, mul_div_cancel₀ _ hγpos.ne']
    linarith [h1, h2.le]
  obtain ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, htrans⟩ :=
    hsamp x₀ hx₀
  refine ⟨Γ', ρ', hΓsub, hρpos, hρle, hreg, hBsub, hrank, ?_⟩
  have hδ4 : δs ≤ u / 4 := by
    have heq : Real.log 2 * (p : ℝ) / (32 * (s : ℝ)) = u / 4 := by
      rw [hudef]; field_simp [hsR.ne']; ring
    rwa [heq] at hδs
  have h1δ : (0 : ℝ) ≤ 1 - δs := by linarith [hδ4, hu1]
  have hstep : (1 - δs) * (γ * (1 + u)) ≤ density438 W (bohrSet Γ' ρ') :=
    le_trans (mul_le_mul_of_nonneg_left hγE.le h1δ) htrans
  have hnum : (1 : ℝ) + Real.log 2 / (32 * (d : ℝ)) ≤ (1 - δs) * (1 + u) := by
    have hgd := gain_d438 hsd hd (show 1 ≤ p by omega)
    have hhalf : (1 : ℝ) + u / 2 ≤ (1 - δs) * (1 + u) := by
      have hge : (1 - u / 4) * (1 + u) ≤ (1 - δs) * (1 + u) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith [hu0])
        linarith [hδ4]
      refine le_trans ?_ hge
      have hprod : (0 : ℝ) ≤ u * (1 - u) / 4 :=
        div_nonneg (mul_nonneg hu0 (by linarith [hu1])) (by norm_num)
      nlinarith [hprod]
    have hgeo : Real.log 2 / (32 * (d : ℝ)) ≤ u / 2 := by
      have heq : u / 2 = Real.log 2 * (p : ℝ) / (16 * (s : ℝ)) := by
        rw [hudef]; field_simp [hsR.ne']; ring
      rw [heq]; exact hgd
    linarith [hhalf, hgeo]
  exact le_trans (mul_le_mul_of_nonneg_right hnum hγpos.le)
    (le_trans (le_of_eq (by ring : ((1 - δs) * (1 + u)) * γ =
      (1 - δs) * (γ * (1 + u)))) hstep)

/-- **Doubling pullback (exact, via an equiv).**  If
`W = S.image e` for an equiv `e` (for `ZMod N`, `N` odd,
`e = (· * 2)`), then density of `W` in `B'` equals density of
`S` in the preimage `B'' = {x | e x ∈ B'}`.  Converting `B''`
to a regular sub-Bohr dilate at comparable density needs the
regularity argument (small loss); that conversion is not
claimed here. -/
theorem density_image_equiv438 (e : G ≃ G) (S B' : Finset G) :
    density438 (S.image e) B' =
      density438 S (Finset.univ.filter (fun x => e x ∈ B')) := by
  have hBcard : (Finset.univ.filter (fun x => e x ∈ B')).card = B'.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact hx.2
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro y hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rwa [Equiv.apply_symm_apply]
      · rw [Equiv.apply_symm_apply]
  have hScard : ((S.image e) ∩ B').card =
      (S ∩ Finset.univ.filter (fun x => e x ∈ B')).card := by
    symm
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_inter] at hx ⊢
      refine ⟨Finset.mem_image_of_mem e hx.1,
        (Finset.mem_filter.mp hx.2).2⟩
    · intro x _ y _ hxy
      exact e.injective hxy
    · intro z hz
      rw [Finset.mem_inter] at hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz.1
      exact ⟨x, Finset.mem_inter.mpr
        ⟨hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩⟩, rfl⟩
  unfold density438
  rw [hScard, hBcard]

/-! ## §4. Rank accounting -/

/-- Per-step improved bound: `ε⁻¹ * p² * H⁴` with
`ε⁻¹ ≤ k²`, `p ≤ k³H` gives `≤ C k⁸ H⁶` (Handoff435 §4, C2 raw). -/
theorem perstep_improved438 {C εinv p H k : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ εinv) (he2 : εinv ≤ k ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ k ^ 3 * H) (hH : 0 ≤ H) (hk : 0 ≤ k) :
    C * εinv * p ^ 2 * H ^ 4 ≤ C * k ^ 8 * H ^ 6 := by
  have h1 : εinv * p ^ 2 ≤ k ^ 2 * (k ^ 3 * H) ^ 2 :=
    mul_le_mul he2 (pow_le_pow_left₀ hp0 hp 2) (sq_nonneg p) (sq_nonneg k)
  have h2 : εinv * p ^ 2 * H ^ 4 ≤ k ^ 2 * (k ^ 3 * H) ^ 2 * H ^ 4 :=
    mul_le_mul h1 le_rfl (pow_nonneg hH 4) (by positivity)
  calc C * εinv * p ^ 2 * H ^ 4 = C * (εinv * p ^ 2 * H ^ 4) := by ring
    _ ≤ C * (k ^ 2 * (k ^ 3 * H) ^ 2 * H ^ 4) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = C * k ^ 8 * H ^ 6 := by ring

/-- Per-step published/Sub317 bound: `ε⁻² * p² * H⁴` with
`ε⁻² ≤ k⁴` gives only `≤ C k¹⁰ H⁶`. -/
theorem perstep_published438 {C εinv2 p H k : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ εinv2) (he2 : εinv2 ≤ k ^ 4)
    (hp0 : 0 ≤ p) (hp : p ≤ k ^ 3 * H) (hH : 0 ≤ H) (hk : 0 ≤ k) :
    C * εinv2 * p ^ 2 * H ^ 4 ≤ C * k ^ 10 * H ^ 6 := by
  have h1 : εinv2 * p ^ 2 ≤ k ^ 4 * (k ^ 3 * H) ^ 2 :=
    mul_le_mul he2 (pow_le_pow_left₀ hp0 hp 2) (sq_nonneg p) (by positivity)
  have h2 : εinv2 * p ^ 2 * H ^ 4 ≤ k ^ 4 * (k ^ 3 * H) ^ 2 * H ^ 4 :=
    mul_le_mul h1 le_rfl (pow_nonneg hH 4) (by positivity)
  calc C * εinv2 * p ^ 2 * H ^ 4 = C * (εinv2 * p ^ 2 * H ^ 4) := by ring
    _ ≤ C * (k ^ 4 * (k ^ 3 * H) ^ 2 * H ^ 4) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ = C * k ^ 10 * H ^ 6 := by ring

/-- **Total rank, improved form.**  Steps `≤ C1 * (9216 k²) * H`
(`d * log(1/α)`, `d = 9216k²`, `log(1/α) ≤ H`), per-step rank
`≤ C2 k⁸ H⁶` (improved `ε⁻¹` form, `perstep_improved438`):
total `≤ C438 * k¹⁰ * H⁷` with `C438 = C1 * C2 * 9216`. -/
theorem rank_total_improved438 {k : ℕ} {H steps rankStep total C1 C2 : ℝ}
    (hk : 0 ≤ (k : ℝ)) (hH : 0 ≤ H) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hsteps : steps ≤ C1 * (9216 * (k : ℝ) ^ 2) * H)
    (hstep : rankStep ≤ C2 * (k : ℝ) ^ 8 * H ^ 6)
    (htotal : total ≤ steps * rankStep)
    (hsteps0 : 0 ≤ steps) (hrank0 : 0 ≤ rankStep) :
    ∃ C438 : ℝ, 0 ≤ C438 ∧ total ≤ C438 * (k : ℝ) ^ 10 * H ^ 7 := by
  refine ⟨C1 * C2 * 9216, by positivity, ?_⟩
  have h1 : steps * rankStep ≤
      (C1 * (9216 * (k : ℝ) ^ 2) * H) * (C2 * (k : ℝ) ^ 8 * H ^ 6) :=
    mul_le_mul hsteps hstep hrank0 (by positivity)
  refine le_trans htotal (le_trans h1 (le_of_eq ?_))
  ring

/-- **Total rank, published form.**  Same step count but
per-step `≤ C2 k¹⁰ H⁶` (`perstep_published438`, the `ε⁻²`
form) gives only total `≤ C438 * k¹² * H⁷` — the extra `k²`
that the improved sampler must remove to reach the
`O(k¹⁰H⁷)` target of Handoff435 §4. -/
theorem rank_total_published438 {k : ℕ} {H steps rankStep total C1 C2 : ℝ}
    (hk : 0 ≤ (k : ℝ)) (hH : 0 ≤ H) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hsteps : steps ≤ C1 * (9216 * (k : ℝ) ^ 2) * H)
    (hstep : rankStep ≤ C2 * (k : ℝ) ^ 10 * H ^ 6)
    (htotal : total ≤ steps * rankStep)
    (hsteps0 : 0 ≤ steps) (hrank0 : 0 ≤ rankStep) :
    ∃ C438 : ℝ, 0 ≤ C438 ∧ total ≤ C438 * (k : ℝ) ^ 12 * H ^ 7 := by
  refine ⟨C1 * C2 * 9216, by positivity, ?_⟩
  have h1 : steps * rankStep ≤
      (C1 * (9216 * (k : ℝ) ^ 2) * H) * (C2 * (k : ℝ) ^ 10 * H ^ 6) :=
    mul_le_mul hsteps hstep hrank0 (by positivity)
  refine le_trans htotal (le_trans h1 (le_of_eq ?_))
  ring

#print axioms audit_lp_free438
#print axioms audit_ss51_438
#print axioms gain_root438
#print axioms c2_gain438
#print axioms rank_total_improved438

end Erdos787Analytic.Sub439C2Audit
