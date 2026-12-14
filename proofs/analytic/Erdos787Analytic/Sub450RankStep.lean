import Erdos787Analytic.Sub443Sampler
import Erdos787Analytic.Sub439C2Audit
import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.SamplerAssembly

/-!
# Sub448: what is `r` in the A.5 moment bound? RankStep448 and Vol448

Scratch only: `C:\Temp\opencode\sub448_rankstep.lean`.
Namespace `Erdos787Analytic.Sub450RankStep`.
Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub448_rankstep.lean`. No `lake build`.

## Verdict on `r` (read from the statements)

* `SamplerAssembly.exists_moment_param_a5(_bounded_simplified)`
  (`SamplerAssembly.lean:3345-3350, 4639-4666`): `r : ℕ` is a bare
  parameter with only `0 < (r:ℝ)`; there is **no** `Γ` in the statement
  at all. The conclusion is at `u = 1/(100r)`, `ζ = ε/(1000r)`.
* Downstream (`SamplerAssembly.lean:3890-3935`,
  `a5_smoothed_lower_of_good_shift_endtoend`, and
  `Sub443Sampler.A5Pair442`, `Sub443Sampler.lean:143-164`): the same
  `r` is the **tuple length** in `tt : Fin r → G`,
  `∑ tt : Fin r → G`, `productWeight (fun _ : Fin r => …)`, the
  width factor `2 * r * (lam * ρ2)`, and the decay hypothesis
  `hrν : 2 * (1/2)^r ≤ ν` with `ν = ε√(α₁α₂)/64`.
  `SamplerAssembly.exists_nat_two_mul_half_pow_le`
  (`SamplerAssembly.lean:1240-1258`) produces such an `r` for every
  `ν > 0` (`r ≈ log₂(2/ν)`): `r` is a convolution **depth**, exactly
  like `kk` in Sub311/Sub317 (`Sub311SsP.lean:375-388, 495`:
  `∀ a b : Fin kk → G`, `2 * (1/2)^kk ≤ ε√η`; Sub317
  `Dexp = C0268·p·kk²·log(2K)/epsp² + 1`).
* `Γ.card` occurs separately (`SamplerAssembly.lean:3357`
  `θ ≤ 1/(100·Γ.card)`; `Sub311SsP.lean:508-509`
  `1000000·Γ₀.card²·(1+D263)`), never identified with `r`.
  **Hence `r ≠ |Γ|`; there is no rank blow-up from this bound.**
  A minimal depth `depth448 ν = ⌈log₂(2/ν)⌉₊ + 1` is
  `O(log(1/ν))`, and with `ε⁻¹ ≤ 9216k²`,
  `α₁,α₂ ≥ exp(-5000H)` one gets `r ≤ 11000·H`
  (`depth448_nu_le448`, `H = H442 k = log(2k)+1`).

## Rank step

`rankstep448442`: the sample-size budget
`m ≤ 24000000·p·r²/ε + 2` satisfies `RankStep442 C k (m:ℝ)`
(Sub447Scales.lean:558-559) with the explicit
`C = 24000000·70000·11000²·9216 + 2`, under `ε⁻¹ ≤ 9216k²`
(the C2 value `ε = 1/(9216k²)` saturates this; G2k `ε = 1/k`
also satisfies it), `p ≤ 70000·k·H`, `r ≤ 11000·H`.
The `p` bound is proved for both `p`'s that occur:
`p₀ = ⌈log(2/α₁)⌉₊ ≤ 5100·H` (`pA5_ceil_le448`, the A.5 choice)
and a `2q` with `((4B)^k)³ ≤ 2^(2q)`, `B ≤ exp(5000H)`
(`p441_exists448`, the Sub441 `two_sided438` shape), giving
`p ≤ 70000·k·H` in both cases. The `H³ ≤ k²·H²` step uses
`H ≤ k²` (`H442_le_mul_sq448`), not the sharper `H ≤ k`.
Honest caveat: `m` is a **sample size**, not a rank increment;
the actual Gain442 increment is `+1` (`insert_card_le_add_rankBd448`
records `+1 ≤ rankBd442`), so identifying the rank step with the
`m`-budget is a safe over-estimate, which is exactly how
`RankStep442` is consumed below.

## Volume

`vol448`: with the dilate-halving cost model
`cost_n ≤ rank_n · (Cρ·H + 2n)` (i.e. `log(1/ρ_n) ≤ Cρ·H + n·log 4`,
`ρ_n ≥ ρ₀·4^{-n}`), `RankStep442`, and
`steps ≤ Csteps·k²·H`, the terminal size is
`≥ N·α·exp(-C448c·k^12·H^5)`,
`C448c = Cinit + 1 + (Crank·Csteps·Cρ + 2·Crank·Csteps²) + 1`.
The raw sum is in fact `O(k^7·H^4 + k^9·H^4)`, absorbed by
`k^12·H^5`. `vol448_vol442448` + `dom448_of_vol442448`: this is
exactly Sub447 `Vol442`, so `dom442` applies at threshold
`oneThirteenthThreshold (Cvol+Cγ+10000) k ∝ exp(C·k^13·H^9)`,
which absorbs `k^12·H^5`. The cumulative-cost alternative
(`cost_s ≈ |Γ_s|²`, `|Γ_s| ≤ |Γ₀| + s·step`) is bounded
generically in `cum_sq_sum448` (exponent `k^16·H^7` after
substitution — incompatible with `Vol442`), and
`quad_rec448` is the conditional doubly-exponential recursion
that *would* follow from a lower-bound recursion
`R_{s+1} ≥ c·R_s²` — a hypothesis the upper-bound sampler
statement does **not** supply.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub440Config

namespace Erdos787Analytic.Sub450RankStep

set_option maxHeartbeats 800000

/-! ## §0. Audits: `r` and `kk` -/

/-- The choice `u = 1/(100r)`, `ζ = ε/(1000r)` and the budget
`m ≤ 24000000·p·r²/ε + 2`, verbatim
(`SamplerAssembly.exists_moment_param_a5_bounded_simplified`,
`SamplerAssembly.lean:4652-4666`, via
`Sub443Sampler.audit_moment_a5_bounded_simplified442`). -/
theorem rand448_audit {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  Sub443Sampler.audit_moment_a5_bounded_simplified442 hp hε hr

/-- `r` is independent of any ambient Bohr set: the same `m` works
for every `Γ` (the existential statement does not mention `Γ`).
In particular no hypothesis `r = Γ.card` is present or forced. -/
theorem rand448_independent_of_gamma {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (Γ : Finset (AddChar G ℂ))
    {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  rand448_audit hp hε hr

/-- `kk` audit (Sub317/Sub311): `LpSampling267` at the proved
absolute constant `C0268 = 4096001`
(`Sub317Sampling.lpSampling267_proved268`,
`Sub317Sampling.lean:1905-1907`); by its definition
(`Sub311SsP.lean:375-388`) `kk` is the tuple length in
`∀ a b : Fin kk → G`, with budget
`C0·p·kk²·log(2K)/epsp² + 1 ≤ Dexp` — the same depth role as `r`. -/
theorem kk448_audit317 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    {A L : Finset G} (p epsp K Dexp : ℝ) (kk : ℕ) :
    Erdos787Analytic.Sub311SsP.LpSampling267 (Γ₀ := Γ₀) (ρ := ρ)
      (A := A) (L := L) p epsp K Sub317Sampling.C0268 Dexp kk :=
  Sub317Sampling.lpSampling267_proved268 p epsp K Dexp kk

/-- The Sub317 density budget formula
(`Sub439C2Audit.dex317438`, `Sub439C2Audit.lean:63-64`):
`Dexp317 = C0268·p·kk²·log(2K)/epsp² + 1`. -/
theorem dex317448_eq (p epsp K : ℝ) (kk : ℕ) :
    Sub439C2Audit.dex317438 p epsp K kk =
      Sub317Sampling.C0268 * p * (kk : ℝ) ^ 2 * Real.log (2 * K) /
        epsp ^ 2 + 1 :=
  rfl

/-! ## §1. The depth choice `depth448 ν` and its bound `O(H)` -/

theorem log_two_ge_half448 : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- `log₂ y = log y / log 2 ≤ 2·log y` for `log y ≥ 0`, since
`log 2 ≥ 1/2`. -/
theorem logb2_le_two_mul_log448 {y : ℝ} (hy : 0 ≤ Real.log y) :
    Real.logb 2 y ≤ 2 * Real.log y := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := by
    linarith [log_two_ge_half448]
  have heq : Real.logb 2 y = Real.log y / Real.log 2 := rfl
  rw [heq, div_le_iff₀ hlog2pos]
  have hmul : Real.log y * (1 / 2) ≤ Real.log y * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_ge_half448 hy
  nlinarith [hmul]

/-- Minimal explicit depth: `⌈log₂(2/ν)⌉₊ + 1`. -/
noncomputable def depth448 (ν : ℝ) : ℕ :=
  ⌈Real.logb 2 (2 / ν)⌉₊ + 1

theorem depth448_ge_one (ν : ℝ) : 1 ≤ depth448 ν := by
  unfold depth448
  omega

/-- Depth spec: `2·(1/2)^depth448 ν ≤ ν` (the `hrν`/`hdecay2`
shape in `SamplerAssembly.lean:3913-3915` and
`Sub311SsP.lean:495`), cf.
`SamplerAssembly.exists_nat_two_mul_half_pow_le`
(`SamplerAssembly.lean:1240-1258`). -/
theorem depth448_spec {ν : ℝ} (hν : 0 < ν) :
    2 * (1 / 2 : ℝ) ^ depth448 ν ≤ ν := by
  have hlogb_le : Real.logb 2 (2 / ν) ≤ (depth448 ν : ℝ) := by
    have h1 : Real.logb 2 (2 / ν) ≤
        ((⌈Real.logb 2 (2 / ν)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.logb 2 (2 / ν)⌉₊ : ℝ)) ≤ (depth448 ν : ℝ) := by
      unfold depth448
      push_cast
      linarith
    exact le_trans h1 h2
  have h2r : (2 : ℝ) / ν ≤ (2 : ℝ) ^ depth448 ν := by
    calc (2 : ℝ) / ν = (2 : ℝ) ^ (Real.logb 2 (2 / ν)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ (depth448 ν : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogb_le
      _ = (2 : ℝ) ^ depth448 ν := by rw [Real.rpow_natCast]
  have h22 : (2 : ℝ) ≤ ν * (2 : ℝ) ^ depth448 ν := by
    have h := (div_le_iff₀ hν).mp h2r
    rwa [mul_comm] at h
  calc 2 * (1 / 2 : ℝ) ^ depth448 ν = 2 / (2 : ℝ) ^ depth448 ν := by
        rw [div_pow, one_pow, mul_one_div]
    _ ≤ ν := by
        rw [div_le_iff₀ (by positivity)]
        exact h22

/-- Depth upper bound: `depth448 ν ≤ 2·log(2/ν) + 2` for
`0 < ν ≤ 2`. -/
theorem depth448_le {ν : ℝ} (hν : 0 < ν) (hν2 : ν ≤ 2) :
    (depth448 ν : ℝ) ≤ 2 * Real.log (2 / ν) + 2 := by
  have h2ν : (1 : ℝ) ≤ 2 / ν := by
    rw [le_div_iff₀ hν]
    linarith [hν2]
  have hlogbnn : 0 ≤ Real.logb 2 (2 / ν) :=
    Real.logb_nonneg (by norm_num) h2ν
  have hceil : ((⌈Real.logb 2 (2 / ν)⌉₊ : ℝ)) ≤
      Real.logb 2 (2 / ν) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hlogbnn)
  have hlognn : 0 ≤ Real.log (2 / ν) := Real.log_nonneg h2ν
  have hlogble : Real.logb 2 (2 / ν) ≤ 2 * Real.log (2 / ν) :=
    logb2_le_two_mul_log448 hlognn
  unfold depth448
  push_cast
  linarith [hceil, hlogble]

/-- The A.5 threshold `ν = ε·√(α₁α₂)/64`
(`SamplerAssembly.lean:3913-3915`). -/
noncomputable def nu448 (ε α1 α2 : ℝ) : ℝ :=
  ε * Real.sqrt (α1 * α2) / 64

theorem nu448_pos {ε α1 α2 : ℝ} (hε : 0 < ε)
    (hα1 : 0 < α1) (hα2 : 0 < α2) : 0 < nu448 ε α1 α2 := by
  have hspos : 0 < Real.sqrt (α1 * α2) :=
    Real.sqrt_pos.mpr (mul_pos hα1 hα2)
  unfold nu448
  exact div_pos (mul_pos hε hspos) (by norm_num)

theorem nu448_le_two {ε α1 α2 : ℝ} (hε1 : ε ≤ 1)
    (hα1pos : 0 < α1) (hα2pos : 0 < α2)
    (hα1le : α1 ≤ 1) (hα2le : α2 ≤ 1) :
    nu448 ε α1 α2 ≤ 2 := by
  have hprodle : α1 * α2 ≤ 1 := by
    have h := mul_le_mul hα1le hα2le hα2pos.le
      (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hs_le : Real.sqrt (α1 * α2) ≤ 1 := by
    calc Real.sqrt (α1 * α2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt hprodle
      _ = 1 := Real.sqrt_one
  have hεs : ε * Real.sqrt (α1 * α2) ≤ 1 := by
    have h := mul_le_mul hε1 hs_le (Real.sqrt_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  unfold nu448
  linarith [hεs]

/-- `log (2/ν) ≤ 5100·H` for `ν = nu448 ε α₁ α₂`, from
`ε⁻¹ ≤ 9216·k²` and `αᵢ ≥ exp(-5000·H)`. -/
theorem log_two_div_nu448_le {k : ℕ} {ε α1 α2 : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε)
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hα1pos : 0 < α1) (hα2pos : 0 < α2)
    (hα1exp : Real.exp (-(5000 * H442 k)) ≤ α1)
    (hα2exp : Real.exp (-(5000 * H442 k)) ≤ α2) :
    Real.log (2 / nu448 ε α1 α2) ≤ 5100 * H442 k := by
  have hKposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hlogkH : Real.log (k : ℝ) ≤ H442 k := log_le_H442 (by omega)
  have hα1log : -(5000 * H442 k) ≤ Real.log α1 := by
    have h := Real.log_le_log (Real.exp_pos _) hα1exp
    rwa [Real.log_exp] at h
  have hα2log : -(5000 * H442 k) ≤ Real.log α2 := by
    have h := Real.log_le_log (Real.exp_pos _) hα2exp
    rwa [Real.log_exp] at h
  have hlog9216 : Real.log 9216 ≤ 14 := by
    have h1 : Real.log (9216 : ℝ) ≤ Real.log ((2 : ℝ) ^ 14) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [h1, log_two_le_one442]
  have hlogεinv : Real.log ε⁻¹ ≤ 14 + 2 * H442 k := by
    have h1 : Real.log ε⁻¹ ≤ Real.log (9216 * (k : ℝ) ^ 2) :=
      Real.log_le_log (inv_pos.mpr hε) hεinv
    have heq : Real.log (9216 * (k : ℝ) ^ 2) =
        Real.log 9216 + 2 * Real.log (k : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hKposR.ne'),
        Real.log_pow]
      push_cast
      ring
    rw [heq] at h1
    linarith [h1, hlog9216, hlogkH]
  have hspos : 0 < Real.sqrt (α1 * α2) :=
    Real.sqrt_pos.mpr (mul_pos hα1pos hα2pos)
  have h2νeq : 2 / nu448 ε α1 α2 = 128 / (ε * Real.sqrt (α1 * α2)) := by
    unfold nu448
    field_simp [hε.ne', hspos.ne']
    ring
  have hlogs : Real.log (Real.sqrt (α1 * α2)) =
      (Real.log α1 + Real.log α2) / 2 := by
    rw [Real.log_sqrt (mul_nonneg hα1pos.le hα2pos.le),
      Real.log_mul hα1pos.ne' hα2pos.ne']
  have hlog128 : Real.log 128 ≤ 7 := by
    have h1 : Real.log (128 : ℝ) ≤ Real.log ((2 : ℝ) ^ 7) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [h1, log_two_le_one442]
  have hlogε : -Real.log ε ≤ 14 + 2 * H442 k := by
    rwa [← Real.log_inv]
  rw [h2νeq, Real.log_div (by norm_num)
    (mul_ne_zero hε.ne' hspos.ne'),
    Real.log_mul hε.ne' hspos.ne']
  linarith [hlog128, hlogε, hlogs.le, hα1log, hα2log, hH1]

/-- **Depth bound `r ≤ 11000·H`** for the minimal depth at
`ν = ε√(α₁α₂)/64` (the `r` of `exists_moment_param_a5` /
`hrν`). -/
theorem depth448_nu_le448 {k : ℕ} {ε α1 α2 : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hα1pos : 0 < α1) (hα2pos : 0 < α2)
    (hα1le : α1 ≤ 1) (hα2le : α2 ≤ 1)
    (hα1exp : Real.exp (-(5000 * H442 k)) ≤ α1)
    (hα2exp : Real.exp (-(5000 * H442 k)) ≤ α2) :
    (depth448 (nu448 ε α1 α2) : ℝ) ≤ 11000 * H442 k := by
  have hlog := log_two_div_nu448_le hk hε hεinv hα1pos hα2pos
    hα1exp hα2exp
  have hle := depth448_le (nu448_pos hε hα1pos hα2pos)
    (nu448_le_two hε1 hα1pos hα2pos hα1le hα2le)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  linarith [hle, hlog, hH1]

/-! ## §2. The moment exponent bounds `p ≤ 70000·k·H` -/

/-- A.5 exponent `p₀ = ⌈log(2/α₁)⌉₊` (`SamplerAssembly.lean:3901`,
`4670`): `1 ≤ p₀` and `(p₀:ℝ) ≤ 5100·H` for
`α₁ ∈ [exp(-5000H), 1]`. -/
theorem pA5_ceil_le448 {k : ℕ} {α : ℝ}
    (hαpos : 0 < α) (hαle : α ≤ 1)
    (hαexp : Real.exp (-(5000 * H442 k)) ≤ α) :
    1 ≤ ⌈Real.log (2 / α)⌉₊ ∧
      ((⌈Real.log (2 / α)⌉₊ : ℝ)) ≤ 5100 * H442 k := by
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hαlog : -(5000 * H442 k) ≤ Real.log α := by
    have h := Real.log_le_log (Real.exp_pos _) hαexp
    rwa [Real.log_exp] at h
  have hlogαinv : Real.log α⁻¹ ≤ 5000 * H442 k := by
    rw [Real.log_inv]
    linarith [hαlog]
  have h2α : (1 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]
    linarith [hαle]
  have hlognn : 0 ≤ Real.log (2 / α) := Real.log_nonneg h2α
  have heq : Real.log (2 / α) = Real.log 2 + Real.log α⁻¹ := by
    rw [Real.log_div (by norm_num) hαpos.ne', Real.log_inv]
    ring
  have hceil : ((⌈Real.log (2 / α)⌉₊ : ℝ)) ≤
      Real.log (2 / α) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hlognn)
  have hlogpos : 0 < Real.log (2 / α) := by
    refine Real.log_pos ?_
    rw [one_lt_div hαpos]
    linarith [hαle]
  refine ⟨Nat.ceil_pos.mpr hlogpos, ?_⟩
  linarith [hceil, heq.le, hlogαinv, log_two_le_one442, hH1]

/-- Graph-induction exponent (Sub441 `two_sided438` shape,
`Sub441GraphInd.lean:865-869`): for `B ≤ exp(5000·H)` there is an
even `p` with `((4B)^k)³ ≤ 2^p` and `(p:ℝ) ≤ 70000·k·H`
(minimal choice `p = 2·⌈log₂ L⌉₊`, `L = ((4B)^k)³`). -/
theorem p441_exists448 {k : ℕ} {B : ℝ} (hk : 2 ≤ k)
    (hB1 : 1 ≤ B) (hBexp : B ≤ Real.exp (5000 * H442 k)) :
    ∃ p : ℕ, Even p ∧ ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
      (p : ℝ) ≤ 70000 * (k : ℝ) * H442 k := by
  have hKposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hKnn : (0 : ℝ) ≤ (k : ℝ) := hKposR.le
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := by linarith [hH1]
  have hBpos : (0 : ℝ) < B := by linarith [hB1]
  have h4B1 : (1 : ℝ) ≤ 4 * B := by linarith [hB1]
  have hlog4B_le : Real.log (4 * B) ≤ 5000 * H442 k + 2 := by
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h1 : Real.log (4 : ℝ) ≤ Real.log ((2 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [h1, log_two_le_one442]
    have hlogB : Real.log B ≤ 5000 * H442 k := by
      have h := Real.log_le_log hBpos hBexp
      rwa [Real.log_exp] at h
    rw [Real.log_mul (by norm_num) hBpos.ne']
    linarith [hlog4, hlogB]
  have hlog4Bnn : 0 ≤ Real.log (4 * B) := Real.log_nonneg h4B1
  have hlogL_eq : Real.log (((4 * B) ^ k) ^ 3) =
      3 * ((k : ℝ) * Real.log (4 * B)) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hLpos : (0 : ℝ) < ((4 * B) ^ k) ^ 3 := by positivity
  have hL1 : (1 : ℝ) ≤ ((4 * B) ^ k) ^ 3 :=
    one_le_pow₀ (one_le_pow₀ h4B1)
  have hlogLnn : 0 ≤ Real.log (((4 * B) ^ k) ^ 3) :=
    Real.log_nonneg hL1
  have hKleKH : (k : ℝ) ≤ (k : ℝ) * H442 k := by
    have h := mul_le_mul_of_nonneg_left hH1 hKnn
    simpa using h
  have hlogb_le : Real.logb 2 (((4 * B) ^ k) ^ 3) ≤
      30012 * (k : ℝ) * H442 k := by
    have h1 := logb2_le_two_mul_log448 hlogLnn
    have hKlog : (k : ℝ) * Real.log (4 * B) ≤
        (k : ℝ) * (5000 * H442 k + 2) :=
      mul_le_mul_of_nonneg_left hlog4B_le hKnn
    calc Real.logb 2 (((4 * B) ^ k) ^ 3)
        ≤ 2 * Real.log (((4 * B) ^ k) ^ 3) := h1
      _ ≤ 30012 * (k : ℝ) * H442 k := by
          rw [hlogL_eq]
          linarith [hKlog, hKleKH]
  set q : ℕ := ⌈Real.logb 2 (((4 * B) ^ k) ^ 3)⌉₊ with hqdef
  have hlogbnn : 0 ≤ Real.logb 2 (((4 * B) ^ k) ^ 3) :=
    Real.logb_nonneg (by norm_num) hL1
  have hq_ge : Real.logb 2 (((4 * B) ^ k) ^ 3) ≤ (q : ℝ) :=
    Nat.le_ceil _
  have hKH1 : (1 : ℝ) ≤ (k : ℝ) * H442 k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ k)) hH1
  have hq_le : (q : ℝ) ≤ 30013 * (k : ℝ) * H442 k := by
    have hceil : (q : ℝ) ≤ Real.logb 2 (((4 * B) ^ k) ^ 3) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hlogbnn)
    linarith [hceil, hlogb_le, hKH1]
  refine ⟨2 * q, ⟨q, by ring⟩, ?_, ?_⟩
  · have h2q : ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ q := by
      calc ((4 * B) ^ k) ^ 3
          = (2 : ℝ) ^ (Real.logb 2 (((4 * B) ^ k) ^ 3)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hLpos).symm
        _ ≤ (2 : ℝ) ^ (q : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_ge
        _ = (2 : ℝ) ^ q := by rw [Real.rpow_natCast]
    have hsq : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by
      rw [mul_comm 2 q, pow_mul]
    rw [hsq]
    calc ((4 * B) ^ k) ^ 3 ≤ (2 : ℝ) ^ q := h2q
      _ ≤ ((2 : ℝ) ^ q) ^ 2 := by
          rw [pow_two]
          exact le_mul_of_one_le_left
            (pow_nonneg (by norm_num) q)
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · have heqcast : (((2 * q : ℕ)) : ℝ) = 2 * (q : ℝ) := by simp
    rw [heqcast]
    have hKHnn : (0 : ℝ) ≤ (k : ℝ) * H442 k :=
      mul_nonneg hKnn hHnn
    linarith [hq_le, hKHnn]

/-- The A.5 exponent also satisfies `(p₀:ℝ) ≤ 70000·k·H`
(`5100·H ≤ 5100·k·H` for `k ≥ 1`). -/
theorem pA5_le70000448 {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hαpos : 0 < α) (hαle : α ≤ 1)
    (hαexp : Real.exp (-(5000 * H442 k)) ≤ α) :
    ((⌈Real.log (2 / α)⌉₊ : ℝ)) ≤ 70000 * (k : ℝ) * H442 k := by
  have hHnn : (0 : ℝ) ≤ H442 k := by
    have h := H442_ge_one k
    linarith
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hHle : H442 k ≤ (k : ℝ) * H442 k := by
    have h := mul_le_mul_of_nonneg_left hHnn (by norm_num : (0 : ℝ) ≤ 1)
    have h2 := mul_le_mul_of_nonneg_right hK1 hHnn
    simpa using h2
  have h0 := (pA5_ceil_le448 hαpos hαle hαexp).2
  have hKHnn : (0 : ℝ) ≤ (k : ℝ) * H442 k :=
    mul_nonneg (by exact_mod_cast Nat.zero_le k) hHnn
  linarith [h0, hHle, hKHnn]

/-! ## §3. RankStep448: the `m`-budget in `RankStep442` form -/

/-- `H442 k ≤ k²` for `k ≥ 2` (via `log(2k) ≤ 2k - 1 ≤ k² - 1`). -/
theorem H442_le_mul_sq448 {k : ℕ} (hk : 2 ≤ k) :
    H442 k ≤ (k : ℝ) ^ 2 := by
  have hK2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKposR : (0 : ℝ) < (k : ℝ) := by linarith [hK2]
  have hlog : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos (by norm_num) hKposR)
  unfold H442
  nlinarith [hlog, mul_nonneg hKposR.le (show (0 : ℝ) ≤ (k : ℝ) - 2 by linarith [hK2])]

/-- Pure arithmetic core: `24000000·p·r²·εinv + 2 ≤ C·K⁵·H²`
with `C = 24000000·70000·11000²·9216 + 2`, from
`p ≤ 70000·K·H`, `r ≤ 11000·H`, `εinv ≤ 9216·K²`, `H ≤ K²`. -/
theorem rankBd_core448 {K H p r εinv : ℝ}
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hHle : H ≤ K ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ 70000 * K * H)
    (hr0 : 0 ≤ r) (hr : r ≤ 11000 * H)
    (he0 : 0 ≤ εinv) (he : εinv ≤ 9216 * K ^ 2) :
    24000000 * p * r ^ 2 * εinv + 2 ≤
      (24000000 * 70000 * 11000 ^ 2 * 9216 + 2) * K ^ 5 * H ^ 2 := by
  have hKnn : (0 : ℝ) ≤ K := by linarith [hK]
  have hHnn : (0 : ℝ) ≤ H := by linarith [hH]
  have hb1 : (0 : ℝ) ≤ (70000 * K * H) * (11000 * H) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKnn) hHnn)
      (pow_nonneg (mul_nonneg (by norm_num) hHnn) 2)
  have hprod : p * r ^ 2 * εinv ≤
      (70000 * K * H) * (11000 * H) ^ 2 * (9216 * K ^ 2) := by
    have h1 : p * r ^ 2 ≤ (70000 * K * H) * (11000 * H) ^ 2 :=
      mul_le_mul hp (pow_le_pow_left₀ hr0 hr 2)
        (pow_nonneg hr0 2)
        (mul_nonneg (mul_nonneg (by norm_num) hKnn) hHnn)
    exact mul_le_mul h1 he he0 hb1
  have heq1 : 24000000 * p * r ^ 2 * εinv + 2 ≤
      24000000 * ((70000 * K * H) * (11000 * H) ^ 2 *
        (9216 * K ^ 2)) + 2 := by
    have h := mul_le_mul_of_nonneg_left hprod
      (show (0 : ℝ) ≤ 24000000 by norm_num)
    linarith [h]
  have heq2 : 24000000 * ((70000 * K * H) * (11000 * H) ^ 2 *
        (9216 * K ^ 2)) =
      (24000000 * 70000 * 11000 ^ 2 * 9216) * (K ^ 3 * H ^ 3) := by
    ring
  rw [heq2] at heq1
  have hmono : K ^ 3 * H ^ 3 ≤ K ^ 5 * H ^ 2 := by
    calc K ^ 3 * H ^ 3 = (K ^ 3 * H ^ 2) * H := by ring
      _ ≤ (K ^ 3 * H ^ 2) * K ^ 2 :=
          mul_le_mul_of_nonneg_left hHle
            (mul_nonneg (pow_nonneg hKnn 3) (pow_nonneg hHnn 2))
      _ = K ^ 5 * H ^ 2 := by ring
  have hX1 : (1 : ℝ) ≤ K ^ 5 * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hH)
  have hcoefnn : (0 : ℝ) ≤ 24000000 * 70000 * 11000 ^ 2 * 9216 := by
    positivity
  calc 24000000 * p * r ^ 2 * εinv + 2
      ≤ (24000000 * 70000 * 11000 ^ 2 * 9216) * (K ^ 3 * H ^ 3) + 2 :=
        heq1
    _ ≤ (24000000 * 70000 * 11000 ^ 2 * 9216) * (K ^ 5 * H ^ 2) +
          2 * (K ^ 5 * H ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hmono hcoefnn
        linarith [h, hX1]
    _ = (24000000 * 70000 * 11000 ^ 2 * 9216 + 2) * K ^ 5 * H ^ 2 := by
        ring

/-- **RankStep448 (budget form).** The A.5 budget
`24000000·p·r²/ε + 2` satisfies `RankStep442 C k` with the
explicit `C = 24000000·70000·11000²·9216 + 2`, under
`ε⁻¹ ≤ 9216·k²`, `p ≤ 70000·k·H`, `r ≤ 11000·H`. -/
theorem rankBd_le_rankStep448 {k : ℕ} {p : ℕ} {ε : ℝ} {r : ℕ}
    (hk : 2 ≤ k) (hε : 0 < ε)
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hp_le : (p : ℝ) ≤ 70000 * (k : ℝ) * H442 k)
    (hr_le : (r : ℝ) ≤ 11000 * H442 k) :
    RankStep442 (24000000 * 70000 * 11000 ^ 2 * 9216 + 2) k
      (24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2) := by
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hcore := rankBd_core448 hK1 (H442_ge_one k)
    (H442_le_mul_sq448 hk) (Nat.cast_nonneg p) hp_le
    (Nat.cast_nonneg r) hr_le (inv_nonneg.mpr hε.le) hεinv
  have heq : 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 =
      24000000 * (p : ℝ) * (r : ℝ) ^ 2 * ε⁻¹ + 2 := by
    rw [div_eq_mul_inv]
  rw [heq]
  exact hcore

/-- **`rankstep448442`**: there is a sample size `m ≥ 1` meeting
the A.5 budget at `u = 1/(100r)`, `ζ = ε/(1000r)` and satisfying
`RankStep442 C k (m:ℝ)` with
`C = 24000000·70000·11000²·9216 + 2`. -/
theorem rankstep448442 {k : ℕ} {p : ℕ} {ε : ℝ} {r : ℕ}
    (hk : 2 ≤ k) (hp : 1 ≤ p) (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ))
    (hεinv : ε⁻¹ ≤ 9216 * (k : ℝ) ^ 2)
    (hp_le : (p : ℝ) ≤ 70000 * (k : ℝ) * H442 k)
    (hr_le : (r : ℝ) ≤ 11000 * H442 k) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      RankStep442 (24000000 * 70000 * 11000 ^ 2 * 9216 + 2) k (m : ℝ) ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p := by
  obtain ⟨m, hm1, hmle, hbudget⟩ := rand448_audit hp hε hr
  refine ⟨m, hm1, hmle, ?_, hbudget⟩
  exact le_trans hmle
    (rankBd_le_rankStep448 hk hε hεinv hp_le hr_le)

/-- The actual Gain442 rank increment is `+1`
(`Sub443Sampler.Gain442`, lines 346-349), dominated by
`rankBd442 ≥ 2` (`Sub443Sampler.rankBd442_ge_two442`): the
`m`-budget over-estimates the rank step, it does not equal it. -/
theorem insert_card_le_add_rankBd448 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {Γ : Finset (AddChar G ℂ)}
    {χ : AddChar G ℂ} {p ε : ℝ} {r : ℕ}
    (hp : 0 ≤ p) (hε : 0 < ε) :
    ((insert χ Γ).card : ℝ) ≤
      (Γ.card : ℝ) + Sub443Sampler.rankBd442 p ε r := by
  have h1 : ((insert χ Γ).card : ℝ) ≤ (Γ.card : ℝ) + 1 := by
    have h := Finset.card_insert_le χ Γ
    have hR : (((insert χ Γ).card : ℝ)) ≤
        (((Γ.card + 1 : ℕ)) : ℝ) := by exact_mod_cast h
    push_cast at hR
    exact hR
  have h2 := Sub443Sampler.rankBd442_ge_two442 hp hε r
  linarith [h1, h2]

/-! ## §4. Vol448: dilate-halving cost model -/

/-- **`vol448`**: modulo the dilate-halving cost hypothesis
`cost_n ≤ rank_n·(Cρ·H + 2n)` (i.e. `log(1/ρ_n) ≤ Cρ·H + 2n`
from `ρ_n ≥ ρ₀·4^{-n}`), `RankStep442 Crank`,
`steps ≤ Csteps·k²·H`, and the initial carrier bound, the
terminal size is `≥ N·α·exp(-C448c·k^12·H^5)` with
`C448c = Cinit + 1 + (Crank·Csteps·Cρ + 2·Crank·Csteps²) + 1`.
The summed cost is `O(k^7·H^4 + k^9·H^4)`, absorbed by
`k^12·H^5`; cf. Sub447 `vol442` (cost model `cost_n ≤ rank_n²`). -/
theorem vol448 (Cinit Csteps Crank Cρ : ℝ)
    (hCi : 0 ≤ Cinit) (hCs : 0 ≤ Csteps) (hCr : 0 ≤ Crank)
    (hCρ : 0 ≤ Cρ) :
    ∃ C448c : ℝ, 0 < C448c ∧
      ∀ {k N : ℕ} [NeZero N] {α : ℝ}
        {msize costseq rankseq : ℕ → ℝ} {steps : ℕ},
        2 ≤ k → 0 < α →
        ((N : ℝ) * α * Real.exp (-(Cinit * (H442 k) ^ 2)) ≤ msize 0) →
        (∀ n, Real.exp (-(costseq n)) * msize n ≤ msize (n + 1)) →
        (∀ n, 0 ≤ costseq n) →
        (∀ n, 0 ≤ rankseq n) →
        (∀ n, costseq n ≤ rankseq n * (Cρ * H442 k + 2 * (n : ℝ))) →
        (∀ n, RankStep442 Crank k (rankseq n)) →
        ((steps : ℝ) ≤ Csteps * (k : ℝ) ^ 2 * H442 k) →
        ∀ n ≤ steps,
          (N : ℝ) * α *
            Real.exp (-(C448c * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤ msize n := by
  refine ⟨Cinit + 1 + (Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) + 1,
    ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ Crank * Csteps * Cρ :=
      mul_nonneg (mul_nonneg hCr hCs) hCρ
    have h2 : (0 : ℝ) ≤ 2 * Crank * Csteps ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCr) (sq_nonneg _)
    linarith [hCi, h1, h2]
  · intro k N _ α msize costseq rankseq steps hk2 hαpos hInit hstep
      hcostnn hranknn hcostle hrank hsteps n hnsteps
    set H : ℝ := H442 k with hHdef
    set K : ℝ := (k : ℝ) with hKdef
    have hk1 : (1 : ℝ) ≤ K := by
      rw [hKdef]
      exact_mod_cast (by omega : 1 ≤ k)
    have hkposR : (0 : ℝ) < K := by linarith
    have hH1 : 1 ≤ H := H442_ge_one k
    have hHnn : 0 ≤ H := by linarith
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hX1 : (1 : ℝ) ≤ K ^ 12 * H ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ hH1)
    have hXnn : (0 : ℝ) ≤ K ^ 12 * H ^ 5 := by linarith [hX1]
    have hH2X : H ^ 2 ≤ K ^ 12 * H ^ 5 := by
      have h1 : H ^ 2 ≤ H ^ 5 :=
        pow_le_pow_right₀ hH1 (by norm_num)
      have h2 : H ^ 5 ≤ K ^ 12 * H ^ 5 :=
        le_mul_of_one_le_left (pow_nonneg hHnn 5) (one_le_pow₀ hk1)
      exact le_trans h1 h2
    have hinitX : (N : ℝ) * α *
        Real.exp (-((Cinit + 1) * (K ^ 12 * H ^ 5))) ≤ msize 0 := by
      refine le_trans ?_ hInit
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
      apply Real.exp_le_exp.mpr
      have hc1 : Cinit * (H ^ 2) ≤ Cinit * (K ^ 12 * H ^ 5) :=
        mul_le_mul_of_nonneg_left hH2X hCi
      have heq : (Cinit + 1) * (K ^ 12 * H ^ 5) =
          Cinit * (K ^ 12 * H ^ 5) + (K ^ 12 * H ^ 5) := by ring
      linarith [hc1, hXnn, heq.le]
    have hmsize0nn : 0 ≤ msize 0 :=
      le_trans (mul_nonneg (mul_nonneg hNnn hαpos.le)
        (Real.exp_pos _).le) hInit
    -- Uniform per-step cost bound on `i ≤ steps`.
    have hrankbnn : (0 : ℝ) ≤ Crank * K ^ 5 * H ^ 2 :=
      mul_nonneg (mul_nonneg hCr (pow_nonneg hkposR.le 5))
        (pow_nonneg hHnn 2)
    set cb : ℝ := (Crank * K ^ 5 * H ^ 2) *
      (Cρ * H + 2 * (Csteps * K ^ 2 * H)) with hcbdef
    have hfacnn : (0 : ℝ) ≤ Cρ * H + 2 * (Csteps * K ^ 2 * H) :=
      add_nonneg (mul_nonneg hCρ hHnn)
        (mul_nonneg (by norm_num)
          (mul_nonneg (mul_nonneg hCs (pow_nonneg hkposR.le 2)) hHnn))
    have hcbnn : (0 : ℝ) ≤ cb := mul_nonneg hrankbnn hfacnn
    have hcostb : ∀ i, i ≤ steps → costseq i ≤ cb := by
      intro i hi
      have hr : rankseq i ≤ Crank * K ^ 5 * H ^ 2 := hrank i
      have hiR : (i : ℝ) ≤ (steps : ℝ) := by exact_mod_cast hi
      have hfac : Cρ * H + 2 * (i : ℝ) ≤
          Cρ * H + 2 * (Csteps * K ^ 2 * H) := by
        have h2i : 2 * (i : ℝ) ≤ 2 * (Csteps * K ^ 2 * H) :=
          mul_le_mul_of_nonneg_left (le_trans hiR hsteps) (by norm_num)
        linarith [h2i]
      have hfacsmallnn : (0 : ℝ) ≤ Cρ * H + 2 * (i : ℝ) :=
        add_nonneg (mul_nonneg hCρ hHnn)
          (mul_nonneg (by norm_num) (Nat.cast_nonneg i))
      exact le_trans (hcostle i)
        (mul_le_mul hr hfac hfacsmallnn hrankbnn)
    have hsumcb : ∑ i ∈ Finset.range n, costseq i ≤ (n : ℝ) * cb := by
      calc ∑ i ∈ Finset.range n, costseq i
          ≤ ∑ _i ∈ Finset.range n, cb :=
            Finset.sum_le_sum fun i hi =>
              hcostb i (le_trans
                (Nat.le_of_lt (Finset.mem_range.mp hi)) hnsteps)
        _ = (n : ℝ) * cb := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmono1 : K ^ 7 * H ^ 4 ≤ K ^ 12 * H ^ 5 :=
      mul_le_mul (pow_le_pow_right₀ hk1 (by norm_num))
        (pow_le_pow_right₀ hH1 (by norm_num))
        (pow_nonneg hHnn 4) (pow_nonneg hkposR.le 12)
    have hmono2 : K ^ 9 * H ^ 4 ≤ K ^ 12 * H ^ 5 :=
      mul_le_mul (pow_le_pow_right₀ hk1 (by norm_num))
        (pow_le_pow_right₀ hH1 (by norm_num))
        (pow_nonneg hHnn 4) (pow_nonneg hkposR.le 12)
    have hA : (0 : ℝ) ≤ Crank * Csteps * Cρ :=
      mul_nonneg (mul_nonneg hCr hCs) hCρ
    have hB : (0 : ℝ) ≤ 2 * Crank * Csteps ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCr) (sq_nonneg _)
    have hsumterm : ∑ i ∈ Finset.range n, costseq i ≤
        (Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) *
          (K ^ 12 * H ^ 5) := by
      calc ∑ i ∈ Finset.range n, costseq i ≤ (n : ℝ) * cb := hsumcb
        _ ≤ (steps : ℝ) * cb :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnsteps) hcbnn
        _ ≤ (Csteps * K ^ 2 * H) * cb :=
            mul_le_mul_of_nonneg_right hsteps hcbnn
        _ = Crank * Csteps * Cρ * (K ^ 7 * H ^ 4) +
              2 * Crank * Csteps ^ 2 * (K ^ 9 * H ^ 4) := by
            rw [hcbdef]
            ring
        _ ≤ Crank * Csteps * Cρ * (K ^ 12 * H ^ 5) +
              2 * Crank * Csteps ^ 2 * (K ^ 12 * H ^ 5) := by
            have t1 := mul_le_mul_of_nonneg_left hmono1 hA
            have t2 := mul_le_mul_of_nonneg_left hmono2 hB
            linarith [t1, t2]
        _ = (Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) *
              (K ^ 12 * H ^ 5) := by ring
    have hiter := iter_exp442 (s := msize) (c := costseq)
      (s0 := msize 0) hcostnn hstep rfl n
    have hC448cX : (Cinit + 1 +
          (Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) + 1) *
          (K ^ 12 * H ^ 5) =
        (Cinit + 1) * (K ^ 12 * H ^ 5) +
          (Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) *
            (K ^ 12 * H ^ 5) + (K ^ 12 * H ^ 5) := by ring
    calc (N : ℝ) * α *
          Real.exp (-((Cinit + 1 +
            (Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) + 1) *
            K ^ 12 * H ^ 5))
        ≤ (N : ℝ) * α *
            Real.exp (-(((Cinit + 1) * (K ^ 12 * H ^ 5)) +
              ((Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) *
                (K ^ 12 * H ^ 5)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNnn hαpos.le)
          apply Real.exp_le_exp.mpr
          linarith [hC448cX.le, hXnn]
      _ = ((N : ℝ) * α *
              Real.exp (-((Cinit + 1) * (K ^ 12 * H ^ 5)))) *
            Real.exp (-((Crank * Csteps * Cρ +
              2 * Crank * Csteps ^ 2) * (K ^ 12 * H ^ 5))) := by
          rw [show -(((Cinit + 1) * (K ^ 12 * H ^ 5)) +
                ((Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) *
                  (K ^ 12 * H ^ 5))) =
              -((Cinit + 1) * (K ^ 12 * H ^ 5)) +
                -((Crank * Csteps * Cρ + 2 * Crank * Csteps ^ 2) *
                  (K ^ 12 * H ^ 5)) by ring,
            Real.exp_add]
          ring
      _ ≤ msize 0 *
            Real.exp (-((Crank * Csteps * Cρ +
              2 * Crank * Csteps ^ 2) * (K ^ 12 * H ^ 5))) :=
          mul_le_mul_of_nonneg_right hinitX (Real.exp_pos _).le
      _ ≤ msize 0 * Real.exp (-(∑ i ∈ Finset.range n, costseq i)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hsumterm])) hmsize0nn
      _ ≤ msize n := hiter

/-- `vol448` conclusion is exactly Sub447 `Vol442`
(`Sub447Scales.lean:563-566`): the `k^12·H^5` exponent is
unchanged, only the constant and the cost model differ. -/
theorem vol448_vol442448 {C α : ℝ} {k N m : ℕ}
    (h : (N : ℝ) * α *
      Real.exp (-(C * (k : ℝ) ^ 12 * (H442 k) ^ 5)) ≤ (m : ℝ)) :
    Vol442 C α k N m :=
  h

/-- Dom442 compatibility: Sub447 `dom442` at
`C442d = Cvol + Cγ + 10000`, threshold
`oneThirteenthThreshold C442d k ∝ exp(C·k^13·H^9)`, absorbs
the `k^12·H^5` volume exponent of `vol448` (via
`vol448_vol442448`). Wrapper of `Sub447Scales.dom442`. -/
theorem dom448_of_vol442448 (Cγ Cvol : ℝ) (hCγ : 0 ≤ Cγ)
    (hCvol : 0 ≤ Cvol) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ {k N : ℕ} [NeZero N] {X' : Fin k → Finset (ZMod N)}
        {γ : Fin k → ℝ} {α : ℝ} {m : ℕ},
        2 ≤ k → 0 < m → (∀ i, m ≤ (X' i).card) →
        Vol442 Cvol α k N m →
        1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
        (∀ j, Real.exp (-Cγ * H442 k) ≤ γ j) →
        oneThirteenthThreshold Cd k ≤ (N : ℝ) →
        Dom438 X' γ m :=
  dom442 Cγ Cvol hCγ hCvol

/-! ## §5. Obstruction bookkeeping (conditional / wrong-model) -/

/-- Cumulative rank: `R_{s+1} ≤ R_s + D` gives
`R_s ≤ R_0 + s·D`. -/
theorem cum_rank_le448 {R : ℕ → ℝ} {D : ℝ}
    (h : ∀ s, R (s + 1) ≤ R s + D) :
    ∀ s, R s ≤ R 0 + (s : ℝ) * D := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
      calc R (s + 1) ≤ R s + D := h s
        _ ≤ (R 0 + (s : ℝ) * D) + D := by linarith [ih]
        _ = R 0 + ((s + 1 : ℕ) : ℝ) * D := by push_cast; ring

/-- Cumulative-square cost model: `Σ_{i<steps} R_i² ≤
steps·(R₀ + steps·D)²`. With `R₀ = O(H)`, `D = O(k⁵H²)`,
`steps = O(k²H)` this is the `k^16·H^7` exponent — the model
under which `Vol442` (`k^12·H^5`) would **not** follow. -/
theorem cum_sq_sum448 {R : ℕ → ℝ} {D : ℝ} {steps : ℕ}
    (hRnn : ∀ s, 0 ≤ R s) (hstep : ∀ s, R (s + 1) ≤ R s + D)
    (hR0nn : 0 ≤ R 0) (hDnn : 0 ≤ D) :
    ∑ i ∈ Finset.range steps, (R i) ^ 2 ≤
      (steps : ℝ) * (R 0 + (steps : ℝ) * D) ^ 2 := by
  have hcum := cum_rank_le448 hstep
  calc ∑ i ∈ Finset.range steps, (R i) ^ 2
      ≤ ∑ _i ∈ Finset.range steps, (R 0 + (steps : ℝ) * D) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 : (i : ℝ) ≤ (steps : ℝ) := by
          exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hi)
        have hRi : R i ≤ R 0 + (steps : ℝ) * D := by
          have hmul := mul_le_mul_of_nonneg_right hi1 hDnn
          linarith [hcum i, hmul]
        exact pow_le_pow_left₀ (hRnn i) hRi 2
    _ = (steps : ℝ) * (R 0 + (steps : ℝ) * D) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Conditional doubly-exponential recursion: **if** a rank
sequence satisfied the *lower-bound* recursion
`c·R_s² ≤ R_{s+1}` (`c > 0`), then
`(c·R₀)^{2^s} ≤ c·R_s` for all `s`. This hypothesis is not
supplied by the sampler: `exists_moment_param_a5_bounded_simplified`
bounds the chosen `m` **above**, and the Gain442 rank
increment is `≤ m`, so no such lower bound follows. -/
theorem quad_rec448 {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hRnn : ∀ s, 0 ≤ R s)
    (hrec : ∀ s, c * (R s) ^ 2 ≤ R (s + 1)) :
    ∀ s, (c * R 0) ^ (2 ^ s) ≤ c * R s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
      have h1 : (c * R s) ^ 2 ≤ c * R (s + 1) := by
        calc (c * R s) ^ 2 = c * (c * (R s) ^ 2) := by ring
          _ ≤ c * R (s + 1) :=
              mul_le_mul_of_nonneg_left (hrec s) hc.le
      have h2 : ((c * R 0) ^ (2 ^ s)) ^ 2 ≤ (c * R s) ^ 2 :=
        pow_le_pow_left₀
          (pow_nonneg (mul_nonneg hc.le (hRnn 0)) _) ih 2
      have heq : (c * R 0) ^ (2 ^ (s + 1)) =
          ((c * R 0) ^ (2 ^ s)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [heq]
      exact le_trans h2 h1

/-- Exponent comparison marking the cumulative-model gap:
`k^12·H^5 ≤ k^16·H^7` for `k ≥ 2` (so a `k^16·H^7` upper
bound does not imply the `Vol442` bound). -/
theorem mono_k12H5_le_k16H7_448 {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 12 * (H442 k) ^ 5 ≤ (k : ℝ) ^ 16 * (H442 k) ^ 7 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  exact mul_le_mul (pow_le_pow_right₀ hk1 (by norm_num))
    (pow_le_pow_right₀ hH1 (by norm_num))
    (pow_nonneg (by linarith [hH1] : (0 : ℝ) ≤ H442 k) 5)
    (pow_nonneg (by linarith [hk1] : (0 : ℝ) ≤ (k : ℝ)) 16)

#print axioms rand448_audit
#print axioms depth448_spec
#print axioms depth448_nu_le448
#print axioms p441_exists448
#print axioms rankstep448442
#print axioms vol448
#print axioms dom448_of_vol442448
#print axioms cum_sq_sum448
#print axioms quad_rec448

end Erdos787Analytic.Sub450RankStep
