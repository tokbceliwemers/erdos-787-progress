import Erdos787Analytic.Sub569Cost
import Erdos787Analytic.Sub569UyarWindows
import Erdos787Analytic.Sub565Weighteddef
import Erdos787Analytic.Sub562Rowcarrier
import Erdos787Analytic.TuranConflict

/- Num569: pure real/nat numerical inequalities for the 569 route
   (Workstream 2 of HANDOFF §B). Scratch file for the 569 route, not
   part of the main tree.

   Attribution / license note (Apache-2.0): this file uses/ adapts
   results from Ali Uyar's extract (Apache-2.0, Open Math Agents
   PR 67851, `Erdos787Beker.momentRankBudget_le`,
   `Erdos787Beker.graph_smoothing_cost`, `Erdos787Beker.smoothingLength`,
   `Erdos787Beker.momentRankBudget`), from `RootRelative569.newRank`
   (Cost569), and from the project's
   `Erdos787Analytic.Sub565Weighteddef.log_Dd_le181_498` and
   `Erdos787Analytic.Sub562Rowcarrier.d497`. Retain attribution on
   adoption; see HANDOFF.md provenance. -/
namespace RootNum569

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- `H = 1 + log (2k)`. -/
noncomputable def H569 (k : ℕ) : ℝ := 1 + Real.log (2 * (k : ℝ))
/-- Common log budget `L = 4000 H`. -/
noncomputable def L569 (k : ℕ) : ℝ := 4000 * H569 k
/-- `d₀ = 9216 k²` (Row tolerance denominator). -/
noncomputable def d0569 (k : ℕ) : ℝ := 9216 * (k : ℝ) ^ 2
/-- Even moment exponent `p = 2·⌈500000 · k · L⌉`. -/
noncomputable def p569 (k : ℕ) : ℕ := 2 * Nat.ceil (500000 * (k : ℝ) * L569 k)
/-- Rank ceiling `Δmax = 10^62 · k^8 · H^6` (kept at `10^62`; see report). -/
noncomputable def DeltaMax569 (k : ℕ) : ℝ := 10 ^ 62 * (k : ℝ) ^ 8 * (H569 k) ^ 6

/-- Initial density floor `α₀ = 1/(17·(Dd k)^4)` (Dd is ℝ-valued). -/
noncomputable def alpha0569 (k : ℕ) : ℝ := 1 / (17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4)
/-- C2 grid tolerance `εC = 1/(32 d₀)`. -/
noncomputable def epsC569 (k : ℕ) : ℝ := 1 / (32 * d0569 k)
/-- C2 grid moment scale `sC = (9216 k²)·(p+1)` (in ℕ). -/
def sC569 (k : ℕ) : ℕ := (9216 * k ^ 2) * (p569 k + 1)
/-- G2k grid tolerance `εG = 1/(32 k)`. -/
noncomputable def epsG569 (k : ℕ) : ℝ := 1 / (32 * (k : ℝ))
/-- G2k grid moment scale `sG = k·p` (in ℕ). -/
def sG569 (k : ℕ) : ℕ := k * p569 k
/-- Row effective tolerance `εrow = 1/(16 d₀)`. -/
noncomputable def epsRow569 (k : ℕ) : ℝ := 1 / (16 * d0569 k)

/-! ## 1. `H569` / `L569` basics -/

theorem H569_eq (k : ℕ) : H569 k = 1 + Real.log (2 * (k : ℝ)) := rfl

theorem L569_eq (k : ℕ) : L569 k = 4000 * H569 k := rfl

theorem one_le_cast_of {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ) := by
  exact_mod_cast hk

theorem one_le_H569 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ H569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have h : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
  unfold H569
  linarith [Real.log_nonneg h]

theorem H569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < H569 k :=
  lt_of_lt_of_le zero_lt_one (one_le_H569 hk)

theorem log_two_mul_le_H569 {k : ℕ} (_hk : 1 ≤ k) :
    Real.log (2 * (k : ℝ)) ≤ H569 k := by
  unfold H569
  linarith

theorem logk_le_H569 {k : ℕ} (hk : 1 ≤ k) : Real.log (k : ℝ) ≤ H569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hkne : (k : ℝ) ≠ 0 := by positivity
  have hdecomp : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) := by
    rw [Real.log_mul (by norm_num) hkne]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold H569
  linarith

theorem log_two_le_H569 {k : ℕ} (hk : 1 ≤ k) : Real.log 2 ≤ H569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hkne : (k : ℝ) ≠ 0 := by positivity
  have hdecomp : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) := by
    rw [Real.log_mul (by norm_num) hkne]
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkR
  unfold H569
  linarith

theorem H569_le_two_log {k : ℕ} (hk : 2 ≤ k) :
    H569 k ≤ 2 * Real.log (2 * (k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h : Real.log 4 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
  push_cast at h
  have h1 : (1 : ℝ) ≤ Real.log (2 * (k : ℝ)) := by linarith [Real.log_two_gt_d9]
  unfold H569
  linarith

theorem one_le_L569 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ L569 k := by
  have hH := one_le_H569 hk
  unfold L569
  nlinarith

theorem L569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < L569 k :=
  lt_of_lt_of_le zero_lt_one (one_le_L569 hk)

theorem four_thousand_le_L569 {k : ℕ} (hk : 1 ≤ k) : 4000 ≤ L569 k := by
  have hH := one_le_H569 hk
  unfold L569
  nlinarith

theorem one_le_k_mul_H569 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (k : ℝ) * H569 k :=
  one_le_mul_of_one_le_of_one_le (one_le_cast_of hk) (one_le_H569 hk)

/-! ## 2. The `α₀` log budget -/

theorem Dd_pos_of {k : ℕ} (hk : 1 ≤ k) : 0 < Erdos787Analytic.Sub69MdblBound.Dd k :=
  lt_of_lt_of_le zero_lt_one (Erdos787Analytic.Sub69MdblBound.one_le_Dd hk)

theorem alpha0569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < alpha0569 k := by
  unfold alpha0569
  exact div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos (Dd_pos_of hk) 4))

theorem alpha0569_le_one {k : ℕ} (hk : 1 ≤ k) : alpha0569 k ≤ 1 := by
  have hDd : (1 : ℝ) ≤ Erdos787Analytic.Sub69MdblBound.Dd k := Erdos787Analytic.Sub69MdblBound.one_le_Dd hk
  have hpow : (1 : ℝ) ≤ (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4 := one_le_pow₀ hDd
  have hpos : (0 : ℝ) < 17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4 :=
    mul_pos (by norm_num) (pow_pos (Dd_pos_of hk) 4)
  have hle : (1 : ℝ) ≤ 17 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4 := by nlinarith
  unfold alpha0569
  exact (div_le_one hpos).mpr hle

theorem log_alpha0_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log (2 / alpha0569 k) ≤ L569 k := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hDdpos := Dd_pos_of hk1
  have hDdlog := Erdos787Analytic.Sub565Weighteddef.log_Dd_le181_498 hk
  have heq : 2 / alpha0569 k = 34 * (Erdos787Analytic.Sub69MdblBound.Dd k) ^ 4 := by
    unfold alpha0569
    field_simp [pow_ne_zero 4 hDdpos.ne']
    ring
  have hlog34 : Real.log 34 ≤ 33 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 34 by norm_num)
    linarith
  have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkR
  have hlog2k : Real.log (k : ℝ) ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_le_log hkpos (by linarith)
  have hmain : Real.log (2 / alpha0569 k)
      = Real.log 34 + 4 * Real.log (Erdos787Analytic.Sub69MdblBound.Dd k) := by
    rw [heq, Real.log_mul (by norm_num) (pow_ne_zero 4 hDdpos.ne'), Real.log_pow]
    push_cast
    ring
  rw [hmain]
  unfold L569 H569
  linarith

theorem alpha0_inv_le_exp {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) / alpha0569 k ≤ Real.exp (L569 k) := by
  have hk1 : 1 ≤ k := by omega
  have hpos : (0 : ℝ) < 2 / alpha0569 k :=
    div_pos (by norm_num) (alpha0569_pos hk1)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (log_alpha0_le hk)

/-- Monotonicity helper: any `α ≥ α₀` (with `α₀ > 0`) inherits the log budget. -/
theorem two_div_alpha_le {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα : alpha0569 k ≤ α) : Real.log (2 / α) ≤ L569 k := by
  have hk1 : 1 ≤ k := by omega
  have hα0 := alpha0569_pos hk1
  have hαpos : 0 < α := lt_of_lt_of_le hα0 hα
  have hstep : Real.log (2 / α) ≤ Real.log (2 / alpha0569 k) :=
    Real.log_le_log (div_pos (by norm_num) hαpos)
      (div_le_div_of_nonneg_left (by norm_num) hα0 hα)
  exact hstep.trans (log_alpha0_le hk)

/-! ## 3. `d₀` facts -/

theorem d0569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < d0569 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  unfold d0569
  exact mul_pos (by norm_num) (pow_pos hkpos 2)

theorem one_le_d0569 {k : ℕ} (hk : 1 ≤ k) : 1 ≤ d0569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
  unfold d0569
  nlinarith

theorem d0569_eq_d497 (k : ℕ) :
    d0569 k = Erdos787Analytic.Sub562Rowcarrier.d497 k := rfl

theorem cast_nat_d0569 (k : ℕ) : (((9216 * k ^ 2 : ℕ)) : ℝ) = d0569 k := by
  unfold d0569
  push_cast
  ring

/-! ## 4. `p569` facts -/

theorem p569_even (k : ℕ) : Even (p569 k) := by
  refine ⟨Nat.ceil (500000 * (k : ℝ) * L569 k), ?_⟩
  unfold p569
  ring

theorem p569_ge_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ p569 k := by
  have hL : 4000 ≤ L569 k := four_thousand_le_L569 hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hxpos : (0 : ℝ) < 500000 * (k : ℝ) * L569 k := by
    have h1 : (0 : ℝ) < (k : ℝ) := by linarith
    have h2 : (0 : ℝ) < L569 k := by linarith
    positivity
  have hceil : 0 < Nat.ceil (500000 * (k : ℝ) * L569 k) := Nat.ceil_pos.mpr hxpos
  unfold p569
  omega

theorem p569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < p569 k := by
  have := p569_ge_two hk
  omega

/-- Lower bound `10^6 · k · L ≤ p` (real cast). -/
theorem p569_ge {k : ℕ} (_hk : 1 ≤ k) :
    10 ^ 6 * (k : ℝ) * L569 k ≤ (p569 k : ℝ) := by
  have hceil := Nat.le_ceil (500000 * (k : ℝ) * L569 k)
  unfold p569
  push_cast
  linarith

/-- Upper bound `p ≤ 10^10 · k · H` (real cast). -/
theorem p569_le {k : ℕ} (hk : 1 ≤ k) :
    (p569 k : ℝ) ≤ 10 ^ 10 * (k : ℝ) * H569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hLpos : (0 : ℝ) < L569 k := L569_pos hk
  have hxnn : (0 : ℝ) ≤ 500000 * (k : ℝ) * L569 k := by positivity
  have hceil := Nat.ceil_lt_add_one hxnn
  have hkH : 1 ≤ (k : ℝ) * H569 k := one_le_k_mul_H569 hk
  unfold p569
  push_cast
  rw [L569_eq] at hceil
  rw [L569_eq]
  linarith

/-- `((4·exp L)^k)^3 ≤ 2^p` for `p = p569 k`. -/
theorem hpow569 {k : ℕ} (hk : 1 ≤ k) :
    ((4 * Real.exp (L569 k)) ^ k) ^ 3 ≤ (2 : ℝ) ^ (p569 k) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hL4000 : 4000 ≤ L569 k := four_thousand_le_L569 hk
  have hLpos : (0 : ℝ) < L569 k := L569_pos hk
  have hpge := p569_ge hk
  have hlog2gt : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlogL : Real.log (((4 * Real.exp (L569 k)) ^ k) ^ 3)
      = 3 * ((k : ℝ) * (Real.log 4 + L569 k)) := by
    rw [Real.log_pow, Real.log_pow,
      Real.log_mul (by norm_num) ((Real.exp_pos _).ne'), Real.log_exp]
    push_cast
    ring
  have hlogR : Real.log ((2 : ℝ) ^ (p569 k)) = (p569 k : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hmain : (3 : ℝ) * ((k : ℝ) * (Real.log 4 + L569 k))
      ≤ (p569 k : ℝ) * Real.log 2 := by
    have hprod : (10 ^ 6 * (k : ℝ) * L569 k) * 0.69
        ≤ (p569 k : ℝ) * Real.log 2 :=
      mul_le_mul hpge hlog2gt (by norm_num) (by positivity)
    have hkL : (0 : ℝ) ≤ (k : ℝ) * L569 k := mul_nonneg hkpos.le hLpos.le
    have hsum : Real.log 4 + L569 k ≤ 2 * L569 k := by linarith
    nlinarith [hprod, hkL, mul_le_mul_of_nonneg_left hsum hkpos.le]
  have hlog_le : Real.log (((4 * Real.exp (L569 k)) ^ k) ^ 3)
      ≤ Real.log ((2 : ℝ) ^ (p569 k)) := by
    rw [hlogL, hlogR]
    exact hmain
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le

/-! ## 5. Grid thresholds: `εC`, `sC`, `εG`, `sG`, row `ε` -/

theorem epsC569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < epsC569 k := by
  unfold epsC569
  exact div_pos zero_lt_one (mul_pos (by norm_num) (d0569_pos hk))

theorem epsC569_le_one {k : ℕ} (hk : 1 ≤ k) : epsC569 k ≤ 1 := by
  have hd := one_le_d0569 hk
  unfold epsC569
  rw [div_le_one (by positivity : (0 : ℝ) < 32 * d0569 k)]
  nlinarith [d0569_pos hk]

theorem epsG569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < epsG569 k := by
  unfold epsG569
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  exact div_pos zero_lt_one (mul_pos (by norm_num) hkpos)

theorem epsG569_le_one {k : ℕ} (hk : 1 ≤ k) : epsG569 k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  unfold epsG569
  rw [div_le_one (by positivity : (0 : ℝ) < 32 * (k : ℝ))]
  linarith

theorem epsRow569_pos {k : ℕ} (hk : 1 ≤ k) : 0 < epsRow569 k := by
  unfold epsRow569
  exact div_pos zero_lt_one (mul_pos (by norm_num) (d0569_pos hk))

theorem epsRow569_le_one {k : ℕ} (hk : 1 ≤ k) : epsRow569 k ≤ 1 := by
  have hd := one_le_d0569 hk
  unfold epsRow569
  rw [div_le_one (by positivity : (0 : ℝ) < 16 * d0569 k)]
  nlinarith [d0569_pos hk]

theorem epsC569_inv {k : ℕ} : (epsC569 k)⁻¹ = 32 * d0569 k := by
  unfold epsC569
  rw [inv_div, div_one]

theorem epsG569_inv {k : ℕ} : (epsG569 k)⁻¹ = 32 * (k : ℝ) := by
  unfold epsG569
  rw [inv_div, div_one]

theorem epsRow569_inv {k : ℕ} : (epsRow569 k)⁻¹ = 16 * d0569 k := by
  unfold epsRow569
  rw [inv_div, div_one]

theorem log_d0569_eq {k : ℕ} (hk : 1 ≤ k) :
    Real.log (d0569 k) = Real.log 9216 + 2 * Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  unfold d0569
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hkpos.ne'), Real.log_pow]
  push_cast
  ring

theorem log_32_le_four : Real.log 32 ≤ 4 := by
  have h := Real.log_le_log (show (0 : ℝ) < 32 by norm_num)
    (show (32 : ℝ) ≤ 2 ^ 5 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem log_16_le_four : Real.log 16 ≤ 4 := by
  have h := Real.log_le_log (show (0 : ℝ) < 16 by norm_num)
    (show (16 : ℝ) ≤ 2 ^ 4 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem log_1024_le_seven : Real.log 1024 ≤ 7 := by
  have h := Real.log_le_log (show (0 : ℝ) < 1024 by norm_num)
    (show (1024 : ℝ) ≤ 2 ^ 10 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem log_9216_le_ten : Real.log 9216 ≤ 10 := by
  have h := Real.log_le_log (show (0 : ℝ) < 9216 by norm_num)
    (show (9216 : ℝ) ≤ 2 ^ 14 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

/-- `log (32/εC) = log (1024·d₀) ≤ 20H`. -/
theorem log_32_div_epsC_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (32 / epsC569 k) ≤ 20 * H569 k := by
  have harg : 32 / epsC569 k = 1024 * d0569 k := by
    rw [div_eq_mul_inv, epsC569_inv]
    ring
  have hdne : d0569 k ≠ 0 := (d0569_pos hk).ne'
  rw [harg, Real.log_mul (by norm_num) hdne, log_d0569_eq hk]
  have hlogk := logk_le_H569 hk
  have hH := one_le_H569 hk
  linarith [log_1024_le_seven, log_9216_le_ten]

/-- `log (32/εG) = log (1024k) ≤ 20H`. -/
theorem log_32_div_epsG_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (32 / epsG569 k) ≤ 20 * H569 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  have harg : 32 / epsG569 k = 1024 * (k : ℝ) := by
    rw [div_eq_mul_inv, epsG569_inv]
    ring
  rw [harg, Real.log_mul (by norm_num) hkpos.ne']
  have hlogk := logk_le_H569 hk
  have hH := one_le_H569 hk
  linarith [log_1024_le_seven]

/-- `log εC⁻¹ = log (32 d₀) ≤ 20H`. -/
theorem log_epsC_inv_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (epsC569 k)⁻¹ ≤ 20 * H569 k := by
  have hdne : d0569 k ≠ 0 := (d0569_pos hk).ne'
  rw [epsC569_inv, Real.log_mul (by norm_num) hdne, log_d0569_eq hk]
  have hlogk := logk_le_H569 hk
  have hH := one_le_H569 hk
  linarith [log_32_le_four, log_9216_le_ten]

/-- `log εG⁻¹ = log (32k) ≤ 20H`. -/
theorem log_epsG_inv_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (epsG569 k)⁻¹ ≤ 20 * H569 k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  rw [epsG569_inv, Real.log_mul (by norm_num) hkpos.ne']
  have hlogk := logk_le_H569 hk
  have hH := one_le_H569 hk
  linarith [log_32_le_four]

/-- `log εrow⁻¹ = log (16 d₀) ≤ 20H`. -/
theorem log_epsRow_inv_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (epsRow569 k)⁻¹ ≤ 20 * H569 k := by
  have hdne : d0569 k ≠ 0 := (d0569_pos hk).ne'
  rw [epsRow569_inv, Real.log_mul (by norm_num) hdne, log_d0569_eq hk]
  have hlogk := logk_le_H569 hk
  have hH := one_le_H569 hk
  linarith [log_16_le_four, log_9216_le_ten]

theorem sC_mul_epsC {k : ℕ} (hk : 1 ≤ k) :
    (sC569 k : ℝ) * epsC569 k = ((p569 k : ℝ) + 1) / 32 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  unfold sC569 epsC569 d0569
  push_cast
  field_simp

theorem sC_mul_epsC_ge {k : ℕ} (hk : 1 ≤ k) :
    (p569 k : ℝ) / 32 ≤ (sC569 k : ℝ) * epsC569 k := by
  rw [sC_mul_epsC hk]
  have : (0 : ℝ) ≤ (p569 k : ℝ) := by positivity
  linarith

theorem eight_log_le_sC_mul_epsC {k : ℕ} (hk : 1 ≤ k) :
    8 * Real.log (32 / epsC569 k) ≤ (sC569 k : ℝ) * epsC569 k := by
  rw [sC_mul_epsC hk]
  have h1 := log_32_div_epsC_le hk
  have hp := p569_ge hk
  have hkH : (1 : ℝ) ≤ (k : ℝ) * H569 k := one_le_k_mul_H569 hk
  have hHpos : (0 : ℝ) < H569 k := H569_pos hk
  have hHle : H569 k ≤ (k : ℝ) * H569 k :=
    le_mul_of_one_le_left hHpos.le (one_le_cast_of hk)
  rw [L569_eq] at hp
  linarith [hp, hkH, hHle]

theorem sG_mul_epsG {k : ℕ} (hk : 1 ≤ k) :
    (sG569 k : ℝ) * epsG569 k = (p569 k : ℝ) / 32 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have := one_le_cast_of hk
    linarith
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  unfold sG569 epsG569
  push_cast
  field_simp

theorem eight_log_le_sG_mul_epsG {k : ℕ} (hk : 1 ≤ k) :
    8 * Real.log (32 / epsG569 k) ≤ (sG569 k : ℝ) * epsG569 k := by
  rw [sG_mul_epsG hk]
  have h1 := log_32_div_epsG_le hk
  have hp := p569_ge hk
  have hkH : (1 : ℝ) ≤ (k : ℝ) * H569 k := one_le_k_mul_H569 hk
  have hHpos : (0 : ℝ) < H569 k := H569_pos hk
  have hHle : H569 k ≤ (k : ℝ) * H569 k :=
    le_mul_of_one_le_left hHpos.le (one_le_cast_of hk)
  rw [L569_eq] at hp
  linarith [hp, hkH, hHle]

/-- Cast bound for `sC` used in the `newRank` estimates. -/
theorem sC569_cast_le {k : ℕ} (hk : 1 ≤ k) :
    (sC569 k : ℝ) ≤ 2 * 10 ^ 14 * (k : ℝ) ^ 3 * H569 k := by
  have hp_le := p569_le hk
  have hkH : (1 : ℝ) ≤ (k : ℝ) * H569 k := one_le_k_mul_H569 hk
  have hp1 : (p569 k : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((k : ℝ) * H569 k) := by
    linarith
  have hcast : (sC569 k : ℝ) = 9216 * (k : ℝ) ^ 2 * ((p569 k : ℝ) + 1) := by
    unfold sC569
    push_cast
    ring
  rw [hcast]
  calc 9216 * (k : ℝ) ^ 2 * ((p569 k : ℝ) + 1)
      ≤ 9216 * (k : ℝ) ^ 2 * (2 * 10 ^ 10 * ((k : ℝ) * H569 k)) := by
        gcongr
    _ = (9216 * 2 * 10 ^ 10) * ((k : ℝ) ^ 3 * H569 k) := by ring
    _ ≤ 2 * 10 ^ 14 * ((k : ℝ) ^ 3 * H569 k) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (by positivity) (H569_pos hk).le)
    _ = 2 * 10 ^ 14 * (k : ℝ) ^ 3 * H569 k := by ring

/-- Cast bound for `sG` used in the `newRank` estimates. -/
theorem sG569_cast_le {k : ℕ} (hk : 1 ≤ k) :
    (sG569 k : ℝ) ≤ 10 ^ 10 * (k : ℝ) ^ 2 * H569 k := by
  have hp_le := p569_le hk
  have hcast : (sG569 k : ℝ) = (k : ℝ) * (p569 k : ℝ) := by
    unfold sG569
    push_cast
    ring
  rw [hcast]
  calc (k : ℝ) * (p569 k : ℝ)
      ≤ (k : ℝ) * (10 ^ 10 * (k : ℝ) * H569 k) := by
        gcongr
    _ = 10 ^ 10 * (k : ℝ) ^ 2 * H569 k := by ring

/-! ## 6. `newRank` bounds -/

theorem DeltaMax569_eq (k : ℕ) :
    DeltaMax569 k = 10 ^ 62 * ((k : ℝ) ^ 8 * (H569 k) ^ 6) := by
  unfold DeltaMax569
  ring

theorem one_le_k8_H6 {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (k : ℝ) ^ 8 * (H569 k) ^ 6 :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_cast_of hk))
    (one_le_pow₀ (one_le_H569 hk))

/-- C2 `newRank` bound, smooth-compatible form (`r ≤ 10^5·H`, the bound
    actually supplied by `smooth_C2` below). Target `Δmax` at `10^62`. -/
theorem newRank_C2_le_smooth {k r : ℕ} {L2 : ℝ} (hk : 1 ≤ k)
    (hL2nn : 0 ≤ L2) (hL2 : L2 ≤ 3 * L569 k)
    (hr : (r : ℝ) ≤ 10 ^ 5 * H569 k) :
    (RootRelative569.newRank (L569 k) L2 (epsC569 k) (sC569 k) r : ℝ)
      ≤ DeltaMax569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hH1 := one_le_H569 hk
  have hHpos : 0 < H569 k := H569_pos hk
  have hs := sC569_cast_le hk
  have hsnn : (0 : ℝ) ≤ (sC569 k : ℝ) := by positivity
  have hL2' : L2 ≤ 12000 * H569 k := by
    have h := hL2
    rw [L569_eq] at h
    linarith
  have hinv : (epsC569 k)⁻¹ ≤ 3 * 10 ^ 5 * (k : ℝ) ^ 2 := by
    rw [epsC569_inv]
    unfold d0569
    have hknn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    nlinarith
  have hM := one_le_k8_H6 hk
  have hinvnn : (0 : ℝ) ≤ (epsC569 k)⁻¹ := inv_nonneg.mpr (epsC569_pos hk).le
  have hexprnn : (0 : ℝ) ≤ 10 ^ 10 * (sC569 k : ℝ) ^ 2 * L569 k * L2
      * (r : ℝ) ^ 2 / epsC569 k := by
    apply div_nonneg _ (epsC569_pos hk).le
    have hLnn : (0 : ℝ) ≤ L569 k := (L569_pos hk).le
    positivity
  have hbound : 10 ^ 10 * (sC569 k : ℝ) ^ 2 * L569 k * L2 * (r : ℝ) ^ 2
        / epsC569 k
      ≤ 576 * 10 ^ 59 * ((k : ℝ) ^ 8 * (H569 k) ^ 6) := by
    have hrhs : 576 * 10 ^ 59 * ((k : ℝ) ^ 8 * (H569 k) ^ 6)
        = 10 ^ 10 * (2 * 10 ^ 14 * (k : ℝ) ^ 3 * H569 k) ^ 2 * (4000 * H569 k)
          * (12000 * H569 k) * (10 ^ 5 * H569 k) ^ 2 * (3 * 10 ^ 5 * (k : ℝ) ^ 2) := by
      ring
    rw [hrhs, div_eq_mul_inv, L569_eq]
    gcongr
  unfold RootRelative569.newRank
  push_cast
  have hceil := Nat.ceil_lt_add_one hexprnn
  rw [DeltaMax569_eq]
  linarith [hceil.le, hbound, hM]

/-- C2 `newRank` bound in the spec form (`r ≤ 100H + 100`). -/
theorem newRank_C2_le {k r : ℕ} {L2 : ℝ} (hk : 1 ≤ k)
    (hL2nn : 0 ≤ L2) (hL2 : L2 ≤ 3 * L569 k)
    (hr : (r : ℝ) ≤ 100 * H569 k + 100) :
    (RootRelative569.newRank (L569 k) L2 (epsC569 k) (sC569 k) r : ℝ)
      ≤ DeltaMax569 k := by
  have hH := one_le_H569 hk
  exact newRank_C2_le_smooth hk hL2nn hL2 (by linarith)

/-- G2k `newRank` bound, smooth-compatible form (`r ≤ 10^5·(kH)`). -/
theorem newRank_G2k_le_smooth {k r : ℕ} {L2 : ℝ} (hk : 1 ≤ k)
    (hL2nn : 0 ≤ L2) (hL2 : L2 ≤ (2 * (k : ℝ) + 1) * L569 k)
    (hr : (r : ℝ) ≤ 10 ^ 5 * ((k : ℝ) * H569 k)) :
    (RootRelative569.newRank (L569 k) L2 (epsG569 k) (sG569 k) r : ℝ)
      ≤ DeltaMax569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hH1 := one_le_H569 hk
  have hs := sG569_cast_le hk
  have hsnn : (0 : ℝ) ≤ (sG569 k : ℝ) := by positivity
  have hL2' : L2 ≤ 12000 * ((k : ℝ) * H569 k) := by
    have h := hL2
    rw [L569_eq] at h
    have h2k : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ 4000 * H569 k := by positivity
    have hmul := mul_le_mul_of_nonneg_right h2k hnn
    -- (2k+1)*(4000H) ≤ (3k)*(4000H) = 12000*(kH)
    have heq1 : (2 * (k : ℝ) + 1) * (4000 * H569 k) ≤ 12000 * ((k : ℝ) * H569 k) := by
      calc (2 * (k : ℝ) + 1) * (4000 * H569 k)
          ≤ (3 * (k : ℝ)) * (4000 * H569 k) := hmul
        _ = 12000 * ((k : ℝ) * H569 k) := by ring
    linarith
  have hinv : (epsG569 k)⁻¹ ≤ 32 * (k : ℝ) := by
    rw [epsG569_inv]
  have hM := one_le_k8_H6 hk
  have hinvnn : (0 : ℝ) ≤ (epsG569 k)⁻¹ := inv_nonneg.mpr (epsG569_pos hk).le
  have hexprnn : (0 : ℝ) ≤ 10 ^ 10 * (sG569 k : ℝ) ^ 2 * L569 k * L2
      * (r : ℝ) ^ 2 / epsG569 k := by
    apply div_nonneg _ (epsG569_pos hk).le
    have hLnn : (0 : ℝ) ≤ L569 k := (L569_pos hk).le
    positivity
  have hbound : 10 ^ 10 * (sG569 k : ℝ) ^ 2 * L569 k * L2 * (r : ℝ) ^ 2
        / epsG569 k
      ≤ 1536 * 10 ^ 46 * ((k : ℝ) ^ 8 * (H569 k) ^ 6) := by
    have hrhs : 1536 * 10 ^ 46 * ((k : ℝ) ^ 8 * (H569 k) ^ 6)
        = 10 ^ 10 * (10 ^ 10 * (k : ℝ) ^ 2 * H569 k) ^ 2 * (4000 * H569 k)
          * (12000 * ((k : ℝ) * H569 k)) * (10 ^ 5 * ((k : ℝ) * H569 k)) ^ 2
          * (32 * (k : ℝ)) := by
      ring
    rw [hrhs, div_eq_mul_inv, L569_eq]
    gcongr
  unfold RootRelative569.newRank
  push_cast
  have hceil := Nat.ceil_lt_add_one hexprnn
  rw [DeltaMax569_eq]
  linarith [hceil.le, hbound, hM]

/-- G2k `newRank` bound in the spec form (`r ≤ 100·(kH) + 100`). -/
theorem newRank_G2k_le {k r : ℕ} {L2 : ℝ} (hk : 1 ≤ k)
    (hL2nn : 0 ≤ L2) (hL2 : L2 ≤ (2 * (k : ℝ) + 1) * L569 k)
    (hr : (r : ℝ) ≤ 100 * ((k : ℝ) * H569 k) + 100) :
    (RootRelative569.newRank (L569 k) L2 (epsG569 k) (sG569 k) r : ℝ)
      ≤ DeltaMax569 k := by
  have hkH := one_le_k_mul_H569 hk
  exact newRank_G2k_le_smooth hk hL2nn hL2 (by linarith)

/-! ## 7. Row branch: `momentRankBudget` bound -/

/-- `p = 0` comparison: both sides have `a^0 = 1^1 = 1` inside the logs. -/
theorem momentRankBudget_zero_eq {a ε : ℝ} {r : ℕ} :
    Erdos787Beker.momentRankBudget a a ε 0 r
      = Erdos787Beker.momentRankBudget 1 1 ε 1 r := by
  unfold Erdos787Beker.momentRankBudget
  simp

/-- Row `momentRankBudget` bound via `momentRankBudget_le`, smooth form
    (`r' ≤ 10^5·H`), for `0 < p'`. The `p'` bound is a hypothesis. -/
theorem rowRank_le_pos_smooth {k : ℕ} {a : ℝ} {p' r' : ℕ} (hk : 1 ≤ k)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hloga : Real.log a⁻¹ ≤ L569 k)
    (hp'pos : 0 < p') (hp'le : (p' : ℝ) ≤ 10 ^ 6 * (k : ℝ) ^ 2 * H569 k)
    (hr'pos : 0 < r') (hr'le : (r' : ℝ) ≤ 10 ^ 5 * H569 k) :
    (Erdos787Beker.momentRankBudget a a (epsRow569 k) p' r' : ℝ)
      ≤ DeltaMax569 k := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hH1 := one_le_H569 hk
  have hHpos : 0 < H569 k := H569_pos hk
  have hL1 : 1 ≤ L569 k := one_le_L569 hk
  have hmain := Erdos787Beker.momentRankBudget_le ha0 ha1 ha0 ha1
    (epsRow569_pos hk) (epsRow569_le_one hk) hL1 hL1 hloga hloga hp'pos hr'pos
  have hinv : (epsRow569 k)⁻¹ ≤ 2 * 10 ^ 5 * (k : ℝ) ^ 2 := by
    rw [epsRow569_inv]
    unfold d0569
    have hknn : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    nlinarith
  have hratio : (r' : ℝ) / epsRow569 k ≤ 2 * 10 ^ 10 * (k : ℝ) ^ 2 * H569 k := by
    rw [div_eq_mul_inv]
    calc (r' : ℝ) * (epsRow569 k)⁻¹
        ≤ (10 ^ 5 * H569 k) * (2 * 10 ^ 5 * (k : ℝ) ^ 2) :=
          mul_le_mul hr'le hinv (inv_nonneg.mpr (epsRow569_pos hk).le)
            (mul_nonneg (by norm_num) hHpos.le)
      _ = 2 * 10 ^ 10 * (k : ℝ) ^ 2 * H569 k := by ring
  have hratio_nn : (0 : ℝ) ≤ (r' : ℝ) / epsRow569 k :=
    div_nonneg (by positivity) (epsRow569_pos hk).le
  have hM := one_le_k8_H6 hk
  have hMnn : (0 : ℝ) ≤ (k : ℝ) ^ 8 * (H569 k) ^ 6 := by linarith
  calc (Erdos787Beker.momentRankBudget a a (epsRow569 k) p' r' : ℝ)
      ≤ 10 ^ 9 * ((r' : ℝ) / epsRow569 k) ^ 2 * (p' : ℝ) ^ 2 * L569 k * L569 k := hmain
    _ ≤ 10 ^ 9 * (2 * 10 ^ 10 * (k : ℝ) ^ 2 * H569 k) ^ 2
          * (10 ^ 6 * (k : ℝ) ^ 2 * H569 k) ^ 2 * (4000 * H569 k) * (4000 * H569 k) := by
        rw [L569_eq]
        gcongr
    _ = 64 * 10 ^ 47 * ((k : ℝ) ^ 8 * (H569 k) ^ 6) := by ring
    _ ≤ 10 ^ 62 * ((k : ℝ) ^ 8 * (H569 k) ^ 6) := by
        gcongr
        norm_num
    _ = DeltaMax569 k := (DeltaMax569_eq k).symm

/-- Row `momentRankBudget` bound, smooth form, allowing `p' = 0`. -/
theorem rowRank_le_smooth {k : ℕ} {a : ℝ} {p' r' : ℕ} (hk : 1 ≤ k)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hloga : Real.log a⁻¹ ≤ L569 k)
    (hp'le : (p' : ℝ) ≤ 10 ^ 6 * (k : ℝ) ^ 2 * H569 k)
    (hr'pos : 0 < r') (hr'le : (r' : ℝ) ≤ 10 ^ 5 * H569 k) :
    (Erdos787Beker.momentRankBudget a a (epsRow569 k) p' r' : ℝ)
      ≤ DeltaMax569 k := by
  by_cases hp0 : p' = 0
  · subst hp0
    rw [momentRankBudget_zero_eq]
    refine rowRank_le_pos_smooth hk zero_lt_one le_rfl ?_ (by norm_num) ?_ hr'pos hr'le
    · simp
      exact (L569_pos hk).le
    · -- ((1:ℕ):ℝ) ≤ 10^6 · k² · H
      push_cast
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * H569 k :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_cast_of hk)) (one_le_H569 hk)
      nlinarith
  · exact rowRank_le_pos_smooth hk ha0 ha1 hloga (Nat.pos_of_ne_zero hp0) hp'le
      hr'pos hr'le

/-- Row `momentRankBudget` bound in the spec form (`p' ≥ 0` allowed,
    `r' ≤ 100H + 100`). -/
theorem rowRank_le {k : ℕ} {a : ℝ} {p' r' : ℕ} (hk : 1 ≤ k)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hloga : Real.log a⁻¹ ≤ L569 k)
    (hp'le : (p' : ℝ) ≤ 10 ^ 6 * (k : ℝ) ^ 2 * H569 k)
    (hr'pos : 0 < r') (hr'le : (r' : ℝ) ≤ 100 * H569 k + 100) :
    (Erdos787Beker.momentRankBudget a a (epsRow569 k) p' r' : ℝ)
      ≤ DeltaMax569 k := by
  have hH := one_le_H569 hk
  exact rowRank_le_smooth hk ha0 ha1 hloga hp'le hr'pos (by linarith)

/-! ## 8. Smoothing-length bounds -/

/-- Rewrite `ε·m·√(A·T) = ε·√((A·m)·(T·m))` for `m ≥ 0`. -/
theorem nu_eq {ε m A T : ℝ} (hm : 0 ≤ m) :
    ε * m * Real.sqrt (A * T) / 64 = ε * Real.sqrt ((A * m) * (T * m)) / 64 := by
  have h : (A * m) * (T * m) = m ^ 2 * (A * T) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]
  ring

/-- Core smoothing bound from `graph_smoothing_cost`, with the real
    (non-`toNNReal`) form of `ν`. -/
theorem smooth_core {a b ε : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Erdos787Beker.smoothingLength (ε * Real.sqrt (a * b) / 64) : ℝ)
      ≤ 16 + 2 * (Real.log ε⁻¹ + Real.log a⁻¹ + Real.log b⁻¹) := by
  obtain ⟨_, _, _, _, h⟩ :=
    Erdos787Beker.graph_smoothing_cost ha0 ha1 hb0 hb1 hε0 hε1
  exact h

/-- C2 smoothing: `log a⁻¹ ≤ L`, `log b⁻¹ ≤ 3L`, `ε = εC`
    gives `(smoothingLength ν : ℝ) ≤ 10^5 · H`. -/
theorem smooth_C2 {k : ℕ} {a b : ℝ} (hk : 1 ≤ k)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hloga : Real.log a⁻¹ ≤ L569 k) (hlogb : Real.log b⁻¹ ≤ 3 * L569 k) :
    (Erdos787Beker.smoothingLength
        (((epsC569 k) * Real.sqrt (a * b) / 64).toNNReal) : ℝ)
      ≤ 10 ^ 5 * H569 k := by
  have hεnn : (0 : ℝ) ≤ epsC569 k * Real.sqrt (a * b) / 64 := by
    have hsqrt : (0 : ℝ) ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
    have hε : (0 : ℝ) ≤ epsC569 k := (epsC569_pos hk).le
    positivity
  have hco : (((epsC569 k) * Real.sqrt (a * b) / 64).toNNReal : ℝ)
      = epsC569 k * Real.sqrt (a * b) / 64 := Real.coe_toNNReal _ hεnn
  rw [hco]
  have hcore := smooth_core ha0 ha1 hb0 hb1 (epsC569_pos hk) (epsC569_le_one hk)
  have hlogε := log_epsC_inv_le hk
  have hH := one_le_H569 hk
  have hL : L569 k = 4000 * H569 k := L569_eq k
  linarith [hcore, hlogε, hloga, hlogb, hH]

/-- G2k smoothing: `log a⁻¹ ≤ L`, `log b⁻¹ ≤ (2k+1)L`, `ε = εG`
    gives `(smoothingLength ν : ℝ) ≤ 10^5 · (k·H)`. -/
theorem smooth_G2k {k : ℕ} {a b : ℝ} (hk : 1 ≤ k)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hloga : Real.log a⁻¹ ≤ L569 k)
    (hlogb : Real.log b⁻¹ ≤ (2 * (k : ℝ) + 1) * L569 k) :
    (Erdos787Beker.smoothingLength
        (((epsG569 k) * Real.sqrt (a * b) / 64).toNNReal) : ℝ)
      ≤ 10 ^ 5 * ((k : ℝ) * H569 k) := by
  have hεnn : (0 : ℝ) ≤ epsG569 k * Real.sqrt (a * b) / 64 := by
    have hsqrt : (0 : ℝ) ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
    have hε : (0 : ℝ) ≤ epsG569 k := (epsG569_pos hk).le
    positivity
  have hco : (((epsG569 k) * Real.sqrt (a * b) / 64).toNNReal : ℝ)
      = epsG569 k * Real.sqrt (a * b) / 64 := Real.coe_toNNReal _ hεnn
  rw [hco]
  have hcore := smooth_core ha0 ha1 hb0 hb1 (epsG569_pos hk) (epsG569_le_one hk)
  have hlogε := log_epsG_inv_le hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := one_le_cast_of hk
  have hH := one_le_H569 hk
  have hkH := one_le_k_mul_H569 hk
  have hL : L569 k = 4000 * H569 k := L569_eq k
  have hlogb' : Real.log b⁻¹ ≤ (2 * (k : ℝ) + 1) * (4000 * H569 k) := by
    rwa [← L569_eq k]
  have hHle : H569 k ≤ (k : ℝ) * H569 k :=
    le_mul_of_one_le_left (H569_pos hk).le hkR
  linarith [hcore, hlogε, hloga, hlogb', hH, hkH, hL, hHle]

/-- Row smoothing: `log a⁻¹, log b⁻¹ ≤ L`, `ε = εrow`
    gives `(smoothingLength ν : ℝ) ≤ 10^5 · H`. -/
theorem smooth_Row {k : ℕ} {a b : ℝ} (hk : 1 ≤ k)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hloga : Real.log a⁻¹ ≤ L569 k) (hlogb : Real.log b⁻¹ ≤ L569 k) :
    (Erdos787Beker.smoothingLength
        (((epsRow569 k) * Real.sqrt (a * b) / 64).toNNReal) : ℝ)
      ≤ 10 ^ 5 * H569 k := by
  have hεnn : (0 : ℝ) ≤ epsRow569 k * Real.sqrt (a * b) / 64 := by
    have hsqrt : (0 : ℝ) ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
    have hε : (0 : ℝ) ≤ epsRow569 k := (epsRow569_pos hk).le
    positivity
  have hco : (((epsRow569 k) * Real.sqrt (a * b) / 64).toNNReal : ℝ)
      = epsRow569 k * Real.sqrt (a * b) / 64 := Real.coe_toNNReal _ hεnn
  rw [hco]
  have hcore := smooth_core ha0 ha1 hb0 hb1 (epsRow569_pos hk) (epsRow569_le_one hk)
  have hlogε := log_epsRow_inv_le hk
  have hH := one_le_H569 hk
  have hL : L569 k = 4000 * H569 k := L569_eq k
  linarith [hcore, hlogε, hloga, hlogb, hH]

/-! ## 9. `log (1+x) ≥ x/2` on `[0,1]` -/

theorem log_one_add_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + x)⁻¹ by positivity)
  rw [Real.log_inv] at h
  -- h : -log (1+x) ≤ (1+x)⁻¹ - 1, i.e. log (1+x) ≥ 1 - (1+x)⁻¹ = x/(1+x) ≥ x/2
  have hfrac : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp
    ring
  have hge : x / 2 ≤ x / (1 + x) :=
    div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  linarith

#print axioms log_alpha0_le
#print axioms hpow569
#print axioms newRank_C2_le_smooth
#print axioms newRank_G2k_le_smooth
#print axioms rowRank_le_smooth
#print axioms smooth_C2
#print axioms smooth_G2k
#print axioms smooth_Row
#print axioms log_one_add_ge

end
end RootNum569
