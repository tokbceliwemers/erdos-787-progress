import Mathlib

/-!
# Swarm 18: pure arithmetic prefix count for the `1/13` bound

Sources: `paper/luna_volume_transfer_audit.md` §4 (prefixes `Z_i` of sizes
`2DQ^i`, with `Q = ⌈4k^29(k⌈log n⌉ + 1)⌉`, removal of `Z_{i-1}` and
`Z_{i-1} - S`, and the resulting `k` new points per block) and
`paper/luna_1_13_proof_2026-12-10.md` §7, equation `(25')`
(`D13(k) ≤ n^(1/2)` implies block count `≫ (log n)/(log log n)` and total
`≥ c₁ k (log n)/(log log n)`).

This file proves only the arithmetic and logarithmic parts, with explicit
constants:

* `prefixQ_log_le`: from the definition
  `Q = ⌈4k^29(k⌈x⌉₊ + 1)⌉₊`, for `1 ≤ k` and `1 ≤ x`,
  `log Q ≤ log x + 30 log k + 7`;
* `prefixBlockCount_fits`: if `4 ≤ x`, `0 < D`, `log D ≤ x/2`, and `1 < Q`,
  then every prefix index `i < ⌈(x/2)/(2 log Q)⌉₊` satisfies
  `2DQ^i ≤ exp x`;
* `prefixBlockCount_ge_of_logQ_le`: if moreover
  `0 < log Q ≤ Cq · log x`, then the block count is at least
  `(1/(4Cq)) · (x / log x)` (through the exact form
  `(x/2)/(2 log Q) ≤ blocks`).

Conditionality: the SSV near-ambient combinatorial theorem itself (SSV
Cor. 4.6 twice, Lemma 5.2, Plünnecke–Ruzsa, and the Freiman embedding, as
summarised in the audit §3) is *not* proved here.  It enters only through
the explicit hypothesis structure `NearAmbientTransfer`, whose single
field records the disjoint per-block counting supplied by that theorem
together with the prefix exclusions of audit §4.  Every statement about
total independent points below is conditional on an instance of that
structure; the block-count and `log Q` statements are not.
-/

namespace Erdos787Analytic

/-- The near-ambient transfer input, kept as an explicit hypothesis.

The field says that the total number of selected independent points is
the sum of the per-block contributions, each equal to `k` (disjointness
across blocks is the content of the prefix exclusions in audit §4; the
existence of `k` points in each relevant near-ambient configuration is
the content of the SSV transfer in audit §3).  Neither is proved in this
file: an instance of this structure is an hypothesis to be discharged
elsewhere. -/
structure NearAmbientTransfer (k blocks total : ℕ) : Prop where
  total_eq_sum_of_block_cards : total = ∑ _i : Fin blocks, k

/-- Counting consequence of `NearAmbientTransfer`, over `ℕ`:
`k * blocks ≤ total`.  Proof by evaluating the constant sum. -/
theorem NearAmbientTransfer.k_mul_blocks_le {k blocks total : ℕ}
    (h : NearAmbientTransfer k blocks total) : k * blocks ≤ total := by
  rw [h.total_eq_sum_of_block_cards]
  simp [Finset.sum_const, Finset.card_univ, mul_comm]

/-- Counting consequence of `NearAmbientTransfer`, cast to `ℝ`:
`(k : ℝ) * (blocks : ℝ) ≤ (total : ℝ)`. -/
theorem NearAmbientTransfer.k_mul_blocks_le_real {k blocks total : ℕ}
    (h : NearAmbientTransfer k blocks total) :
    (k : ℝ) * (blocks : ℝ) ≤ (total : ℝ) := by
  exact_mod_cast h.k_mul_blocks_le

/-- `log 2 ≤ 1`, from `log y ≤ y - 1`. -/
theorem swarm18_log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `log 4 ≤ 3`, from `log y ≤ y - 1`. -/
theorem swarm18_log_four_le_three : Real.log 4 ≤ 3 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  linarith

/-- The real argument inside the ceiling defining the prefix ratio `Q`:
`4k^29(k⌈x⌉₊ + 1)`, where `x = log n`. -/
noncomputable def prefixQArg (k : ℕ) (x : ℝ) : ℝ :=
  4 * (k : ℝ) ^ 29 * ((k : ℝ) * (Nat.ceil x : ℝ) + 1)

/-- The prefix ratio `Q = ⌈4k^29(k⌈x⌉₊ + 1)⌉₊` (`x = log n`), as a natural. -/
noncomputable def prefixQ (k : ℕ) (x : ℝ) : ℕ :=
  Nat.ceil (prefixQArg k x)

/-- The ceiling argument is at least `4` when `1 ≤ k` and `0 ≤ x`. -/
theorem four_le_prefixQArg {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) :
    4 ≤ prefixQArg k x := by
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 29 := one_le_pow₀ hK1
  have hinner : (1 : ℝ) ≤ (k : ℝ) * (Nat.ceil x : ℝ) + 1 := by
    have hnn : 0 ≤ (k : ℝ) * (Nat.ceil x : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hprod : (1 : ℝ) ≤ (k : ℝ) ^ 29 * ((k : ℝ) * (Nat.ceil x : ℝ) + 1) := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (k : ℝ) ^ 29 * ((k : ℝ) * (Nat.ceil x : ℝ) + 1) :=
        mul_le_mul hpow hinner (by norm_num) (by linarith)
  unfold prefixQArg
  calc (4 : ℝ) = 4 * 1 := by norm_num
    _ ≤ 4 * ((k : ℝ) ^ 29 * ((k : ℝ) * (Nat.ceil x : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 4 * (k : ℝ) ^ 29 * ((k : ℝ) * (Nat.ceil x : ℝ) + 1) := by ring

/-- Hence `(prefixQ k x : ℝ) ≥ 4` when `1 ≤ k` and `0 ≤ x`. -/
theorem four_le_prefixQ_real {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) :
    4 ≤ (prefixQ k x : ℝ) := by
  have hge : prefixQArg k x ≤ (prefixQ k x : ℝ) := by
    unfold prefixQ
    exact Nat.le_ceil _
  exact le_trans (four_le_prefixQArg hk hx) hge

/-- The inner factor satisfies `k⌈x⌉₊ + 1 ≤ 4kx` when `1 ≤ k`, `1 ≤ x`. -/
theorem prefixQArg_inner_le {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    (k : ℝ) * (Nat.ceil x : ℝ) + 1 ≤ 4 * (k : ℝ) * x := by
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKpos : 0 < (k : ℝ) := by linarith
  have hceil_lt : (Nat.ceil x : ℝ) < x + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hceil_le : (Nat.ceil x : ℝ) ≤ 2 * x := by linarith
  have hmul : (k : ℝ) * (Nat.ceil x : ℝ) ≤ (k : ℝ) * (2 * x) :=
    mul_le_mul_of_nonneg_left hceil_le hKpos.le
  have hKx : (1 : ℝ) ≤ (k : ℝ) * x := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (k : ℝ) * x :=
        mul_le_mul hK1 hx (by norm_num) (by linarith)
  nlinarith [hmul, hKx, mul_nonneg hKpos.le (show (0 : ℝ) ≤ x by linarith)]

/-- Bound for `log Q` from the definition of `Q`, with explicit constants:
for `1 ≤ k` and `1 ≤ x` (with `x = log n`),
`log Q ≤ log x + 30 log k + 7`. -/
theorem prefixQ_log_le {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    Real.log (prefixQ k x : ℝ) ≤ Real.log x + 30 * Real.log (k : ℝ) + 7 := by
  have hK1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKpos : 0 < (k : ℝ) := by linarith
  have hxpos : 0 < x := by linarith
  have hA4 : 4 ≤ prefixQArg k x := four_le_prefixQArg hk hxpos.le
  have hApos : 0 < prefixQArg k x := by linarith
  have hQge : prefixQArg k x ≤ (prefixQ k x : ℝ) := by
    unfold prefixQ
    exact Nat.le_ceil _
  have hQlt : (prefixQ k x : ℝ) < prefixQArg k x + 1 := by
    unfold prefixQ
    exact Nat.ceil_lt_add_one hApos.le
  have hQpos : 0 < (prefixQ k x : ℝ) := by linarith
  have hlogQ_le : Real.log (prefixQ k x : ℝ) ≤
      Real.log 2 + Real.log (prefixQArg k x) := by
    calc Real.log (prefixQ k x : ℝ) ≤ Real.log (2 * prefixQArg k x) :=
        Real.log_le_log hQpos (by linarith)
      _ = Real.log 2 + Real.log (prefixQArg k x) :=
        Real.log_mul (by norm_num) hApos.ne'
  have hinner_pos : 0 < (k : ℝ) * (Nat.ceil x : ℝ) + 1 := by
    have hnn : 0 ≤ (k : ℝ) * (Nat.ceil x : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hlogA : Real.log (prefixQArg k x) =
      Real.log 4 + 29 * Real.log (k : ℝ) +
        Real.log ((k : ℝ) * (Nat.ceil x : ℝ) + 1) := by
    unfold prefixQArg
    rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_pos hKpos 29).ne')
        hinner_pos.ne',
      Real.log_mul (by norm_num) (pow_pos hKpos 29).ne', Real.log_pow]
    push_cast
    ring
  have hlog_inner : Real.log ((k : ℝ) * (Nat.ceil x : ℝ) + 1) ≤
      Real.log 4 + Real.log (k : ℝ) + Real.log x := by
    calc Real.log ((k : ℝ) * (Nat.ceil x : ℝ) + 1) ≤ Real.log (4 * (k : ℝ) * x) :=
        Real.log_le_log hinner_pos (prefixQArg_inner_le hk hx)
      _ = Real.log 4 + Real.log (k : ℝ) + Real.log x := by
        rw [Real.log_mul (mul_ne_zero (by norm_num) hKpos.ne') hxpos.ne',
          Real.log_mul (by norm_num) hKpos.ne']
        ring
  have h2 := swarm18_log_two_le_one
  have h4 := swarm18_log_four_le_three
  linarith [hlogQ_le, hlogA, hlog_inner, h2, h4]

/-- `O`-form of `prefixQ_log_le` with explicit constant `35`:
`log Q ≤ 35(log x + log k + 1)` for `1 ≤ k`, `1 ≤ x`. -/
theorem prefixQ_log_le_add_mul {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    Real.log (prefixQ k x : ℝ) ≤
      35 * (Real.log x + Real.log (k : ℝ) + 1) := by
  have h := prefixQ_log_le hk hx
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hklog : 0 ≤ Real.log (k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hk)
  linarith

/-- Number of prefix blocks: `⌈(x/2)/(2 log Q)⌉₊` for `x = log n`.
Prefix `i` (0-based) has size `2DQ^i`; the count is defined with the
factor `2` in the denominator as in audit §4 (the slack absorbs the
`log 2` from the factor `2` in `2DQ^i` and the ceiling). -/
noncomputable def prefixBlockCount (x Q : ℝ) : ℕ :=
  Nat.ceil ((x / 2) / (2 * Real.log Q))

/-- Exact-form lower bound for the block count:
`(x/2)/(2 log Q) ≤ (prefixBlockCount x Q : ℝ)` (ceiling). -/
theorem prefixBlockCount_ge (x Q : ℝ) :
    (x / 2) / (2 * Real.log Q) ≤ (prefixBlockCount x Q : ℝ) := by
  unfold prefixBlockCount
  exact Nat.le_ceil _

/-- Every counted prefix fits in a host of size `exp x`: for `4 ≤ x`,
`0 < D` with `log D ≤ x/2`, and `1 < Q`, each `i < prefixBlockCount x Q`
satisfies `2DQ^i ≤ exp x`.  Indeed `i < (x/2)/(2 log Q)` gives
`i log Q < x/4`, so `log(2DQ^i) ≤ 1 + x/2 + x/4 ≤ x`. -/
theorem prefixBlockCount_fits {x D Q : ℝ} (hx : 4 ≤ x) (hD : 0 < D)
    (hDlog : Real.log D ≤ x / 2) (hQ : 1 < Q) {i : ℕ}
    (hi : i < prefixBlockCount x Q) :
    2 * D * Q ^ i ≤ Real.exp x := by
  have hQpos : 0 < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  have hy_nonneg : (0 : ℝ) ≤ (x / 2) / (2 * Real.log Q) :=
    div_nonneg (by linarith) (by linarith)
  have hi_lt : (i : ℝ) < (x / 2) / (2 * Real.log Q) := by
    have h2nat : ((i + 1 : ℕ) : ℝ) ≤ (prefixBlockCount x Q : ℝ) := by
      exact_mod_cast hi
    have h2 : (i : ℝ) + 1 ≤ (prefixBlockCount x Q : ℝ) := by
      push_cast at h2nat
      exact h2nat
    have h3 : (prefixBlockCount x Q : ℝ) < (x / 2) / (2 * Real.log Q) + 1 := by
      unfold prefixBlockCount
      exact Nat.ceil_lt_add_one hy_nonneg
    linarith
  have hiQ : (i : ℝ) * Real.log Q < x / 4 := by
    have hmul := mul_lt_mul_of_pos_right hi_lt hlogQ
    have heq : ((x / 2) / (2 * Real.log Q)) * Real.log Q = x / 4 := by
      field_simp
    rwa [heq] at hmul
  have hpos_prod : 0 < 2 * D * Q ^ i := by
    have h1 : (0 : ℝ) < 2 * D := by linarith
    exact mul_pos h1 (pow_pos hQpos i)
  have hlog_le : Real.log (2 * D * Q ^ i) ≤ x := by
    have heq : Real.log (2 * D * Q ^ i) =
        Real.log 2 + Real.log D + (i : ℝ) * Real.log Q := by
      rw [Real.log_mul (mul_ne_zero (by norm_num) hD.ne')
          (pow_pos hQpos i).ne',
        Real.log_mul (by norm_num) hD.ne', Real.log_pow]
      push_cast
      ring
    rw [heq]
    have hlog2 := swarm18_log_two_le_one
    linarith [hDlog, hiQ, hlog2, hx]
  calc 2 * D * Q ^ i = Real.exp (Real.log (2 * D * Q ^ i)) :=
      (Real.exp_log hpos_prod).symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr hlog_le

/-- Specialisation of `prefixBlockCount_fits` to `Q := (prefixQ k x : ℝ)`
(given `1 ≤ k`, so `prefixQ k x ≥ 4 > 1`). -/
theorem prefixBlockCount_prefixQ_fits {k : ℕ} {x D : ℝ} (hk : 1 ≤ k)
    (hx : 4 ≤ x) (hD : 0 < D) (hDlog : Real.log D ≤ x / 2) {i : ℕ}
    (hi : i < prefixBlockCount x (prefixQ k x : ℝ)) :
    2 * D * (prefixQ k x : ℝ) ^ i ≤ Real.exp x := by
  have hQ1 : 1 < (prefixQ k x : ℝ) := by
    have h4 := four_le_prefixQ_real hk (show (0 : ℝ) ≤ x by linarith)
    linarith
  exact prefixBlockCount_fits hx hD hDlog hQ1 hi

/-- Block-count lower bound under the explicit hypothesis
`log Q ≤ Cq · log x`: the block count is at least
`(1/(4Cq)) · (x / log x)`, via `(x/2)/(2 log Q) ≤ blocks` and
`x/(4 log Q) ≥ x/(4Cq log x)`.  Pure arithmetic; no transfer input. -/
theorem prefixBlockCount_ge_of_logQ_le {x Q Cq : ℝ} (hx : 0 < x)
    (hlogx : 0 < Real.log x) (hCq : 0 < Cq) (hlogQpos : 0 < Real.log Q)
    (hlogQ : Real.log Q ≤ Cq * Real.log x) :
    (1 / (4 * Cq)) * (x / Real.log x) ≤ (prefixBlockCount x Q : ℝ) := by
  have hblock := prefixBlockCount_ge x Q
  have hden_le : 4 * Real.log Q ≤ 4 * Cq * Real.log x := by
    calc 4 * Real.log Q ≤ 4 * (Cq * Real.log x) :=
        mul_le_mul_of_nonneg_left hlogQ (by norm_num)
      _ = 4 * Cq * Real.log x := by ring
  have hfrac : x / (4 * Cq * Real.log x) ≤ x / (4 * Real.log Q) :=
    div_le_div_of_nonneg_left hx.le (by linarith) hden_le
  have heq1 : (x / 2) / (2 * Real.log Q) = x / (4 * Real.log Q) := by
    field_simp
    ring
  have heq2 : x / (4 * Cq * Real.log x) =
      (1 / (4 * Cq)) * (x / Real.log x) := by
    field_simp
  calc (1 / (4 * Cq)) * (x / Real.log x) = x / (4 * Cq * Real.log x) :=
      heq2.symm
    _ ≤ x / (4 * Real.log Q) := hfrac
    _ = (x / 2) / (2 * Real.log Q) := heq1.symm
    _ ≤ (prefixBlockCount x Q : ℝ) := hblock

/-- Main conditional prefix lemma (audit §4, proof §7 eq. `(25')`).

Under `log Q ≤ Cq · log x`, the number of blocks is at least
`(x/2)/(2 log Q)` in exact form, hence at least
`(1/(4Cq)) · (x/log x)`; and, *conditional on* `NearAmbientTransfer`
supplying `k` disjoint independent points per block, the total number
of independent points is at least `k · blocks`, hence at least
`c₁ · k · x/log x` with the explicit constant `c₁ = 1/(4Cq)`. -/
theorem prefix_blocks_and_total_ge_of_nearAmbient {k total : ℕ} {x Q Cq : ℝ}
    (hx : 0 < x) (hlogx : 0 < Real.log x) (hCq : 0 < Cq)
    (hlogQpos : 0 < Real.log Q) (hlogQ : Real.log Q ≤ Cq * Real.log x)
    (htransfer : NearAmbientTransfer k (prefixBlockCount x Q) total) :
    (1 / (4 * Cq)) * (x / Real.log x) ≤ (prefixBlockCount x Q : ℝ) ∧
      (1 / (4 * Cq)) * (k : ℝ) * (x / Real.log x) ≤ (total : ℝ) := by
  have hblocks := prefixBlockCount_ge_of_logQ_le hx hlogx hCq hlogQpos hlogQ
  have hcard : (k : ℝ) * (prefixBlockCount x Q : ℝ) ≤ (total : ℝ) :=
    htransfer.k_mul_blocks_le_real
  have hmul : (k : ℝ) * ((1 / (4 * Cq)) * (x / Real.log x)) ≤
      (k : ℝ) * (prefixBlockCount x Q : ℝ) :=
    mul_le_mul_of_nonneg_left hblocks (Nat.cast_nonneg k)
  refine ⟨hblocks, ?_⟩
  calc (1 / (4 * Cq)) * (k : ℝ) * (x / Real.log x) =
        (k : ℝ) * ((1 / (4 * Cq)) * (x / Real.log x)) := by ring
    _ ≤ (k : ℝ) * (prefixBlockCount x Q : ℝ) := hmul
    _ ≤ (total : ℝ) := hcard

/-- Consequence of `log Q ≤ 38 log x`: if `1 ≤ log x` and `log k ≤ log x`,
then `log Q ≤ 38 log x` directly from `prefixQ_log_le`
(`log Q ≤ log x + 30 log k + 7 ≤ 31 log x + 7 ≤ 38 log x`). -/
theorem prefixQ_log_le_of_logk_le_logx {k : ℕ} {x : ℝ} (hk : 1 ≤ k)
    (hx : 1 ≤ x) (hlogx1 : 1 ≤ Real.log x)
    (hlogk_le : Real.log (k : ℝ) ≤ Real.log x) :
    Real.log (prefixQ k x : ℝ) ≤ 38 * Real.log x := by
  have h := prefixQ_log_le hk hx
  linarith

/-- Numeric-constant form of the main conditional lemma: under
`1 ≤ k`, `1 ≤ x`, `1 ≤ log x`, and `log k ≤ log x` (so `log Q ≤ 38 log x`
by `prefixQ_log_le_of_logk_le_logx`), and conditional on
`NearAmbientTransfer` for `Q = prefixQ k x`, the total number of
independent points is at least `(1/152) · k · x/log x`. -/
theorem prefix_total_ge_of_logk_le_logx {k total : ℕ} {x : ℝ} (hk : 1 ≤ k)
    (hx1 : 1 ≤ x) (hlogx1 : 1 ≤ Real.log x)
    (hlogk_le : Real.log (k : ℝ) ≤ Real.log x)
    (htransfer : NearAmbientTransfer k
      (prefixBlockCount x (prefixQ k x : ℝ)) total) :
    (1 / 152) * (k : ℝ) * (x / Real.log x) ≤ (total : ℝ) := by
  have hlogxpos : 0 < Real.log x := by linarith
  have hQ4 : 4 ≤ (prefixQ k x : ℝ) :=
    four_le_prefixQ_real hk (show (0 : ℝ) ≤ x by linarith)
  have hlogQpos : 0 < Real.log (prefixQ k x : ℝ) :=
    Real.log_pos (by linarith)
  have hlogQle38 := prefixQ_log_le_of_logk_le_logx hk hx1 hlogx1 hlogk_le
  have hmain := (prefix_blocks_and_total_ge_of_nearAmbient
    (x := x) (Q := (prefixQ k x : ℝ)) (Cq := 38) (k := k) (total := total)
    (by linarith) hlogxpos (by norm_num) hlogQpos hlogQle38 htransfer).2
  have heq : (1 / (4 * (38 : ℝ))) * (k : ℝ) * (x / Real.log x) =
      (1 / 152) * (k : ℝ) * (x / Real.log x) := by norm_num
  rwa [heq] at hmain

end Erdos787Analytic
