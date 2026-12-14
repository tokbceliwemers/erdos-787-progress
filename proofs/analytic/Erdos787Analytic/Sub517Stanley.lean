import Erdos787Analytic.Sub512Uniform2
import Erdos787Analytic.Sub253UniformHno
import Erdos787Analytic.Sub231WeakFibre
import Erdos787Analytic.Sub209Hp1Prod

/-!
# Sub488 (scratch): is Sub512's Stanley/hole counterexample realizable at
# produced tuples (`ProducedTuple209`)?

Scratch only: `C:\Temp\opencode\sub488_stanley.lean` (+ `.md`).
No edits to `proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub488_stanley.lean` (retry once).
No `sorry` / `native_decide` (plain `decide` on explicit small finsets only).

## Verdict (details + field-by-field tables in the `.md`)

* **Sub512's instance itself is not a produced tuple.**  Its integer lift
  `X'' = [0,N) \ holes ∪ V` fails diagonal avoidance (python: 826 violations
  at `k=3`), fails `hno` (top-`kf` triple), and the hole-filling `Y` fails
  near-ambient `(1+kf⁻²⁹)` by a constant factor `≈1+1/32`.
* **The natural small-doubling Stanley-holed candidate `Xp = I \ M_m`**
  (`I=[0,3^m)`, `M_m` = midpoints of distinct Stanley pairs, so
  `intPairCount Xp V = |V|`, doubling `≤4`) **cannot occur at a produced
  tuple**: the evens obstruction `K_m` (§3, general `m`, Lean-proved) kills
  every `kf ≤ 2^{m-1}+1`; in the complementary branch `kf > 2^{m-1}+1` one
  has `|V| = 2^m ≤ (Dd kf)^198` (§3, Lean-proved via `Dd kf ≥ kf^13`), so
  `UniformInt252`/`YTransfer253` *hold* for this `V` at loss `(Dd kf)^198`.
  Hence Stanley refutes neither (a) `UniformInt252` nor (b) `YTransfer253`
  at produced scale.  Their general truth at produced tuples remains the
  open `YTransfer253` input (Sub253/Sub267); no refutation is claimed.
* **Finite analogue (§1, Lean `decide`)**: the explicit tuple
  `X = Stanley₃∖{0}`, `Y = X ∪ {distinct pair sums}`, `kf=2`, satisfies all
  produced-field *shapes* with relaxed constants (near factor `3` in place
  of `1+kf⁻²⁹`, doubling constant `4` in place of `Dd 2`, `thr/hraw/hkbig`
  dropped — the genuine versions are proved *false* for this tuple in §1),
  and there `¬UniformInt252 X 4` and `¬YTransfer253 X Y 4` hold, while
  `AvgPairWeak231` (hence the `WeightedAt` sum at `kf=2`) **holds** by the
  diagonal lemma (Sub231): `τ₁` adapts to `midRep`, so bad (diagonal-only)
  fibres do not violate the averaged bound.  This isolates the mechanism:
  per-subset statements can fail where the fibre-averaged one survives —
  at analogue constants only.  At genuine scale (c) `WeightedAt` is not
  refuted by Stanley either (a would-be all-bad-fibre `S` has
  `midRep ≈ |S|`, hence `τ₁ ≈ 1/2` and `2τ(2) ≤ 1`); its genuine content
  remains the open MidAvgExt input, not a Stanley counterexample.

Correction to a premise in the task: SSV's `X1`/`Xp` are **not** maximal
sum-free greedy sets.  `SSV46FirstConclusion_of_no_k_sumfree` outputs the
`B'` side of SSV Theorem 4.1 (`sub22_theorem41`, via Lemma 4.2: elements of
`B'` have conflict-degree `≥ n/(2K)`, `K=3kf/2`); `Y0` in `ssv87` is the
canonical filter `{y∈Y : y+y∉Y}` (`sub24_ssv52_diagonal`); `Xp` is the
second Theorem-4.1 application on `Y0∩X`.  Only the exported fields in
`ProducedTuple209` are audited here, plus this degree remark in the `.md`.
-/

open Erdos787Analytic
open scoped Pointwise

set_option maxRecDepth 10000

namespace Erdos787Analytic.Sub517Stanley

open Erdos787Analytic.Sub512Uniform2

/-! ## §1. Finite analogue: `X = Stanley₃ ∖ {0}`, `kf = 2` -/

def X488 : Finset ℤ := {1, 3, 4, 9, 10, 12, 13}

def Y488 : Finset ℤ :=
  {1, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25}

theorem X488_card : X488.card = 7 := by decide
theorem Y488_card : Y488.card = 19 := by decide
theorem X488_add_card : (X488 + X488).card = 23 := by decide
theorem X488_two_nsmul_sub_card : (2 • X488 - 2 • X488).card = 49 := by decide

theorem X488_diag488 : ∀ a ∈ X488, a + a ∉ Y488 := by decide

theorem X488_hno2_488 :
    ∀ K ∈ X488.powersetCard 2, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y488 := by decide

/-- `hno` at `kf=2` in the `ThresholdData` shape, from the powerset check. -/
theorem X488_hno488 :
    ∀ K ⊆ X488, K.card = 2 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y488 := by
  intro K hKX hKcard
  exact X488_hno2_488 K (Finset.mem_powersetCard.mpr ⟨hKX, hKcard⟩)

/-- Diagonal-only pair count: `intPairCount X X = |X| = 7` (Stanley AP-free). -/
theorem intPair488 : Sub252MainTerm.intPairCount X488 X488 = 7 := by
  have h1 : ∀ a ∈ X488, ∀ b ∈ X488, ∀ z ∈ X488, a + b = z + z → a = b := by decide
  unfold Sub252MainTerm.intPairCount
  have hcard : (((X488 ×ˢ X488).filter
      (fun p => p.1 + p.2 ∈ X488.image (fun z => z + z))).card)
      = (X488.image (fun a => (a, a))).card := by
    apply Finset.card_bij (fun p _ => p)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨ha, hb⟩, hmem⟩ := hp
      obtain ⟨z, hz, hzs⟩ := Finset.mem_image.mp hmem
      have hab : p.1 = p.2 := h1 p.1 ha p.2 hb z hz hzs.symm
      rw [Finset.mem_image]
      exact ⟨p.1, ha, Prod.ext rfl hab⟩
    · intro p _ q _ hpq
      exact hpq
    · intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨a, ha, rfl⟩ := hq
      refine ⟨(a, a), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨ha, ha⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have h7 : (X488.image (fun a => (a, a))).card = 7 := by decide
  rw [hcard, h7]
  norm_num

/-- All ordered distinct pairs sum into `Y`: `yPairCount X Y = 42`. -/
theorem yPair488 : Sub253UniformHno.yPairCount253 X488 Y488 = 42 := by
  have hpair : ∀ a ∈ X488, ∀ b ∈ X488, a ≠ b → a + b ∈ Y488 := by decide
  unfold Sub253UniformHno.yPairCount253
  have hcard : (((X488 ×ˢ X488).filter
      (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 ∈ Y488)).card)
      = ((X488 ×ˢ X488).filter (fun p : ℤ × ℤ => p.1 ≠ p.2)).card := by
    apply Finset.card_bij (fun p _ => p)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2⟩, hp.2.1⟩
    · intro p _ q _ hpq
      exact hpq
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨q, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq.1.1, hq.1.2⟩, hq.2, hpair q.1 hq.1.1 q.2 hq.1.2 hq.2⟩
  have h42 : ((X488 ×ˢ X488).filter (fun p : ℤ × ℤ => p.1 ≠ p.2)).card = 42 := by decide
  rw [hcard, h42]
  norm_num

/-- **(a) fails at analogue loss 4**: `¬UniformInt252 X488 4`. -/
theorem not_uniform488 : ¬ Sub252MainTerm.UniformInt252 X488 4 := by
  intro h
  have hle := h X488 (Finset.Subset.refl _)
  rw [X488_card, intPair488] at hle
  norm_num at hle

/-- **(b) fails at analogue loss 4**: `¬YTransfer253 X488 Y488 4`. -/
theorem not_yTransfer488 : ¬ Sub253UniformHno.YTransfer253 X488 Y488 4 := by
  intro h
  have hle := h X488 (Finset.Subset.refl _)
  rw [yPair488, intPair488] at hle
  norm_num at hle

/-- Analogue of `ThresholdData` at `kf=2`: genuine field shapes with the
near factor `1+kf⁻²⁹` replaced by `3`, and `hraw`/`hkbig` dropped
(they are proved false for this tuple below). -/
def ThresholdAnalogue488 (X Y : Finset ℤ) (d : ℕ) : Prop :=
  0 < 2 ∧ X ⊆ Y ∧ (0 : ℤ) ∉ Y ∧ 3 * 2 ≤ X.card ∧ 0 < Y.card ∧
    (∀ K ⊆ X, K.card = 2 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) ∧
    ((Y.card : ℝ) ≤ 3 * (X.card : ℝ)) ∧
    (Y \ X).card ≤ d ∧
    ((d : ℝ) ≤ (Y.card : ℝ) - (X.card : ℝ))

theorem thresholdAnalogue488 : ThresholdAnalogue488 X488 Y488 12 := by
  refine ⟨by norm_num, by decide, by decide, by decide, by decide,
    X488_hno488, ?_, by decide, ?_⟩
  · rw [X488_card, Y488_card]
    norm_num
  · rw [X488_card, Y488_card]
    norm_num

/-- Analogue of `ProducedTuple209`: genuine field shapes with `Dd 2`
replaced by `4` (the genuine bound also holds, see `genuine_double488`
below via `Dd_ge_pow13_488`), and the two threshold fields
(`thr ≤ |X|`, `thr ≤ 691200·C1²·kf²⁹·|Xp|`) dropped (genuinely false here,
see `not_thr488`). -/
def ProducedAnalogue488 {N : ℕ} [NeZero N]
    (X Y Y0 Xp X'' : Finset ℤ) (d : ℕ) (f : ℤ → ZMod N) : Prop :=
  ThresholdAnalogue488 X Y d ∧
  Y0 ⊆ Y ∧
  (∀ y ∈ Y0, y + y ∉ Y) ∧
  Xp ⊆ Y0 ∩ X ∧
  ((Xp + Xp).card : ℝ) ≤ 4 * (Xp.card : ℝ) ∧
  (∀ a ∈ Xp, a + a ∉ Y) ∧
  Xp.Nonempty ∧
  X'' ⊆ Xp ∧
  ((Xp.card : ℝ) / 2 ≤ (X''.card : ℝ)) ∧
  IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N)) f ∧
  4 * (2 • Xp - 2 • Xp).card < N ∧
  N ≤ 8 * (2 • Xp - 2 • Xp).card + 1 ∧
  ((N : ℝ) ≤ 8 * 4 ^ 4 * (Xp.card : ℝ) + 1) ∧
  Odd N

def S488 : Finset (ZMod 197) := X488.image (fun x : ℤ => (x : ZMod 197))

theorem S488_card : S488.card = 7 := by decide

theorem freiman488 : IsAddFreimanIso 2 (↑X488 : Set ℤ) (↑S488 : Set (ZMod 197))
    (fun x : ℤ => (x : ZMod 197)) := by
  apply Sub26FreimanEmb.isAddFreimanIso_zmod_cast_of_interval (lo := (0 : ℤ)) (hi := (13 : ℤ))
  · intro x hx
    fin_cases hx <;> norm_num [X488]
  · norm_num

theorem producedAnalogue488 :
    ProducedAnalogue488 X488 Y488
      (Y488.filter (fun y => y + y ∉ Y488)) X488 X488 12
      (fun x : ℤ => (x : ZMod 197)) := by
  have hXY : X488 ⊆ Y488 := by decide
  have hhalf : (X488.card : ℝ) / 2 ≤ (X488.card : ℝ) := by
    rw [X488_card]
    norm_num
  have hdouble : ((X488 + X488).card : ℝ) ≤ 4 * (X488.card : ℝ) := by
    rw [X488_add_card, X488_card]
    norm_num
  have hNgt : 4 * (2 • X488 - 2 • X488).card < 197 := by
    have h := X488_two_nsmul_sub_card
    omega
  have hNle : 197 ≤ 8 * (2 • X488 - 2 • X488).card + 1 := by
    have h := X488_two_nsmul_sub_card
    omega
  have hNreal : ((197 : ℝ)) ≤ 8 * 4 ^ 4 * (X488.card : ℝ) + 1 := by
    rw [X488_card]
    norm_num
  have hXpsub : X488 ⊆ (Y488.filter (fun y => y + y ∉ Y488)) ∩ X488 := by
    intro a ha
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_filter.mpr ⟨hXY ha, X488_diag488 a ha⟩, ha⟩
  exact ⟨thresholdAnalogue488, Finset.filter_subset _ _,
    fun y hy => (Finset.mem_filter.mp hy).2, hXpsub, hdouble, X488_diag488,
    ⟨1, by decide⟩, Finset.Subset.refl _, hhalf,
    freiman488, hNgt, hNle, hNreal, ⟨98, by norm_num⟩⟩

/-- **(c) survives at the analogue**: `AvgPairWeak231` at `kf=2` for
`S = X488.image (cast)` holds by the diagonal lemma (Sub231), since
`2τ(2) = τ₁/K ≤ 1` (`τ₁ ≤ |S| = 7 ≪ K = 8·exp(726)`). -/
theorem avg488 : Sub231WeakFibre.AvgPairWeak231 (kf := 2)
    S488 (Sub57FinalAssembly.tau1Canon S488) (8 * Real.exp (363 * (2 : ℝ))) := by
  intro r hr1 hr2
  have hr : r = 1 := by omega
  subst hr
  have hSpos : 0 < S488.card := by rw [S488_card]; norm_num
  have hτpos : 0 < Sub57FinalAssembly.tau1Canon S488 :=
    Sub57FinalAssembly.tau1Canon_pos hSpos
  have hKpos : (0 : ℝ) < 8 * Real.exp (363 * (2 : ℝ)) := by positivity
  apply Sub231WeakFibre.avgPairWeak_level_of_two_tau_le_one231 hSpos hτpos hKpos 1
  have hτle : Sub57FinalAssembly.tau1Canon S488 ≤ 7 := by
    have h1 := Sub57FinalAssembly.tau1Canon_le_card (S := S488)
    rw [S488_card] at h1
    exact_mod_cast h1
  have hKge : (5816 : ℝ) ≤ 8 * Real.exp (363 * (2 : ℝ)) := by
    have hexp : (727 : ℝ) ≤ Real.exp (363 * (2 : ℝ)) := by
      have h := Real.add_one_le_exp (363 * (2 : ℝ))
      linarith
    linarith
  have htau44 : Sub44Propagation.tau44 (Sub57FinalAssembly.tau1Canon S488)
      (8 * Real.exp (363 * (2 : ℝ))) (1 + 1)
      = Sub57FinalAssembly.tau1Canon S488 / (8 * Real.exp (363 * (2 : ℝ))) / 2 := by
    unfold Sub44Propagation.tau44
    norm_num
    ring
  rw [htau44]
  have h1 : Sub57FinalAssembly.tau1Canon S488 / (8 * Real.exp (363 * (2 : ℝ))) ≤ 1 := by
    rw [div_le_one hKpos]
    linarith
  linarith [h1, hτpos.le, hKpos.le]

/-- The genuine near field fails for the finite tuple (any `d`):
`19 ≰ (1+2⁻²⁹)·7`.  Hence no genuine `ThresholdData 2 X488 Y488 d`. -/
theorem not_thresholdData488 (d : ℕ) :
    ¬ Sub39FinalAssembly.ThresholdData 2 X488 Y488 d := by
  intro h
  obtain ⟨-, -, -, -, -, -, hnear, -, -, -, -⟩ := h
  rw [X488_card, Y488_card] at hnear
  norm_num at hnear

/-- The genuine `hkbig` field fails at `kf=2`:
`115200 · C1² ≫ 2` (`C1 ≥ 1`). -/
theorem not_hkbig488 :
    ¬ ((115200 : ℝ) * ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 ≤ (2 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ 13 := one_le_pow₀ (by norm_num)
  have hC : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13 :=
          mul_le_mul h1 h2 (by norm_num) (le_trans zero_le_one h1)
  have hsq : (1 : ℝ) ≤ ((2 : ℝ) ^ 36 * ((3 : ℝ) / 2) ^ 13) ^ 2 := one_le_pow₀ hC
  nlinarith

/-- The genuine threshold field fails at `kf=2`, `|X|=7`:
`thr(2) = exp((1/1024)·2¹³·(log4+1)⁹) ≥ exp 8 ≥ 9 > 7`. -/
theorem not_thr488 : ¬ (oneThirteenthThreshold (1 / 1024) 2 ≤ (7 : ℝ)) := by
  have hthr : Real.exp 8 ≤ oneThirteenthThreshold (1 / 1024) 2 := by
    unfold oneThirteenthThreshold
    apply Real.exp_le_exp.mpr
    push_cast
    have hlognn : (0 : ℝ) ≤ Real.log (2 * (2 : ℝ)) :=
      Real.log_nonneg (by norm_num)
    have h1 : (1 : ℝ) ≤ (Real.log (2 * (2 : ℝ)) + 1) ^ 9 :=
      one_le_pow₀ (by linarith)
    have heq : (1 / 1024 : ℝ) * (2 : ℝ) ^ 13 * (Real.log (2 * (2 : ℝ)) + 1) ^ 9
        = 8 * (Real.log (2 * (2 : ℝ)) + 1) ^ 9 := by ring
    rw [heq]
    linarith
  have h9 : (9 : ℝ) ≤ Real.exp 8 := by
    have h := Real.add_one_le_exp (8 : ℝ)
    linarith
  intro hle
  linarith

/-! ## §2. `Dd kf ≥ kf^13` and the dichotomy branch -/

/-- `Dd kf ≥ kf^13` for `1 ≤ kf` (crudely: `2^30 ≥ 1`, `C2 ≥ 1`,
`(3kf/2)^13 ≥ kf^13`). -/
theorem Dd_ge_pow13_488 {kf : ℕ} (hk1 : 1 ≤ kf) :
    (kf : ℝ) ^ 13 ≤ Sub69MdblBound.Dd kf := by
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hC2ge : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) := by
    have harg := Sub69MdblBound.arg_ge_one (k := kf) hk1
    have hceil : ((800 * Sub69MdblBound.C1 ^ 2 * (kf : ℝ) ^ 28) / (1 / 12) ^ 2)
        ≤ (Sub69MdblBound.C2 kf : ℝ) := Nat.le_ceil _
    rw [Sub69MdblBound.ceil_arg_eq] at hceil
    linarith
  have hC2pow : (1 : ℝ) ≤ (Sub69MdblBound.C2 kf : ℝ) ^ 6 := one_le_pow₀ hC2ge
  have hfactor : (kf : ℝ) ^ 13 ≤ (3 * (kf : ℝ) / 2) ^ 13 :=
    pow_le_pow_left₀ hkR (by linarith) 13
  unfold Sub69MdblBound.Dd
  have h230 : (1 : ℝ) ≤ (2 : ℝ) ^ 30 := one_le_pow₀ (by norm_num)
  calc (kf : ℝ) ^ 13 = 1 * 1 * (kf : ℝ) ^ 13 := by ring
    _ ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6 * (3 * (kf : ℝ) / 2) ^ 13 := by
        apply mul_le_mul _ hfactor (pow_nonneg hkR 13) (by positivity)
        calc (1 : ℝ) * 1 ≤ (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6 := by
              rw [one_mul]
              simpa using mul_le_mul h230 hC2pow zero_le_one (le_trans zero_le_one h230)
          _ = (2 : ℝ) ^ 30 * (Sub69MdblBound.C2 kf : ℝ) ^ 6 := rfl

/-- The genuine doubling bound also holds for the finite tuple
(`|X+X| = 23 ≤ Dd(2)·7`, since `Dd 2 ≥ 2^13`). -/
theorem genuine_double488 :
    ((X488 + X488).card : ℝ) ≤ Sub69MdblBound.Dd 2 * (X488.card : ℝ) := by
  have hDd := Dd_ge_pow13_488 (kf := 2) (by norm_num)
  have h8192 : (8192 : ℝ) ≤ Sub69MdblBound.Dd 2 := by
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcast] at hDd
    norm_num at hDd ⊢
    exact hDd
  rw [X488_add_card, X488_card]
  have hmul : (8192 : ℝ) * 7 ≤ Sub69MdblBound.Dd 2 * 7 :=
    mul_le_mul_of_nonneg_right h8192 (by norm_num)
  norm_num at hmul ⊢
  linarith

/-- Dichotomy branch 2: if `kf > 2^m + 1` then `2^{m+1} ≤ (Dd kf)^198`. -/
theorem stanley_card_le_dd198_488 {m kf : ℕ} (hkf : 2 ^ m + 1 < kf) :
    ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
  have hk1 : 1 ≤ kf :=
    le_trans (Nat.succ_le_succ (Nat.zero_le (2 ^ m))) (le_of_lt hkf)
  have hkR : (0 : ℝ) ≤ (kf : ℝ) := Nat.cast_nonneg _
  have hDd := Dd_ge_pow13_488 hk1
  have h1 : ((kf : ℝ) ^ 13) ^ 198 ≤ (Sub69MdblBound.Dd kf) ^ 198 :=
    pow_le_pow_left₀ (pow_nonneg hkR 13) hDd 198
  have h2 : (kf : ℝ) ^ 2574 ≤ (Sub69MdblBound.Dd kf) ^ 198 := by
    have heq : ((kf : ℝ) ^ 13) ^ 198 = (kf : ℝ) ^ 2574 := by rw [← pow_mul]
    rwa [heq] at h1
  refine le_trans ?_ h2
  have hkfR : ((2 ^ m : ℕ) : ℝ) ≤ (kf : ℝ) := by
    have h : 2 ^ m ≤ kf := le_trans (Nat.le_succ _) (le_of_lt hkf)
    exact_mod_cast h
  have hk2R : (2 : ℝ) ≤ (kf : ℝ) := by
    have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h : 2 ≤ kf := le_trans (Nat.succ_le_succ h1pow) (le_of_lt hkf)
    exact_mod_cast h
  have hcast : ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; ring
  rw [hcast]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [Nat.zero_add, pow_one]
    calc (2 : ℝ) ≤ (2 : ℝ) ^ 2574 :=
          le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2574 ≠ 0)
      _ ≤ (kf : ℝ) ^ 2574 := pow_le_pow_left₀ (by norm_num) hk2R 2574
  · have hbase : ((2 : ℝ) ^ m) ≤ (kf : ℝ) := by
      have hcast2 : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
      rwa [hcast2] at hkfR
    calc (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2574 * m) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ m) ^ 2574 := by rw [← pow_mul]; ring_nf
      _ ≤ (kf : ℝ) ^ 2574 := pow_le_pow_left₀ (pow_nonneg (by norm_num) m) hbase 2574

/-! ## §3. Evens obstruction: the holed interval `I \ M_m` is not produced -/

theorem mem_stanley_succ488 {m a : ℕ} :
    a ∈ stanley487 (m + 1) ↔ (∃ t ∈ stanley487 m, a = 3 * t)
      ∨ (∃ t ∈ stanley487 m, a = 3 * t + 1) := by
  simp only [stanley487, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩

theorem two_mul_lt_stanley488 {m a : ℕ} (ha : a ∈ stanley487 m) : 2 * a < 3 ^ m := by
  induction m generalizing a with
  | zero =>
      simp only [stanley487, Finset.mem_singleton] at ha
      subst ha
      norm_num
  | succ m ih =>
      rw [mem_stanley_succ488] at ha
      have h3 : (0 : ℕ) < 3 ^ m := pow_pos (by norm_num) m
      rcases ha with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have h := ih ht
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
        omega
      · have h := ih ht
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
        omega

theorem mem_three_pow_add488 :
    ∀ {j : ℕ} {i : ℕ}, i ∈ stanley487 j → 3 ^ j + i ∈ stanley487 (j + 1) := by
  intro j
  induction j with
  | zero =>
      intro i hi
      simp only [stanley487, Finset.mem_singleton] at hi
      subst hi
      simp only [pow_zero]
      rw [mem_stanley_succ488]
      exact Or.inr ⟨0, by simp [stanley487], by norm_num⟩
  | succ j ih =>
      intro i hi
      rw [mem_stanley_succ488] at hi
      have hpow : (3 : ℕ) ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
      rcases hi with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have h1 : 3 ^ (j + 1) + 3 * t = 3 * (3 ^ j + t) := by rw [hpow]; ring
        rw [h1, mem_stanley_succ488]
        exact Or.inl ⟨3 ^ j + t, ih ht, rfl⟩
      · have h1 : 3 ^ (j + 1) + (3 * t + 1) = 3 * (3 ^ j + t) + 1 := by rw [hpow]; ring
        rw [h1, mem_stanley_succ488]
        exact Or.inr ⟨3 ^ j + t, ih ht, rfl⟩

/-- Midpoint set (in ℕ) of distinct Stanley pairs. -/
def mid488 (m : ℕ) : Finset ℕ :=
  (((stanley487 m) ×ˢ (stanley487 m)).filter
    (fun p => p.1 ≠ p.2 ∧ (p.1 + p.2) % 2 = 0)).image (fun p => (p.1 + p.2) / 2)

/-- The holed interval in ℤ: `[0, 3^m) \ midpoints`. -/
def Xp488 (m : ℕ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) ((3 : ℤ) ^ m - 1)) \ ((mid488 m).image (fun n : ℕ => (n : ℤ)))

theorem mem_Xp488_iff {m : ℕ} {z : ℕ} (hz3 : z < 3 ^ m) :
    ((z : ℤ) ∈ Xp488 m) ↔ z ∉ mid488 m := by
  unfold Xp488
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨-, hnot⟩
    intro hz
    apply hnot
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  · intro hnot
    constructor
    · rw [Finset.mem_Icc]
      constructor
      · exact Int.natCast_nonneg z
      · have h1 : (z : ℤ) ≤ (3 : ℤ) ^ m - 1 := by
          have hz' : z + 1 ≤ 3 ^ m := hz3
          have hcast : ((z + 1 : ℕ) : ℤ) ≤ ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast hz'
          push_cast at hcast
          linarith [hcast]
        exact h1
    · intro hmem
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hmem
      have hbz' : b = z := by exact_mod_cast hbz
      subst hbz'
      exact hnot hb

theorem not_mem_mid488_upper {m i : ℕ} (_hi : i ∈ stanley487 m) :
    (2 * 3 ^ m + 2 * i) ∉ mid488 (m + 1) := by
  intro hmem
  unfold mid488 at hmem
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨ha, hb⟩, hne, heven⟩ := hp
  have hsum : p.1 + p.2 = 2 * (2 * 3 ^ m + 2 * i) := by omega
  have h2a := two_mul_lt_stanley488 ha
  have h2b := two_mul_lt_stanley488 hb
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  have h3pos : 0 < 3 ^ m := pow_pos (by norm_num) m
  omega

theorem not_mem_mid488_midpoint {m i j : ℕ} (_hi : i ∈ stanley487 m) (_hj : j ∈ stanley487 m) :
    (2 * 3 ^ m + i + j) ∉ mid488 (m + 1) := by
  intro hmem
  unfold mid488 at hmem
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨ha, hb⟩, hne, heven⟩ := hp
  have hsum : p.1 + p.2 = 2 * (2 * 3 ^ m + i + j) := by omega
  have h2a := two_mul_lt_stanley488 ha
  have h2b := two_mul_lt_stanley488 hb
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  have h3pos : 0 < 3 ^ m := pow_pos (by norm_num) m
  omega

theorem not_mem_mid488_three_pow_add {m i : ℕ} (hi : i ∈ stanley487 m) :
    (3 ^ m + i) ∉ mid488 (m + 1) := by
  intro hmem
  unfold mid488 at hmem
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨ha, hb⟩, hne, heven⟩ := hp
  have hsum : p.1 + p.2 = 2 * (3 ^ m + i) := by omega
  exact hne (stanley487_ap_free ha hb (mem_three_pow_add488 hi) hsum)

theorem not_mem_mid488_zero {m : ℕ} : (0 : ℕ) ∉ mid488 m := by
  intro hmem
  unfold mid488 at hmem
  obtain ⟨p, hp, hpz⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨ha, hb⟩, hne, heven⟩ := hp
  omega

/-- The even obstruction set at exponent `m+1`: `{0} ∪ {2·3^m+2i}`. -/
def K488 (m : ℕ) : Finset ℤ :=
  insert 0 (((stanley487 m).image (fun i : ℕ => ((2 * 3 ^ m + 2 * i : ℕ) : ℤ))))

theorem K488_card (m : ℕ) : (K488 m).card = 2 ^ m + 1 := by
  have himg : (((stanley487 m).image (fun i : ℕ => ((2 * 3 ^ m + 2 * i : ℕ) : ℤ)))).card
      = 2 ^ m := by
    rw [Finset.card_image_of_injective _ (by
      intro a b hab
      have h1 : (2 * 3 ^ m + 2 * a : ℤ) = (2 * 3 ^ m + 2 * b : ℤ) := hab
      have h2 : 2 * 3 ^ m + 2 * a = 2 * 3 ^ m + 2 * b := by exact_mod_cast h1
      omega), stanley487_card]
  have h0not : (0 : ℤ) ∉ ((stanley487 m).image (fun i : ℕ => ((2 * 3 ^ m + 2 * i : ℕ) : ℤ))) := by
    intro hmem
    obtain ⟨i, -, hi0⟩ := Finset.mem_image.mp hmem
    have hpos : (0 : ℤ) < ((2 * 3 ^ m + 2 * i : ℕ) : ℤ) := by
      exact_mod_cast (by positivity : 0 < 2 * 3 ^ m + 2 * i)
    omega
  unfold K488
  rw [Finset.card_insert_of_notMem h0not, himg]

theorem K488_subset_Xp488 (m : ℕ) : K488 m ⊆ Xp488 (m + 1) := by
  intro x hx
  unfold K488 at hx
  rw [Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · have h0mem : (((0 : ℕ) : ℤ) ∈ Xp488 (m + 1)) :=
      (mem_Xp488_iff (show (0 : ℕ) < 3 ^ (m + 1) from pow_pos (by norm_num) _)).mpr
        not_mem_mid488_zero
    exact h0mem
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hlt : 2 * 3 ^ m + 2 * i < 3 ^ (m + 1) := by
      have h2i := two_mul_lt_stanley488 hi
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
      omega
    rw [mem_Xp488_iff hlt]
    exact not_mem_mid488_upper hi

theorem K488_midpoints_Xp488 (m : ℕ) :
    ∀ a ∈ K488 m, ∀ b ∈ K488 m, a ≠ b → ∃ z ∈ Xp488 (m + 1), a + b = z + z := by
  intro a ha b hb hab
  unfold K488 at ha hb
  rw [Finset.mem_insert] at ha hb
  have key : ∀ {u v : ℕ} (hu : u ∈ stanley487 m) (hv : v ∈ stanley487 m),
      ∃ z ∈ Xp488 (m + 1), ((2 * 3 ^ m + 2 * u : ℕ) : ℤ)
        + ((2 * 3 ^ m + 2 * v : ℕ) : ℤ) = z + z := by
    intro u v hu hv
    have hlt : 2 * 3 ^ m + u + v < 3 ^ (m + 1) := by
      have h2u := two_mul_lt_stanley488 hu
      have h2v := two_mul_lt_stanley488 hv
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
      omega
    refine ⟨((2 * 3 ^ m + u + v : ℕ) : ℤ), ?_, by push_cast; ring⟩
    rw [mem_Xp488_iff hlt]
    exact not_mem_mid488_midpoint hu hv
  have key0 : ∀ {v : ℕ} (hv : v ∈ stanley487 m),
      ∃ z ∈ Xp488 (m + 1), (0 : ℤ) + ((2 * 3 ^ m + 2 * v : ℕ) : ℤ) = z + z := by
    intro v hv
    have hlt : 3 ^ m + v < 3 ^ (m + 1) := by
      have h2v := two_mul_lt_stanley488 hv
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
      omega
    refine ⟨((3 ^ m + v : ℕ) : ℤ), ?_, by push_cast; ring⟩
    rw [mem_Xp488_iff hlt]
    exact not_mem_mid488_three_pow_add hv
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact key0 hv
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, hzs⟩ := key0 hu
    exact ⟨z, hz, by rw [add_comm]; exact hzs⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact key hu hv

/-- Abstract evens obstruction: a `kf`-set of evens in `Xp ⊆ X` whose
pairwise midpoints lie in `Xp` contradicts `hno` + diagonal avoidance. -/
theorem false_of_evens_obstruction488 {kf : ℕ} {X Y Xp K : Finset ℤ}
    (hXpX : Xp ⊆ X) (hKXp : K ⊆ Xp) (hKcard : K.card = kf)
    (hdiag : ∀ a ∈ Xp, a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y)
    (hmid : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∃ z ∈ Xp, a + b = z + z) : False := by
  obtain ⟨a, haK, b, hbK, habne, habY⟩ := hno K (hKXp.trans hXpX) hKcard
  obtain ⟨z, hzXp, hz⟩ := hmid a haK b hbK habne
  exact hdiag z hzXp (hz ▸ habY)

/-- **General evens obstruction**: the holed interval `Xp488 (m+1)` admits
no produced-like data (diag avoidance + `hno` at any `kf ≤ 2^m+1`). -/
theorem no_produced_Xp488 {m kf : ℕ} (hkf : kf ≤ 2 ^ m + 1) {X Y : Finset ℤ}
    (hXpX : Xp488 (m + 1) ⊆ X)
    (hdiag : ∀ a ∈ Xp488 (m + 1), a + a ∉ Y)
    (hno : ∀ K ⊆ X, K.card = kf → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ a + b ∈ Y) : False := by
  have hKcard : (K488 m).card = 2 ^ m + 1 := K488_card m
  obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq (s := K488 m) (n := kf)
    (by rw [hKcard]; exact hkf)
  exact false_of_evens_obstruction488 (K := K') hXpX
    (hK'sub.trans (K488_subset_Xp488 m)) hK'card hdiag hno
    (fun a ha b hb hab => K488_midpoints_Xp488 m a (hK'sub ha) b (hK'sub hb) hab)

end Erdos787Analytic.Sub517Stanley

#print axioms Erdos787Analytic.Sub517Stanley.not_uniform488
#print axioms Erdos787Analytic.Sub517Stanley.not_yTransfer488
#print axioms Erdos787Analytic.Sub517Stanley.producedAnalogue488
#print axioms Erdos787Analytic.Sub517Stanley.avg488
#print axioms Erdos787Analytic.Sub517Stanley.no_produced_Xp488
#print axioms Erdos787Analytic.Sub517Stanley.stanley_card_le_dd198_488
