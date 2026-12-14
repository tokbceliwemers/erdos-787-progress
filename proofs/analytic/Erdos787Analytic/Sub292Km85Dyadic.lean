import Erdos787Analytic.Sub287Km85
import Erdos787Analytic.FourierSmoothing

/-!
# Sub263: Schoen--Sisask dyadic-shell argument for KM Lemma 8.5

Scratch only: `C:\Temp\opencode\sub263_km85dyadic.lean` (+ report
`C:\Temp\opencode\sub263_km85dyadic.md`). No edits to `proofs/`,
`verify_all.py`, `README.md`, `PROOF_STATUS.md`. No `sorry`/`native_decide`.
Verify with `lake env lean C:\Temp\opencode\sub263_km85dyadic.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

## What the paper actually does (correction to the assignment premise)

KM Lemma 8.5 (`main.tex` lines 2363--2386) has **no proof in KM**; it is
quoted as a special case of Schoen--Sisask, *Roth's theorem for four
variables* (Forum Math. Sigma 4 (2016), e5), Theorem 5.4 (unnumbered
"Lemma 5.4" in KM's elaboration). The Schoen--Sisask proof is **not** a
sum over dyadic shells of `|f̂|`: it is a two-way split at the *fixed*
threshold `Spec_{1/2}(μ_X)`, where the off-spectrum side is damped by
the `k`-fold smoothing `|μ̂_X|^k ≤ 2^{-k} ≤ εη^{1/2}`. This file
formalizes that argument in dyadic-shell form (the two-way split is
shell `0` versus shells `j ≥ 1` plus tail; each shell `j ≥ 1` decays
like `(1/2)^{jk} ≤ (1/2)^k`), which is a faithful strengthening of the
paper's estimate (5.1), and then assembles the budget-fixed KM-shaped
statement modulo exactly one flagged hypothesis: the Croot--Sisask
almost-period set (Schoen--Sisask Thm 5.1/5.2), packaged below as
`hcs263`/`hD263` in `exists_km85_budget_fixed263`.

Unconditional here: dyadic shell partition + summation
(`sum_filter_gt_eq_sum_shells263`, `dyadic_sum_le263`), the Fourier
smoothing bound (`norm_smoothed_le_of_shells263`), the indicator
triple-product Cauchy--Schwarz bound (`sum_norm_triple_indFun263_le`),
the smoothed triple invariance
(`norm_smoothed_triple_le263`), the threshold-`1/2` Chang--Sanders
rank/radius via the in-tree clean theorem, and the pure-real KM budget
algebra (`km_budget263`).
-/

open Erdos787Analytic

namespace Erdos787Analytic.Sub292Km85Dyadic

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Dyadic shells -/

/-- The `j`-th dyadic shell of a weight `w : chars → ℝ`:
`{ψ | 2^{-(j+1)} < w ψ ≤ 2^{-j}}` (with `(1/2)^j` written out). -/
noncomputable def shell263 (w : AddChar G ℂ → ℝ) (j : ℕ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ψ => (1 / 2 : ℝ) ^ (j + 1) < w ψ ∧ w ψ ≤ (1 / 2 : ℝ) ^ j)

theorem mem_shell263 {w : AddChar G ℂ → ℝ} {j : ℕ} {ψ : AddChar G ℂ} :
    ψ ∈ shell263 w j ↔ (1 / 2 : ℝ) ^ (j + 1) < w ψ ∧ w ψ ≤ (1 / 2 : ℝ) ^ j := by
  simp [shell263]

theorem half_pow_succ_le_half263 (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
  rw [pow_succ]
  have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (1 / 2 : ℝ) ^ j * (1 / 2) ≤ 1 * (1 / 2) :=
        mul_le_mul_of_nonneg_right h1 (by norm_num)
    _ = 1 / 2 := one_mul _

/-- **Dyadic partition**: the superlevel set `{ψ | 2^{-K} < w ψ}` is the
disjoint union of shells `0, …, K-1` (for `w ≤ 1`). -/
theorem sum_filter_gt_eq_sum_shells263 {w : AddChar G ℂ → ℝ} (hw1 : ∀ ψ, w ψ ≤ 1)
    (F : AddChar G ℂ → ℝ) : ∀ K : ℕ,
    (∑ ψ ∈ Finset.univ.filter (fun ψ => (1 / 2 : ℝ) ^ K < w ψ), F ψ) =
      ∑ j ∈ Finset.range K, ∑ ψ ∈ shell263 w j, F ψ := by
  intro K
  induction K with
  | zero =>
      have hempty : Finset.univ.filter (fun ψ => (1 / 2 : ℝ) ^ (0 : ℕ) < w ψ) = ∅ := by
        ext ψ
        constructor
        · intro hψ
          have hlt := (Finset.mem_filter.mp hψ).2
          have hle := hw1 ψ
          simp at hlt
          exact absurd hle (not_le_of_gt hlt)
        · intro hψ
          simp at hψ
      rw [hempty]
      simp
  | succ K ih =>
      have hpowlt : (1 / 2 : ℝ) ^ (K + 1) < (1 / 2 : ℝ) ^ K := by
        rw [pow_succ]
        have hpos : (0 : ℝ) < (1 / 2) ^ K := by positivity
        nlinarith
      have hunion : Finset.univ.filter (fun ψ => (1 / 2 : ℝ) ^ (K + 1) < w ψ)
          = (Finset.univ.filter (fun ψ => (1 / 2 : ℝ) ^ K < w ψ)) ∪ shell263 w K := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          mem_shell263]
        constructor
        · intro h
          by_cases hle : w ψ ≤ (1 / 2 : ℝ) ^ K
          · exact Or.inr ⟨h, hle⟩
          · exact Or.inl (lt_of_not_ge hle)
        · rintro (h | h)
          · exact lt_trans hpowlt h
          · exact h.1
      have hdisj : Disjoint (Finset.univ.filter (fun ψ => (1 / 2 : ℝ) ^ K < w ψ))
          (shell263 w K) := by
        rw [Finset.disjoint_left]
        intro ψ h1 h2
        have hlt : (1 / 2 : ℝ) ^ K < w ψ := (Finset.mem_filter.mp h1).2
        have hle : w ψ ≤ (1 / 2 : ℝ) ^ K := (mem_shell263.mp h2).2
        linarith
      rw [hunion, Finset.sum_union hdisj, ih, Finset.sum_range_succ]

/-- **Dyadic shell bound** (the Schoen--Sisask estimate (5.1) in shell
form): if `0 ≤ w ≤ 1`, `0 ≤ d ≤ 2`, the weight `a ≥ 0`, and `d ψ ≤ ν`
whenever `w ψ > 1/2` (shell `0`, i.e. `Spec_{1/2}`), then for every
`K ≥ 1`,
`Σ_ψ aψ (wψ)^k (dψ) ≤ (ν + 2·2^{-k}) Σ_ψ aψ`.
Shell `j ≥ 1` contributes through `(wψ)^k ≤ (2^{-j})^k ≤ 2^{-k}`; the
tail `{w ≤ 2^{-K}}` likewise. Masses of shells and tail sum to the
total mass, so no factor of `K` appears. -/
theorem dyadic_sum_le263 {a w d : AddChar G ℂ → ℝ} {ν : ℝ} {k K : ℕ}
    (hK : 1 ≤ K) (hν : 0 ≤ ν)
    (ha : ∀ ψ, 0 ≤ a ψ) (hw0 : ∀ ψ, 0 ≤ w ψ) (hw1 : ∀ ψ, w ψ ≤ 1)
    (hd0 : ∀ ψ, 0 ≤ d ψ) (hd2 : ∀ ψ, d ψ ≤ 2)
    (hclose : ∀ ψ, (1 / 2 : ℝ) < w ψ → d ψ ≤ ν) :
    (∑ ψ, a ψ * (w ψ) ^ k * d ψ) ≤ (ν + 2 * (1 / 2 : ℝ) ^ k) * (∑ ψ, a ψ) := by
  classical
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hsplitF := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ψ => (1 / 2 : ℝ) ^ (K' + 1) < w ψ) (fun ψ => a ψ * (w ψ) ^ k * d ψ)
  have hsplitA := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ψ => (1 / 2 : ℝ) ^ (K' + 1) < w ψ) a
  have hgtF := sum_filter_gt_eq_sum_shells263 hw1 (fun ψ => a ψ * (w ψ) ^ k * d ψ) (K' + 1)
  have hgtA := sum_filter_gt_eq_sum_shells263 hw1 a (K' + 1)
  rw [Finset.sum_range_succ'] at hgtF hgtA
  have hsumF : (∑ ψ, a ψ * (w ψ) ^ k * d ψ) =
      (∑ ψ ∈ shell263 w 0, a ψ * (w ψ) ^ k * d ψ) +
        (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ * (w ψ) ^ k * d ψ) +
        (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ),
          a ψ * (w ψ) ^ k * d ψ) := by
    linarith [hsplitF, hgtF]
  have hsumA : (∑ ψ, a ψ) =
      (∑ ψ ∈ shell263 w 0, a ψ) +
        (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ) +
        (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ), a ψ) := by
    linarith [hsplitA, hgtA]
  -- Shell 0: closeness.
  have hshell0 : (∑ ψ ∈ shell263 w 0, a ψ * (w ψ) ^ k * d ψ) ≤
      ν * (∑ ψ ∈ shell263 w 0, a ψ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ψ hψ
    have hgt : (1 / 2 : ℝ) < w ψ := by
      have h := (mem_shell263.mp hψ).1
      simpa using h
    have hwle1 : w ψ ≤ 1 := by
      have h := (mem_shell263.mp hψ).2
      simpa using h
    have hwk : (w ψ) ^ k ≤ 1 := pow_le_one₀ (hw0 ψ) hwle1
    calc a ψ * (w ψ) ^ k * d ψ ≤ a ψ * 1 * ν :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwk (ha ψ)) (hclose ψ hgt) (hd0 ψ)
            (mul_nonneg (ha ψ) zero_le_one)
      _ = ν * a ψ := by ring
  -- Shells j+1: decay (1/2)^k.
  have hshellj : ∀ j : ℕ, (∑ ψ ∈ shell263 w (j + 1), a ψ * (w ψ) ^ k * d ψ) ≤
      (2 * (1 / 2 : ℝ) ^ k) * (∑ ψ ∈ shell263 w (j + 1), a ψ) := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ψ hψ
    have hwle : w ψ ≤ 1 / 2 :=
      le_trans (mem_shell263.mp hψ).2 (half_pow_succ_le_half263 j)
    have hwk : (w ψ) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (hw0 ψ) hwle k
    calc a ψ * (w ψ) ^ k * d ψ ≤ a ψ * (1 / 2 : ℝ) ^ k * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwk (ha ψ)) (hd2 ψ) (hd0 ψ)
            (mul_nonneg (ha ψ) (by positivity))
      _ = (2 * (1 / 2 : ℝ) ^ k) * a ψ := by ring
  have hrestF : (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ * (w ψ) ^ k * d ψ) ≤
      (2 * (1 / 2 : ℝ) ^ k) *
        (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hshellj j
  -- Tail: decay (1/2)^k.
  have htail : (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ),
        a ψ * (w ψ) ^ k * d ψ) ≤
      (2 * (1 / 2 : ℝ) ^ k) *
        (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ), a ψ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ψ hψ
    have hle : w ψ ≤ (1 / 2 : ℝ) ^ (K' + 1) :=
      le_of_not_gt (Finset.mem_filter.mp hψ).2
    have hwle : w ψ ≤ 1 / 2 := le_trans hle (half_pow_succ_le_half263 K')
    have hwk : (w ψ) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (hw0 ψ) hwle k
    calc a ψ * (w ψ) ^ k * d ψ ≤ a ψ * (1 / 2 : ℝ) ^ k * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwk (ha ψ)) (hd2 ψ) (hd0 ψ)
            (mul_nonneg (ha ψ) (by positivity))
      _ = (2 * (1 / 2 : ℝ) ^ k) * a ψ := by ring
  have hM0le : (∑ ψ ∈ shell263 w 0, a ψ) ≤ ∑ ψ, a ψ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ψ _ _ => ha ψ)
  have hrestAeq : (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ) +
        (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ), a ψ) =
      (∑ ψ, a ψ) - (∑ ψ ∈ shell263 w 0, a ψ) := by
    linarith [hsumA]
  calc (∑ ψ, a ψ * (w ψ) ^ k * d ψ)
      = (∑ ψ ∈ shell263 w 0, a ψ * (w ψ) ^ k * d ψ) +
          (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ * (w ψ) ^ k * d ψ) +
          (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ),
            a ψ * (w ψ) ^ k * d ψ) := hsumF
    _ ≤ ν * (∑ ψ ∈ shell263 w 0, a ψ) +
          (2 * (1 / 2 : ℝ) ^ k) *
            (∑ j ∈ Finset.range K', ∑ ψ ∈ shell263 w (j + 1), a ψ) +
          (2 * (1 / 2 : ℝ) ^ k) *
            (∑ ψ ∈ Finset.univ.filter (fun ψ => ¬(1 / 2 : ℝ) ^ (K' + 1) < w ψ), a ψ) := by
        linarith [hshell0, hrestF, htail]
    _ = ν * (∑ ψ ∈ shell263 w 0, a ψ) +
          (2 * (1 / 2 : ℝ) ^ k) * ((∑ ψ, a ψ) - (∑ ψ ∈ shell263 w 0, a ψ)) := by
        rw [← hrestAeq]; ring
    _ ≤ ν * (∑ ψ ∈ shell263 w 0, a ψ) +
          (2 * (1 / 2 : ℝ) ^ k) * ((∑ ψ, a ψ) - (∑ ψ ∈ shell263 w 0, a ψ)) +
          ν * ((∑ ψ, a ψ) - (∑ ψ ∈ shell263 w 0, a ψ)) := by
        linarith [mul_nonneg hν (sub_nonneg.mpr hM0le)]
    _ ≤ ν * (∑ ψ ∈ shell263 w 0, a ψ) +
          (2 * (1 / 2 : ℝ) ^ k) * ((∑ ψ, a ψ) - (∑ ψ ∈ shell263 w 0, a ψ)) +
          ν * ((∑ ψ, a ψ) - (∑ ψ ∈ shell263 w 0, a ψ)) +
          (2 * (1 / 2 : ℝ) ^ k) * (∑ ψ ∈ shell263 w 0, a ψ) := by
        linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (1 / 2) ^ k by positivity)
          (Finset.sum_nonneg (s := shell263 w 0) (fun ψ _ => ha ψ))]
    _ = (ν + 2 * (1 / 2 : ℝ) ^ k) * (∑ ψ, a ψ) := by ring

/-! ## §2. Fourier smoothing bound from the shells -/

theorem norm_char_sub_one_le_two263 (ψ : AddChar G ℂ) (t : G) : ‖ψ t - 1‖ ≤ 2 :=
  Erdos787Analytic.Sub287Km85.norm_char_sub_one_le_two ψ t

/-- **Smoothed translation bound** (Schoen--Sisask (5.1)): translating
`μ^{(k)} * F` (in-tree `convExp (iterConv μ k) F`) by `t` costs at most
`(ν + 2·2^{-k}) Σ_ψ ‖F̂ψ‖` when `‖ψt - 1‖ ≤ ν` on
`{ψ | ‖μ̂ψ‖ > 1/2}`. Proved here from `dyadic_sum_le263` (shell form of
the in-tree two-way split `norm_sub_translate_conv_iter_le_split`). -/
theorem norm_smoothed_le_of_shells263 {μ F : G → ℂ} {k : ℕ} {ν : ℝ}
    (hν : 0 ≤ ν) (hμ1 : ∀ ψ, ‖fourierCoeff μ ψ‖ ≤ 1) {t x : G}
    (hclose : ∀ ψ, (1 / 2 : ℝ) < ‖fourierCoeff μ ψ‖ → ‖ψ t - 1‖ ≤ ν) :
    ‖convExp (iterConv μ k) F (x + t) - convExp (iterConv μ k) F x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ k) * (∑ ψ, ‖fourierCoeff F ψ‖) := by
  refine le_trans norm_sub_translate_conv_iter_le ?_
  have heq : (∑ γ, ‖fourierCoeff μ γ‖ ^ k * ‖fourierCoeff F γ‖ * ‖γ t - 1‖) =
      ∑ γ, ‖fourierCoeff F γ‖ * (‖fourierCoeff μ γ‖) ^ k * ‖γ t - 1‖ :=
    Finset.sum_congr rfl fun γ _ => by ring
  rw [heq]
  exact dyadic_sum_le263 (K := 1) (by norm_num) hν
    (fun ψ => norm_nonneg _) (fun ψ => norm_nonneg _) hμ1
    (fun ψ => norm_nonneg _) (fun ψ => norm_char_sub_one_le_two263 ψ t) hclose

/-! ## §3. Indicator triple product (the Cauchy--Schwarz step) -/

/-- Indicator function of a finset, as a complex-valued function. -/
noncomputable def indFun263 (A : Finset G) : G → ℂ :=
  fun x => if x ∈ A then 1 else 0

theorem norm_indFun263_sq (A : Finset G) (x : G) :
    ‖indFun263 A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := by
  unfold indFun263
  split_ifs <;> simp

theorem sum_norm_indFun263_sq (A : Finset G) :
    (∑ x, ‖indFun263 A x‖ ^ 2) = (A.card : ℝ) := by
  rw [Finset.sum_congr rfl (fun x _ => norm_indFun263_sq A x), Finset.sum_ite_mem,
    Finset.univ_inter]
  simp

theorem norm_fourierCoeff_indFun263_le (A : Finset G) (ψ : AddChar G ℂ) :
    ‖fourierCoeff (indFun263 A) ψ‖ ≤ (A.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  have hcardpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold fourierCoeff indFun263
  have hterm : ∀ x : G,
      ‖(if x ∈ A then (1 : ℂ) else 0) * (starRingEnd ℂ) (ψ x)‖ =
        if x ∈ A then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx, AddChar.norm_apply]
  have hnorminv : ‖((Fintype.card G : ℂ))⁻¹‖ = ((Fintype.card G : ℝ))⁻¹ := by simp
  calc ‖((Fintype.card G : ℂ))⁻¹ *
          ∑ x, (if x ∈ A then (1 : ℂ) else 0) * (starRingEnd ℂ) (ψ x)‖
      = ((Fintype.card G : ℝ))⁻¹ *
          ‖∑ x, (if x ∈ A then (1 : ℂ) else 0) * (starRingEnd ℂ) (ψ x)‖ := by
        rw [norm_mul, hnorminv]
    _ ≤ ((Fintype.card G : ℝ))⁻¹ *
          (∑ x, ‖(if x ∈ A then (1 : ℂ) else 0) * (starRingEnd ℂ) (ψ x)‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcardpos.le)
    _ = ((Fintype.card G : ℝ))⁻¹ * (A.card : ℝ) := by
        rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_ite_mem,
          Finset.univ_inter]
        simp
    _ = (A.card : ℝ) / (Fintype.card G : ℝ) := by
        rw [div_eq_mul_inv, mul_comm]

theorem sum_norm_sq_fourierCoeff_indFun263 (A : Finset G) :
    (∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ ^ 2) =
      (A.card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  rw [← Erdos787Analytic.Sub287Km85.l2sq262_eq_sum]
  unfold Erdos787Analytic.Sub287Km85.l2sq262
  rw [sum_norm_indFun263_sq, div_eq_mul_inv, mul_comm]

/-- **Cauchy--Schwarz for two indicators** (in tree normalization):
`Σ_ψ ‖M̂ψ‖‖L̂ψ‖ ≤ √((|M|/|G|)(|L|/|G|))`. -/
theorem sum_norm_mul_norm_indFun263_le (M L : Finset G) :
    (∑ ψ, ‖fourierCoeff (indFun263 M) ψ‖ * ‖fourierCoeff (indFun263 L) ψ‖) ≤
      Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ψ => ‖fourierCoeff (indFun263 M) ψ‖)
    (fun ψ => ‖fourierCoeff (indFun263 L) ψ‖)
  rw [sum_norm_sq_fourierCoeff_indFun263, sum_norm_sq_fourierCoeff_indFun263] at hCS
  have hnn : 0 ≤ ∑ ψ, ‖fourierCoeff (indFun263 M) ψ‖ *
      ‖fourierCoeff (indFun263 L) ψ‖ :=
    Finset.sum_nonneg fun ψ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hCS

/-- **Triple product bound** (Schoen--Sisask's closing Cauchy--Schwarz):
`Σ_ψ ‖Âψ‖‖M̂ψ‖‖L̂ψ‖ ≤ (|A|/|G|)·√((|M|/|G|)(|L|/|G|))`, using only the
trivial bound `‖Âψ‖ ≤ |A|/|G|` on the first factor. This is the step
that replaces Sub287's `‖(μ_X*μ_Y)̂‖₁ ≤ √((|G|/|X|)(|G|/|Y|))`. -/
theorem sum_norm_triple_indFun263_le (A M L : Finset G) :
    (∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ * ‖fourierCoeff (indFun263 M) ψ‖ *
        ‖fourierCoeff (indFun263 L) ψ‖) ≤
      ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  have hcardnn : (0 : ℝ) ≤ (A.card : ℝ) / (Fintype.card G : ℝ) := by positivity
  calc (∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ * ‖fourierCoeff (indFun263 M) ψ‖ *
          ‖fourierCoeff (indFun263 L) ψ‖)
      ≤ ∑ ψ, ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          (‖fourierCoeff (indFun263 M) ψ‖ * ‖fourierCoeff (indFun263 L) ψ‖) := by
        apply Finset.sum_le_sum
        intro ψ _
        have h1 : ‖fourierCoeff (indFun263 A) ψ‖ * ‖fourierCoeff (indFun263 M) ψ‖ *
              ‖fourierCoeff (indFun263 L) ψ‖ =
            ‖fourierCoeff (indFun263 A) ψ‖ *
              (‖fourierCoeff (indFun263 M) ψ‖ * ‖fourierCoeff (indFun263 L) ψ‖) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (norm_fourierCoeff_indFun263_le A ψ)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          (∑ ψ, ‖fourierCoeff (indFun263 M) ψ‖ * ‖fourierCoeff (indFun263 L) ψ‖) := by
        rw [Finset.mul_sum]
    _ ≤ ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_norm_mul_norm_indFun263_le M L) hcardnn

/-! ## §4. Smoothed triple invariance -/

/-- **Smoothed triple invariance** (Schoen--Sisask Thm 5.4, Fourier
step, unconditional): for `F₀ = 1_A * 1_M * 1_L` (tree `convExp`
normalization), `X` nonempty, closeness `ν` on
`{ψ | ‖μ̂_X ψ‖ > 1/2}`,
`‖(μ_X^{(k)} * F₀)(x+t) − (μ_X^{(k)} * F₀)(x)‖
 ≤ (ν + 2·2^{-k})·(|A|/|G|)·√((|M|/|G|)(|L|/|G|))`. -/
theorem norm_smoothed_triple_le263 {A M L X : Finset G} (hX : X.Nonempty)
    {k : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {t x : G}
    (hclose : ∀ ψ, (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset X) ψ‖ →
      ‖ψ t - 1‖ ≤ ν) :
    ‖convExp (iterConv (densityOfSubset X) k)
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
      convExp (iterConv (densityOfSubset X) k)
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ k) *
        (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)))) := by
  classical
  refine le_trans (norm_smoothed_le_of_shells263 hν
    (fun ψ => norm_fourierCoeff_densityOfSubset_le_one hX ψ) hclose) ?_
  have hF1 : ∀ ψ, ‖fourierCoeff
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) ψ‖ =
      ‖fourierCoeff (indFun263 A) ψ‖ * ‖fourierCoeff (indFun263 M) ψ‖ *
        ‖fourierCoeff (indFun263 L) ψ‖ := by
    intro ψ
    rw [fourierCoeff_convExp, fourierCoeff_convExp, norm_mul, norm_mul]
  have hsumEq : (∑ ψ, ‖fourierCoeff
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) ψ‖) =
      ∑ ψ, ‖fourierCoeff (indFun263 A) ψ‖ * ‖fourierCoeff (indFun263 M) ψ‖ *
        ‖fourierCoeff (indFun263 L) ψ‖ :=
    Finset.sum_congr rfl fun ψ _ => hF1 ψ
  rw [hsumEq]
  exact mul_le_mul_of_nonneg_left (sum_norm_triple_indFun263_le A M L)
    (add_nonneg hν (by positivity))

/-- The `η^{1/2}` cancellation: `√(|M|/|L|) · (|A|/|G|)√((|M|/|G|)(|L|/|G|))
= (|A|/|G|)(|M|/|G|)`. -/
theorem sqrt_eta_mul_triple_bound263 {A M L : Finset G}
    (hM : M.Nonempty) (hL : L.Nonempty) :
    Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) *
        (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)))) =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) * ((M.card : ℝ) / (Fintype.card G : ℝ)) := by
  have hM0 : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hM
  have hL0 : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hL
  have hG0 : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprod : ((M.card : ℝ) / (L.card : ℝ)) *
        (((M.card : ℝ) / (Fintype.card G : ℝ)) *
          ((L.card : ℝ) / (Fintype.card G : ℝ))) =
      ((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 := by
    field_simp
  calc Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) *
          (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
              ((L.card : ℝ) / (Fintype.card G : ℝ))))
      = ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          (Real.sqrt ((M.card : ℝ) / (L.card : ℝ)) *
            Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
              ((L.card : ℝ) / (Fintype.card G : ℝ)))) := by ring
    _ = ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity), hprod]
    _ = ((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ)) := by
        rw [Real.sqrt_sq (by positivity)]

/-- Generic triangle step: if smoothing by `S` moves `F0` by at most
`δ` pointwise and `S` itself moves by at most `β` under the shift,
then `F0` moves by at most `2δ + β`. -/
theorem norm_translate_le_of_smoothed263 {F0 S : G → ℂ} {t x : G} {δ β : ℝ}
    (h1 : ‖S (x + t) - F0 (x + t)‖ ≤ δ) (h2 : ‖S x - F0 x‖ ≤ δ)
    (h3 : ‖S (x + t) - S x‖ ≤ β) :
    ‖F0 (x + t) - F0 x‖ ≤ δ + β + δ := by
  have hdecomp : F0 (x + t) - F0 x =
      -(S (x + t) - F0 (x + t)) + (S (x + t) - S x) + (S x - F0 x) := by ring
  calc ‖F0 (x + t) - F0 x‖
      = ‖-(S (x + t) - F0 (x + t)) + (S (x + t) - S x) + (S x - F0 x)‖ := by
        rw [hdecomp]
    _ ≤ ‖S (x + t) - F0 (x + t)‖ + ‖S (x + t) - S x‖ + ‖S x - F0 x‖ :=
        le_trans (norm_add_le _ _)
          (add_le_add
            (le_trans (norm_add_le _ _)
              (add_le_add (le_of_eq (norm_neg _)) le_rfl)) le_rfl)
    _ ≤ δ + β + δ := add_le_add (add_le_add h1 h3) h2

/-! ## §5. Assembly modulo the Croot--Sisask set (flagged hypothesis) -/

set_option maxHeartbeats 800000 in
/-- **Budget-fixed KM Lemma 8.5 form, modulo the Croot--Sisask
hypothesis `hcs263`.**

Flagged hypothesis (exactly Schoen--Sisask Thm 5.1/5.2, *not* proved
here and not in-tree at this normalization): there are a set
`T ⊆ B` (here `X_T`, after the harmless translation `T ↦ T - z`
which leaves `‖μ̂‖` unchanged) and `k` such that smoothing by
`μ_T^{(k)}` moves `F₀ = 1_A * 1_M * 1_L` by at most `ε`-scale
pointwise (`hcs263`), and `T` is dense enough in `B` that
`2 log(2|B|/|T|) + 2 log 2 ≤ D263` (`hD263`), where in the paper
`D263 ≍ ε^{-2} k² log(2/η) log(2K)` with
`k ≍ log(2/(εη))`, `η = |M|/|L|`, `K` the doubling of `A` against
`B`. Everything else — Chang--Sanders at the fixed threshold
`δ = 1/2`, the dyadic/Fourier step, the triangle-inequality
transfer from the smoothed to the unsmoothed convolution, rank
`|Γ₀ ∪ Δ| ≤ |Γ₀| + 4·D263`, and the explicit radius floor — is
proved here from in-tree inputs. The conclusion is
`‖F₀(·+t) − F₀‖∞ ≤ 4ε·(|A|/|G|)(|M|/|G|)` for `t ∈ B'`
(rescaling `ε ↦ ε/4` gives KM's `ε`; see report). -/
theorem exists_km85_budget_fixed263 {Γ₀ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2) (hreg : IsRegularBohr Γ₀ ρ)
    (hdpos : 0 < (Γ₀.card : ℝ))
    {A M L X_T : Finset G} (hXTsub : X_T ⊆ bohrSet Γ₀ ρ) (hXT : X_T.Nonempty)
    (hM : M.Nonempty) (hL : L.Nonempty)
    {ε ν η D263 : ℝ} (hε0 : 0 ≤ ε) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hηdef : η = (M.card : ℝ) / (L.card : ℝ))
    (hνle : ν ≤ ε * Real.sqrt η)
    {k : ℕ} (hdecay2 : 2 * (1 / 2 : ℝ) ^ k ≤ ε * Real.sqrt η)
    (hcs263 : ∀ x : G,
      ‖convExp (iterConv (densityOfSubset X_T) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))))
    (hD263 : 2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X_T.card : ℝ)) +
        2 * Real.log 2 ≤ D263) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ' : ℝ),
      0 < ρ' ∧ ρ' ≤ ρ ∧ IsRegularBohr (Γ₀ ∪ Δ) ρ' ∧
      ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 ∧
      (((ρ * ν * (1 / 2 : ℝ) ^ 2) /
          (1000000 * (Γ₀.card : ℝ) ^ 2 *
            (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X_T.card : ℝ)) +
              2 * Real.log 2)))) ≤ 2 * ρ') ∧
      (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) ∧
      (∀ γ ∈ Finset.univ.filter
          (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
            ‖fourierCoeff (densityOfSubset X_T) ψ‖),
        ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν) ∧
      (∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
        ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
          4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
            ((M.card : ℝ) / (Fintype.card G : ℝ)))) := by
  classical
  obtain ⟨Δ, _hΔsub, hΔcard, ρ'', hρ''pos, hρ''le, _hρ''ν, hfloor, hcloseΔ⟩ :=
    exists_dissociated_bohr_closeness_clean (Γ := Γ₀) (ρ := ρ)
      hρ0 hρ2 hreg hdpos hXTsub hXT (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num) hν0 hν1
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg'⟩ :=
    exists_isRegularBohr_dilate (Γ := Γ₀ ∪ Δ) (ρ := ρ'') hρ''pos
      (le_trans hρ''le hρ2)
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by linarith [hρ''pos] : (0 : ℝ) < ρ'' / 2) hρ'lo
  have hρ'leρ : ρ' ≤ ρ := le_trans hρ'hi hρ''le
  have hclose' : ∀ γ ∈ Finset.univ.filter
        (fun ψ : AddChar G ℂ => (1 / 2 : ℝ) ≤
          ‖fourierCoeff (densityOfSubset X_T) ψ‖),
      ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ‖γ t - 1‖ ≤ ν := by
    intro γ hγ t ht
    exact hcloseΔ γ hγ t (bohrSet_mono hρ'hi ht)
  have hΔle : (Δ.card : ℝ) ≤
      4 * (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X_T.card : ℝ)) +
        2 * Real.log 2) := by
    have h14 : ((1 / 2 : ℝ)) ^ 2 = 1 / 4 := by norm_num
    rw [h14] at hΔcard
    linarith
  have hcardunion : ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + (Δ.card : ℝ) := by
    exact_mod_cast Finset.card_union_le Γ₀ Δ
  have hrank : ((Γ₀ ∪ Δ).card : ℝ) ≤ (Γ₀.card : ℝ) + 4 * D263 := by
    linarith [hcardunion, hΔle, hD263]
  have hfloor' : ((ρ * ν * (1 / 2 : ℝ) ^ 2) /
        (1000000 * (Γ₀.card : ℝ) ^ 2 *
          (1 + (2 * Real.log ((2 * ((bohrSet Γ₀ ρ).card : ℝ)) / (X_T.card : ℝ)) +
            2 * Real.log 2)))) ≤ 2 * ρ' := by
    refine le_trans hfloor (by linarith [hρ'lo])
  have hsize : (((ρ' / 10) ^ (Γ₀ ∪ Δ).card) * (Fintype.card G : ℝ) ≤
        ((bohrSet (Γ₀ ∪ Δ) ρ').card : ℝ)) :=
    pow_card_mul_le_card_bohrSet hρ'pos.le (le_trans hρ'leρ hρ2)
  -- Smoothed-translate bound, with the η^{1/2} cancellation.
  have hTBnn : (0 : ℝ) ≤ ((A.card : ℝ) / (Fintype.card G : ℝ)) *
      Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
        ((L.card : ℝ) / (Fintype.card G : ℝ))) := by positivity
  have hscale_eq : Real.sqrt η *
        (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
            ((L.card : ℝ) / (Fintype.card G : ℝ)))) =
      ((A.card : ℝ) / (Fintype.card G : ℝ)) *
        ((M.card : ℝ) / (Fintype.card G : ℝ)) := by
    rw [hηdef]
    exact sqrt_eta_mul_triple_bound263 hM hL
  have hinvar : ∀ t ∈ bohrSet (Γ₀ ∪ Δ) ρ', ∀ x : G,
      ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        4 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
    intro t ht x
    have hclose_t : ∀ ψ, (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset X_T) ψ‖ →
        ‖ψ t - 1‖ ≤ ν := by
      intro ψ hψ
      exact hclose' ψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ.le⟩) t ht
    have hsm := norm_smoothed_triple_le263 (A := A) (M := M) (L := L) (X := X_T)
      (k := k) hXT hν0.le hclose_t (t := t) (x := x)
    have hfactor : ν + 2 * (1 / 2 : ℝ) ^ k ≤ 2 * (ε * Real.sqrt η) := by
      linarith [hνle, hdecay2]
    have hsmle : ‖convExp (iterConv (densityOfSubset X_T) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
        convExp (iterConv (densityOfSubset X_T) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x‖ ≤
        2 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
      calc ‖convExp (iterConv (densityOfSubset X_T) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
            convExp (iterConv (densityOfSubset X_T) k)
              (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x‖
          ≤ (2 * (ε * Real.sqrt η)) *
              (((A.card : ℝ) / (Fintype.card G : ℝ)) *
                Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
                  ((L.card : ℝ) / (Fintype.card G : ℝ)))) :=
            le_trans hsm (mul_le_mul_of_nonneg_right hfactor hTBnn)
        _ = 2 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
            rw [show (2 * (ε * Real.sqrt η)) *
                  (((A.card : ℝ) / (Fintype.card G : ℝ)) *
                    Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
                      ((L.card : ℝ) / (Fintype.card G : ℝ)))) =
                2 * ε * (Real.sqrt η *
                  (((A.card : ℝ) / (Fintype.card G : ℝ)) *
                    Real.sqrt (((M.card : ℝ) / (Fintype.card G : ℝ)) *
                      ((L.card : ℝ) / (Fintype.card G : ℝ))))) by ring,
              hscale_eq]
        _ = 2 * ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
              ((M.card : ℝ) / (Fintype.card G : ℝ))) := by ring
    have h1 : ‖convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (iterConv (densityOfSubset X_T) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t)‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := by
      rw [norm_sub_rev]
      exact hcs263 (x + t)
    have h3 : ‖convExp (iterConv (densityOfSubset X_T) k)
          (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
        convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x‖ ≤
        ε * (((A.card : ℝ) / (Fintype.card G : ℝ)) *
          ((M.card : ℝ) / (Fintype.card G : ℝ))) := hcs263 x
    have hdecomp : convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x =
        (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) (x + t) -
          convExp (iterConv (densityOfSubset X_T) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t)) +
        (convExp (iterConv (densityOfSubset X_T) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) (x + t) -
          convExp (iterConv (densityOfSubset X_T) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x) +
        (convExp (iterConv (densityOfSubset X_T) k)
            (convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L)) x -
          convExp (convExp (indFun263 A) (indFun263 M)) (indFun263 L) x) := by ring
    have h1' := h1
    rw [norm_sub_rev] at h1'
    have hgen := norm_translate_le_of_smoothed263 h1' h3 hsmle
    refine le_trans hgen (le_of_eq ?_)
    ring
  exact ⟨Δ, ρ', hρ'pos, hρ'leρ, hreg', hrank, hfloor', hsize, hclose', hinvar⟩

/-! ## §6. Choosing the smoothing power, and the KM budget algebra -/

theorem exists_pow_half_le263 {τ : ℝ} (hτ : 0 < τ) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ τ := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hev := hlim.eventually (Iio_mem_nhds hτ)
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨k, hk.le⟩

theorem log_two_le_of_eta_ge263 {η : ℝ} {s : ℕ}
    (hη : 0 < η) (hηlb : 1 / (2 : ℝ) ^ s ≤ η) :
    Real.log (2 / η) ≤ ((s : ℝ) + 1) * Real.log 2 ∧
      1 / η ≤ (2 : ℝ) ^ s := by
  have h1η : 1 / η ≤ (2 : ℝ) ^ s := by
    have h := one_div_le_one_div_of_le (a := 1 / (2 : ℝ) ^ s) (b := η)
      (by positivity) hηlb
    simpa using h
  have h2η : 2 / η ≤ (2 : ℝ) ^ (s + 1) := by
    have heq : (2 : ℝ) / η = 2 * (1 / η) := by rw [div_eq_mul_inv, one_div]
    rw [heq, pow_succ']
    exact mul_le_mul_of_nonneg_left h1η (by norm_num)
  refine ⟨?_, h1η⟩
  calc Real.log (2 / η) ≤ Real.log ((2 : ℝ) ^ (s + 1)) :=
        Real.log_le_log (by positivity) h2η
    _ = ((s : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow]
        push_cast
        ring

theorem log_two_div_le_of_eta_ge263 {ε η : ℝ} {s : ℕ}
    (hε : 0 < ε) (hη : 0 < η) (hηlb : 1 / (2 : ℝ) ^ s ≤ η) :
    Real.log (2 / (ε * η)) ≤ Real.log (2 / ε) + (s : ℝ) * Real.log 2 := by
  obtain ⟨hlogη, h1η⟩ := log_two_le_of_eta_ge263 hη hηlb
  have h2η : 2 / η ≤ (2 : ℝ) ^ (s + 1) := by
    have heq : (2 : ℝ) / η = 2 * (1 / η) := by rw [div_eq_mul_inv, one_div]
    rw [heq, pow_succ']
    exact mul_le_mul_of_nonneg_left h1η (by norm_num)
  have hle : 2 / (ε * η) ≤ (2 : ℝ) ^ (s + 1) / ε := by
    have heq : (2 : ℝ) / (ε * η) = (2 / η) / ε := by
      rw [div_div, mul_comm η ε]
    rw [heq]
    exact (div_le_div_iff_of_pos_right hε).mpr h2η
  calc Real.log (2 / (ε * η)) ≤ Real.log ((2 : ℝ) ^ (s + 1) / ε) :=
        Real.log_le_log (by positivity) hle
    _ = ((s : ℝ) + 1) * Real.log 2 - Real.log ε := by
        rw [Real.log_div (by positivity) (ne_of_gt hε), Real.log_pow]
        push_cast
        ring
    _ = Real.log (2 / ε) + (s : ℝ) * Real.log 2 := by
        rw [Real.log_div (by norm_num) (ne_of_gt hε)]
        ring

theorem log_two_mul_le_of_K_le263 {K : ℝ} {d : ℕ}
    (hK0 : 0 < K) (hK : K ≤ (2 : ℝ) ^ d) :
    Real.log (2 * K) ≤ ((d : ℝ) + 1) * Real.log 2 := by
  have hle : 2 * K ≤ (2 : ℝ) ^ (d + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hK (by norm_num)
  calc Real.log (2 * K) ≤ Real.log ((2 : ℝ) ^ (d + 1)) :=
        Real.log_le_log (by positivity) hle
    _ = ((d : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow]
        push_cast
        ring

/-- **KM budget algebra** (pure reals): under the KM parameter
relations `η ≥ 2^{-s}`, `1 ≤ K ≤ 2^d`, `k ≤ log(2/(εη)) + 1`, and the
Croot--Sisask density budget
`D ≤ ε^{-2} k² log(2/η) log(2K)`, one gets
`D ≤ (log 2)² (d+1)(s+1) · U² / ε²` with
`U = (s+1) log 2 + (log(2/ε) + 1)`. Combining with
`U² ≤ 2((s+1)log 2)² + 2(log(2/ε)+1)²` (Young, in the report) gives
KM's `O(ds³/ε² + ds·log(1/ε)²/ε²)` shape. -/
theorem km_budget263 {d s : ℕ} {ε η K k D : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηlb : 1 / (2 : ℝ) ^ s ≤ η)
    (hK0 : 0 < K) (hK : K ≤ (2 : ℝ) ^ d) (hK1 : 1 ≤ K)
    (hk0 : 0 ≤ k) (hk : k ≤ Real.log (2 / (ε * η)) + 1)
    (hD : D ≤ (1 / ε ^ 2) * k ^ 2 * Real.log (2 / η) * Real.log (2 * K)) :
    D ≤ (Real.log 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1) *
        (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 / ε ^ 2 := by
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨hlogη, _h1η⟩ := log_two_le_of_eta_ge263 hη hηlb
  have hlogεη := log_two_div_le_of_eta_ge263 hε hη hηlb
  have hlogK := log_two_mul_le_of_K_le263 hK0 hK
  have hlogηnn : (0 : ℝ) ≤ Real.log (2 / η) := by
    apply Real.log_nonneg
    rw [one_le_div hη]
    linarith
  have hlogKnn : (0 : ℝ) ≤ Real.log (2 * K) := by
    apply Real.log_nonneg
    linarith
  have hSnn : (0 : ℝ) ≤ ((s : ℝ) + 1) * Real.log 2 := by positivity
  have hDvnn : (0 : ℝ) ≤ ((d : ℝ) + 1) * Real.log 2 := by positivity
  have hεηle : ε * η ≤ 1 := by
    calc ε * η ≤ 1 * 1 := mul_le_mul hε1 hη1 hη.le (by norm_num)
      _ = 1 := one_mul _
  have hlogεηnn : (0 : ℝ) ≤ Real.log (2 / (ε * η)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    linarith [hεηle, hε, hη]
  have hsL : (s : ℝ) * Real.log 2 ≤ ((s : ℝ) + 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by simp) hlog2nn
  have hkup : Real.log (2 / (ε * η)) + 1 ≤
      ((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1) := by
    linarith [hlogεη, hsL]
  have hkle : k ≤ ((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1) :=
    le_trans hk hkup
  have hU0 : (0 : ℝ) ≤ ((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1) := by
    linarith [hkup, hlogεηnn]
  have hk2 : k ^ 2 ≤ (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 :=
    pow_le_pow_left₀ hk0 hkle 2
  have hstep1 : (1 / ε ^ 2) * k ^ 2 * Real.log (2 / η) * Real.log (2 * K) ≤
      (1 / ε ^ 2) * (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 *
        (((s : ℝ) + 1) * Real.log 2) * (((d : ℝ) + 1) * Real.log 2) := by
    have hinner : (1 / ε ^ 2) * k ^ 2 * Real.log (2 / η) ≤
        (1 / ε ^ 2) * (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 *
          (((s : ℝ) + 1) * Real.log 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk2 (by positivity)) hlogη hlogηnn
        (mul_nonneg (by positivity) (sq_nonneg _))
    have hrightnn : (0 : ℝ) ≤ (1 / ε ^ 2) *
        (((s : ℝ) + 1) * Real.log 2 + (Real.log (2 / ε) + 1)) ^ 2 *
        (((s : ℝ) + 1) * Real.log 2) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hSnn
    exact mul_le_mul hinner hlogK hlogKnn hrightnn
  refine le_trans hD (le_trans hstep1 (le_of_eq ?_))
  rw [div_eq_mul_inv]
  ring

/-- Young step: `U² ≤ 2S² + 2L²`. -/
theorem young_sq_add263 {S L : ℝ} : (S + L) ^ 2 ≤ 2 * S ^ 2 + 2 * L ^ 2 := by
  nlinarith [sq_nonneg (S - L)]

end Erdos787Analytic.Sub292Km85Dyadic

#print axioms Erdos787Analytic.Sub292Km85Dyadic.dyadic_sum_le263
#print axioms Erdos787Analytic.Sub292Km85Dyadic.norm_smoothed_triple_le263
#print axioms Erdos787Analytic.Sub292Km85Dyadic.exists_km85_budget_fixed263
#print axioms Erdos787Analytic.Sub292Km85Dyadic.km_budget263
