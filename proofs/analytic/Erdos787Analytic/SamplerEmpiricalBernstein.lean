import Erdos787Analytic.SamplerBernsteinTail

/-!
# Empirical Bernstein tail and shift iteration for the relative sampler

This module proves the first analytic ingredients of §1 of the internally
audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, equations (4)--(9)):

* `chernoff_filter_le_of_mgf`: the one-sided Chernoff bound from a
  moment-generating bound;
* `empirical_bernstein_tail`: for Bernoulli summands with mean `f`, the
  probability that the empirical deviation excess
  `(|avg - f| - u f)_+` exceeds `τ` is at most `2 exp (-m u τ)` — equation
  (4) of the audit, via the verified `m`-fold mgf bound
  (`mgf_fin_prod_le_of_bounded`) with the two-case choice of `λ`
  (`λ = T / (2mf)` when `τ ≤ f`, `λ = 1` when `f < τ`);
* `shift_le_of_abs_le`: the pointwise shift inequality (8);
* `iterate_shift_le` and `iterate_shift_le_eps`: iterating (8) `r` times
  with per-step error averages at most `ζ = ε / (1000 r)` and
  `u ≤ 1/2` gives the averaged bound `ε / 8` of equation (9), assuming
  `((1+u)/(1-u))^r ≤ 3 / 2` (which holds for `u = 1 / (100 r)`).

The passage from the tail bound (4) to the moment bound (5), the
tuple-counting step (7), and the Bohr-set regularity inputs are not
proved here.
-/

namespace Erdos787Analytic

open Finset

/-- One-sided Chernoff bound from an mgf bound. -/
theorem chernoff_filter_le_of_mgf {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} (hw0 : ∀ a, 0 ≤ w a) {Z : Ω → ℝ} {lam T B : ℝ}
    (hlam : 0 ≤ lam) (hmgf : ∑ a, w a * Real.exp (lam * Z a) ≤ B) :
    ∑ a ∈ Finset.univ.filter (fun a => T ≤ Z a), w a ≤
      Real.exp (-lam * T) * B := by
  have h1 : Real.exp (lam * T) *
      (∑ a ∈ Finset.univ.filter (fun a => T ≤ Z a), w a) ≤ B := by
    calc Real.exp (lam * T) *
          (∑ a ∈ Finset.univ.filter (fun a => T ≤ Z a), w a)
        = ∑ a ∈ Finset.univ.filter (fun a => T ≤ Z a),
          w a * Real.exp (lam * T) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a => T ≤ Z a),
          w a * Real.exp (lam * Z a) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haT : T ≤ Z a := (Finset.mem_filter.mp ha).2
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haT hlam)) (hw0 a)
      _ ≤ ∑ a, w a * Real.exp (lam * Z a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun a _ _ => mul_nonneg (hw0 a) (Real.exp_pos _).le)
      _ ≤ B := hmgf
  have hpos : (0 : ℝ) < Real.exp (lam * T) := Real.exp_pos _
  calc ∑ a ∈ Finset.univ.filter (fun a => T ≤ Z a), w a
      ≤ B / Real.exp (lam * T) := by
        rw [le_div_iff₀ hpos, mul_comm]
        exact h1
    _ = Real.exp (-lam * T) * B := by
        rw [show (-lam * T) = -(lam * T) by ring, Real.exp_neg, div_eq_mul_inv]
        ring

/-- Empirical Bernstein tail for Bernoulli summands: the probability that
the deviation excess `(|avg - f| - u f)_+` exceeds `τ` is at most
`2 exp (-m u τ)`. -/
theorem empirical_bernstein_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f)
    {m : ℕ} (hm : 1 ≤ m) {u τ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : 0 < τ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω =>
        τ < max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0),
        productWeight (fun _ => w) x ≤
      2 * Real.exp (-(m : ℝ) * u * τ) := by
  classical
  have hf0 : 0 ≤ f := by
    rw [← hf]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hY0 a)
  have hf1 : f ≤ 1 := by
    rw [← hf]
    calc ∑ a, w a * Y a ≤ ∑ a, w a * 1 :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hY1 a) (hw0 a)
      _ = 1 := by simpa using hw1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set v0 : ℝ := ∑ a, w a * (Y a - f) ^ 2 with hv0def
  have hv0nn : 0 ≤ v0 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (sq_nonneg _)
  have hv0le : v0 ≤ f := by
    have hexpand : v0 = (∑ a, w a * Y a ^ 2) - f ^ 2 := by
      have hterm : ∀ a, w a * (Y a - f) ^ 2 =
          w a * Y a ^ 2 - (2 * f) * (w a * Y a) + f ^ 2 * w a := fun a => by ring
      rw [hv0def, Finset.sum_congr rfl fun a _ => hterm a,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hf, hw1]
      ring
    have hY2 : (∑ a, w a * Y a ^ 2) ≤ f := by
      rw [← hf]
      refine Finset.sum_le_sum fun a _ => ?_
      have hle : Y a ^ 2 ≤ Y a := by
        rw [pow_two]
        calc Y a * Y a ≤ Y a * 1 :=
              mul_le_mul_of_nonneg_left (hY1 a) (hY0 a)
          _ = Y a := mul_one _
      exact mul_le_mul_of_nonneg_left hle (hw0 a)
    rw [hexpand]
    have hff : 0 ≤ f ^ 2 := sq_nonneg f
    linarith
  have hmean : ∑ a, w a * (Y a - f) = 0 := by
    have h1 : (∑ a, w a * (Y a - f)) =
        (∑ a, w a * Y a) - f * (∑ a, w a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1, hf, hw1]
    ring
  have hmean' : ∑ a, w a * (f - Y a) = 0 := by
    have h1 : (∑ a, w a * (f - Y a)) =
        f * (∑ a, w a) - (∑ a, w a * Y a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h1, hf, hw1]
    ring
  have hZabs : ∀ a, |Y a - f| ≤ 1 := by
    intro a
    rw [abs_le]
    constructor <;> linarith [hY0 a, hY1 a, hf0, hf1]
  have hZabs' : ∀ a, |f - Y a| ≤ 1 := by
    intro a
    rw [abs_le]
    constructor <;> linarith [hY0 a, hY1 a, hf0, hf1]
  have hmgf_of : ∀ (Zc : Ω → ℝ),
      (∑ a, w a * (Zc a) ^ 2) = v0 →
      (∀ a, |Zc a| ≤ 1) → (∑ a, w a * Zc a = 0) →
      ∀ {lam : ℝ}, |lam| ≤ 1 →
        ∑ x : Fin m → Ω, productWeight (fun _ => w) x *
            Real.exp (lam * sumCoordinate (fun _ a => Zc a) x) ≤
          Real.exp (lam ^ 2 * (m : ℝ) * f) := by
    intro Zc hvar hZc hmeanZ lam hlam
    have h := mgf_fin_prod_le_of_bounded m (fun _ => w) (fun _ a => hw0 a)
      (fun _ => hw1) (fun _ a => Zc a) (fun _ a => hZc a) (fun _ => hmeanZ)
      (fun _ => v0) (fun _ => hvar.symm) hlam
    refine le_trans h ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply Real.exp_le_exp.mpr
    have hnn : (0 : ℝ) ≤ (m : ℝ) * lam ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    calc ((m : ℝ) * (2 * v0)) * lam ^ 2 / 2 = ((m : ℝ) * lam ^ 2) * v0 := by ring
      _ ≤ ((m : ℝ) * lam ^ 2) * f := mul_le_mul_of_nonneg_left hv0le hnn
      _ = lam ^ 2 * (m : ℝ) * f := by ring
  have hvar : (∑ a, w a * (Y a - f) ^ 2) = v0 := rfl
  have hvar' : (∑ a, w a * (f - Y a) ^ 2) = v0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ring
  set T : ℝ := (m : ℝ) * (u * f + τ) with hTdef
  have hone : ∀ (Zc : Ω → ℝ), (∑ a, w a * (Zc a) ^ 2) = v0 →
      (∀ a, |Zc a| ≤ 1) → (∑ a, w a * Zc a = 0) →
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω =>
          T ≤ sumCoordinate (fun _ a => Zc a) x), productWeight (fun _ => w) x ≤
        Real.exp (-(m : ℝ) * u * τ) := by
    intro Zc hvarZc hZc hmeanZc
    have hupper : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
        ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω =>
            T ≤ sumCoordinate (fun _ a => Zc a) x), productWeight (fun _ => w) x ≤
          Real.exp (-lam * T + lam ^ 2 * (m : ℝ) * f) := by
      intro lam hlam0 hlam1
      have hch := chernoff_filter_le_of_mgf
        (w := productWeight (fun _ => w))
        (fun x => Finset.prod_nonneg fun i _ => hw0 (x i))
        (Z := sumCoordinate (fun _ a => Zc a)) (T := T)
        (B := Real.exp (lam ^ 2 * (m : ℝ) * f)) hlam0
        (hmgf_of Zc hvarZc hZc hmeanZc (abs_le.mpr ⟨by linarith, hlam1⟩))
      refine le_trans hch (le_of_eq ?_)
      rw [← Real.exp_add]
    by_cases hfτ : τ ≤ f
    · have hfpos : 0 < f := lt_of_lt_of_le hτ hfτ
      have hmfne : ((m : ℝ) * f) ≠ 0 := mul_ne_zero hmpos.ne' hfpos.ne'
      set lam : ℝ := T / (2 * (m : ℝ) * f) with hlamdef
      have hTnn : 0 ≤ T := by
        rw [hTdef]
        exact mul_nonneg hmpos.le (add_nonneg (mul_nonneg hu0 hf0) hτ.le)
      have hlam0 : 0 ≤ lam := by
        rw [hlamdef]
        exact div_nonneg hTnn (by positivity)
      have hlam1 : lam ≤ 1 := by
        rw [hlamdef, div_le_one (by positivity : (0 : ℝ) < 2 * (m : ℝ) * f)]
        have h1 : u * f ≤ f := by
          have := mul_le_mul_of_nonneg_right hu1 hf0
          simpa using this
        have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hfτ) hmpos.le
        rw [hTdef]
        linarith [h2]
      refine le_trans (hupper lam hlam0 hlam1) ?_
      apply Real.exp_le_exp.mpr
      have hexp_eq : -lam * T + lam ^ 2 * (m : ℝ) * f =
          -(T ^ 2) / (4 * (m : ℝ) * f) := by
        rw [hlamdef]
        field_simp
        ring
      rw [hexp_eq]
      have hgoal : (m : ℝ) * u * τ ≤ T ^ 2 / (4 * (m : ℝ) * f) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ) * f)]
        have h2 : 4 * u * f * τ ≤ (u * f + τ) ^ 2 := by
          nlinarith [sq_nonneg (u * f - τ)]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))
        rw [hTdef]
        nlinarith [h3]
      rw [neg_div, show (-(m : ℝ) * u * τ) = -((m : ℝ) * u * τ) by ring]
      exact neg_le_neg hgoal
    · have hfτ' : f < τ := not_le.mp hfτ
      refine le_trans (hupper 1 zero_le_one le_rfl) ?_
      apply Real.exp_le_exp.mpr
      have hprod : (0 : ℝ) ≤ (m : ℝ) * (1 - u) * (τ - f) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
      rw [hTdef]
      simp only [one_mul, one_pow]
      nlinarith [hprod]
  have hup := hone (fun a => Y a - f) hvar hZabs hmean
  have hlow := hone (fun a => f - Y a) hvar' hZabs' hmean'
  have hsub : Finset.univ.filter (fun x : Fin m → Ω =>
        τ < max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0) ⊆
      (Finset.univ.filter (fun x : Fin m → Ω =>
          T ≤ sumCoordinate (fun _ a => Y a - f) x)) ∪
        (Finset.univ.filter (fun x : Fin m → Ω =>
          T ≤ sumCoordinate (fun _ a => f - Y a) x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    have hdev : τ < |(∑ j, Y (x j)) / (m : ℝ) - f| - u * f := by
      rcases lt_max_iff.mp hx with h | h
      · exact h
      · linarith [hτ]
    have hSplus : sumCoordinate (fun _ a => Y a - f) x =
        (∑ j, Y (x j)) - (m : ℝ) * f := by
      rw [sumCoordinate, Finset.sum_sub_distrib]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hSminus : sumCoordinate (fun _ a => f - Y a) x =
        -sumCoordinate (fun _ a => Y a - f) x := by
      rw [sumCoordinate, sumCoordinate, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hrel : (∑ j, Y (x j)) / (m : ℝ) - f =
        sumCoordinate (fun _ a => Y a - f) x / (m : ℝ) := by
      rw [hSplus]
      field_simp
    rw [hrel] at hdev
    have hdev2 : u * f + τ < |sumCoordinate (fun _ a => Y a - f) x / (m : ℝ)| := by
      linarith [hdev]
    rcases lt_abs.mp hdev2 with h | h
    · left
      have := (lt_div_iff₀ hmpos).mp h
      rw [hTdef]
      rw [mul_comm]
      exact le_of_lt this
    · right
      rw [← neg_div] at h
      have := (lt_div_iff₀ hmpos).mp h
      rw [hSminus, hTdef]
      rw [mul_comm]
      exact le_of_lt this
  have hpwnn : ∀ x ∈ (Finset.univ.filter (fun x : Fin m → Ω =>
          T ≤ sumCoordinate (fun _ a => Y a - f) x)) ∪
        (Finset.univ.filter (fun x : Fin m → Ω =>
          T ≤ sumCoordinate (fun _ a => f - Y a) x)),
      0 ≤ productWeight (fun _ => w) x :=
    fun x _ => Finset.prod_nonneg fun i _ => hw0 (x i)
  have hunion := Finset.sum_union_inter
    (s₁ := Finset.univ.filter (fun x : Fin m → Ω =>
      T ≤ sumCoordinate (fun _ a => Y a - f) x))
    (s₂ := Finset.univ.filter (fun x : Fin m → Ω =>
      T ≤ sumCoordinate (fun _ a => f - Y a) x))
    (f := productWeight (fun _ => w))
  have hinter : 0 ≤ ∑ x ∈ (Finset.univ.filter (fun x : Fin m → Ω =>
        T ≤ sumCoordinate (fun _ a => Y a - f) x)) ∩
      (Finset.univ.filter (fun x : Fin m → Ω =>
        T ≤ sumCoordinate (fun _ a => f - Y a) x)), productWeight (fun _ => w) x :=
    Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => hw0 (x i)
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω =>
          τ < max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0),
          productWeight (fun _ => w) x
      ≤ ∑ x ∈ (Finset.univ.filter (fun x : Fin m → Ω =>
            T ≤ sumCoordinate (fun _ a => Y a - f) x)) ∪
          (Finset.univ.filter (fun x : Fin m → Ω =>
            T ≤ sumCoordinate (fun _ a => f - Y a) x)),
          productWeight (fun _ => w) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hpwnn x hx)
    _ ≤ (∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω =>
            T ≤ sumCoordinate (fun _ a => Y a - f) x),
            productWeight (fun _ => w) x) +
          (∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω =>
            T ≤ sumCoordinate (fun _ a => f - Y a) x),
            productWeight (fun _ => w) x) := by linarith [hunion, hinter]
    _ ≤ Real.exp (-(m : ℝ) * u * τ) + Real.exp (-(m : ℝ) * u * τ) :=
        add_le_add hup hlow
    _ = 2 * Real.exp (-(m : ℝ) * u * τ) := by ring

/-- The deviation excess `max (|fa - f| - u f, 0)` always dominates
`|fa - f| - u f`. -/
theorem abs_sub_le_add_max_sub {u f fa : ℝ} :
    |fa - f| ≤ u * f + max (|fa - f| - u * f) 0 := by
  have h := le_max_left (|fa - f| - u * f) 0
  linarith

/-- Pointwise shift inequality (8) of the audit: from the two deviation
bounds at `x` and `x + t`, the value at the shifted point is at most
`((1 + u) / (1 - u))` times the value at `x` plus the averaged errors
divided by `1 - u`. -/
theorem shift_le_of_abs_le {u fx fxt fa0 eax eax0 : ℝ} (hu : u < 1)
    (h1 : |fa0 - fx| ≤ u * fx + eax0) (h2 : |fa0 - fxt| ≤ u * fxt + eax) :
    fxt ≤ ((1 + u) / (1 - u)) * fx + (eax0 + eax) / (1 - u) := by
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have ha1 := (abs_le.mp h1).2
  have ha2 := (abs_le.mp h2).1
  have key : (1 - u) * fxt ≤ (1 + u) * fx + (eax0 + eax) := by linarith
  calc fxt = ((1 - u) * fxt) / (1 - u) := (mul_div_cancel_left₀ fxt hpos.ne').symm
    _ ≤ ((1 + u) * fx + (eax0 + eax)) / (1 - u) := by gcongr
    _ = ((1 + u) / (1 - u)) * fx + (eax0 + eax) / (1 - u) := by
        rw [add_div, ← div_mul_eq_mul_div]

/-- Iterating a one-step affine bound `F (j + 1) ≤ q F j + δ`. -/
theorem iterate_shift_le {q : ℝ} (hq : 0 ≤ q) {F : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ j, F (j + 1) ≤ q * F j + δ) (r : ℕ) :
    F r ≤ q ^ r * F 0 + δ * (∑ j ∈ Finset.range r, q ^ j) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h2 := mul_le_mul_of_nonneg_left ih hq
      have hsum : (∑ j ∈ Finset.range (r + 1), q ^ j) =
          1 + q * (∑ j ∈ Finset.range r, q ^ j) := by
        calc (∑ j ∈ Finset.range (r + 1), q ^ j) =
            (∑ j ∈ Finset.range r, q ^ (j + 1)) + 1 := by
              rw [Finset.sum_range_succ']
              simp
          _ = 1 + q * (∑ j ∈ Finset.range r, q ^ j) := by
              rw [Finset.mul_sum, add_comm,
                Finset.sum_congr rfl fun j _ => pow_succ' q j]
      calc F (r + 1) ≤ q * F r + δ := hstep r
        _ ≤ q * (q ^ r * F 0 + δ * (∑ j ∈ Finset.range r, q ^ j)) + δ := by
            linarith [h2]
        _ = q ^ (r + 1) * F 0 + δ * (∑ j ∈ Finset.range (r + 1), q ^ j) := by
            rw [hsum, pow_succ]
            ring

/-- Geometric-sum bound for `q ≥ 1`. -/
theorem sum_pow_le_card_mul_pow {q : ℝ} (hq : 1 ≤ q) (r : ℕ) :
    (∑ j ∈ Finset.range r, q ^ j) ≤ (r : ℝ) * q ^ r := by
  calc (∑ j ∈ Finset.range r, q ^ j) ≤ ∑ _j ∈ Finset.range r, q ^ r :=
        Finset.sum_le_sum fun j hj =>
          pow_le_pow_right₀ hq ((Finset.mem_range.mp hj).le)
    _ = (r : ℝ) * q ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Iterated shift bound with the audit's constants: `r` steps of (8) with
`u ≤ 1/2`, per-step error `2ζ / (1 - u)` with `ζ = ε / (1000 r)`, growth
factor `((1+u)/(1-u))^r ≤ 3 / 2`, and initial value at most `ε / 16` give
the final average bound `ε / 8` of equation (9). -/
theorem iterate_shift_le_eps {u ε : ℝ} {F : ℕ → ℝ} {r : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (hstep : ∀ j, F (j + 1) ≤ ((1 + u) / (1 - u)) * F j +
      (2 * (ε / (1000 * (r : ℝ)))) / (1 - u))
    (hqpow : ((1 + u) / (1 - u)) ^ r ≤ 3 / 2)
    (hF0 : F 0 ≤ ε / 16) (hF0nn : 0 ≤ F 0) :
    F r ≤ ε / 8 := by
  set q : ℝ := (1 + u) / (1 - u) with hqdef
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have hq1 : 1 ≤ q := by
    rw [hqdef, one_le_div hpos]
    linarith
  set δ : ℝ := (2 * (ε / (1000 * (r : ℝ)))) / (1 - u) with hδdef
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hδnn : 0 ≤ δ := by
    rw [hδdef]
    exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg hε (by positivity)))
      hpos.le
  have hmain := iterate_shift_le (q := q) (by linarith [hq1] : (0 : ℝ) ≤ q)
    (δ := δ) hstep r
  have hgeom := sum_pow_le_card_mul_pow hq1 r
  have hterm1 : q ^ r * F 0 ≤ (3 / 2) * (ε / 16) :=
    mul_le_mul hqpow hF0 hF0nn (by norm_num)
  have hterm2 : δ * (∑ j ∈ Finset.range r, q ^ j) ≤ ε / 32 := by
    have hle1 : δ * (∑ j ∈ Finset.range r, q ^ j) ≤ δ * ((r : ℝ) * (3 / 2)) :=
      mul_le_mul_of_nonneg_left
        (le_trans hgeom (mul_le_mul_of_nonneg_left hqpow (Nat.cast_nonneg r)))
        hδnn
    refine le_trans hle1 ?_
    have hprod : δ * ((r : ℝ) * (3 / 2)) = (3 * ε) / (1000 * (1 - u)) := by
      rw [hδdef]
      field_simp
    rw [hprod, div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * (1 - u))]
    have hnn : (0 : ℝ) ≤ ε * (1 / 2 - u) :=
      mul_nonneg hε (by linarith)
    nlinarith [hnn]
  have hqpow' : q ^ r ≤ 3 / 2 := hqpow
  linarith [hmain, hterm1, hterm2, hqpow']

end Erdos787Analytic
