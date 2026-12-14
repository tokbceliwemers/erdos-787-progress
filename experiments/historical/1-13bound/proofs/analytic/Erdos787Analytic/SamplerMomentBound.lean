import Erdos787Analytic.SamplerEmpiricalBernstein
import Erdos787Analytic.SamplerTailInterface

/-!
# Layer-cake moment bound for the relative sampler

This module proves the moment bound (5) of §1 of the internally audited
`1/13` synthesis (`paper/luna_1_13_integrated_audit_2026-12-05.md`) from
the empirical Bernstein tail (4) proved in `SamplerEmpiricalBernstein`:
for a random variable `E ∈ [0, 1]` whose tail satisfies
`Pr (E > τ) ≤ 2 exp (-s τ)` for all `τ > 0`, one has
`E [E ^ p] ≤ (120 p / s) ^ p`.  The proof is a finite grid layer cake:
`Y ^ p ≤ ∑_{k<N} (((k+1)/N) ^ p - (k/N) ^ p) 1_{Y > k/N}` by telescoping,
followed by the tail bound, a `j ^ p exp (-j / 4) ≤ (4p) ^ p` estimate
(from `exp t ≥ t ^ p / p !`), and a geometric-sum bound, with
`N = ⌈s⌉₊`.  The corollary `empirical_moment_le` is the sampler moment
bound (5) in the `EmpiricalTailMoment` interface form, with `s = m u`.
-/

namespace Erdos787Analytic

open Finset

/-- `x ^ p * exp (-x / 4) ≤ (4p) ^ p` for `x ≥ 0`, from `exp t ≥ t ^ p / p !`. -/
theorem pow_mul_exp_neg_quarter_le {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    x ^ p * Real.exp (-(x / 4)) ≤ (4 * (p : ℝ)) ^ p := by
  have h := Real.pow_div_factorial_le_exp (x / 4) (by linarith) p
  have hfact : ((p.factorial : ℕ) : ℝ) ≤ (p : ℝ) ^ p := by
    exact_mod_cast Nat.factorial_le_pow p
  have hpf : ((p.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos p).ne'
  have h1 : (x / 4) ^ p * Real.exp (-(x / 4)) ≤ ((p.factorial : ℕ) : ℝ) := by
    have h2 : ((x / 4) ^ p / ((p.factorial : ℕ) : ℝ)) *
          (((p.factorial : ℕ) : ℝ) * Real.exp (-(x / 4))) ≤
        Real.exp (x / 4) * (((p.factorial : ℕ) : ℝ) * Real.exp (-(x / 4))) :=
      mul_le_mul_of_nonneg_right h
        (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    have heq1 : ((x / 4) ^ p / ((p.factorial : ℕ) : ℝ)) *
        (((p.factorial : ℕ) : ℝ) * Real.exp (-(x / 4))) =
        (x / 4) ^ p * Real.exp (-(x / 4)) := by
      field_simp
    have heq2 : Real.exp (x / 4) *
        (((p.factorial : ℕ) : ℝ) * Real.exp (-(x / 4))) =
        ((p.factorial : ℕ) : ℝ) := by
      calc Real.exp (x / 4) * (((p.factorial : ℕ) : ℝ) * Real.exp (-(x / 4)))
          = ((p.factorial : ℕ) : ℝ) *
            (Real.exp (x / 4) * Real.exp (-(x / 4))) := by ring
        _ = ((p.factorial : ℕ) : ℝ) := by
            rw [← Real.exp_add]
            simp
    rwa [heq1, heq2] at h2
  have h4ne : (4 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  calc x ^ p * Real.exp (-(x / 4))
      = (4 : ℝ) ^ p * ((x / 4) ^ p * Real.exp (-(x / 4))) := by
        rw [div_pow]
        field_simp
    _ ≤ (4 : ℝ) ^ p * ((p.factorial : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) p)
    _ ≤ (4 : ℝ) ^ p * (p : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left hfact (pow_nonneg (by norm_num) p)
    _ = (4 * (p : ℝ)) ^ p := by rw [mul_pow]

/-- Geometric sum bound: `∑_{k<N} (exp (-1/4)) ^ k ≤ 5`. -/
theorem sum_exp_neg_quarter_pow_le (N : ℕ) :
    (∑ k ∈ Finset.range N, (Real.exp (-(1 / 4 : ℝ))) ^ k) ≤ 5 := by
  set r : ℝ := Real.exp (-(1 / 4 : ℝ)) with hrdef
  have hrnn : 0 ≤ r := (Real.exp_pos _).le
  have hr45 : r ≤ 4 / 5 := by
    have h := Real.add_one_le_exp (1 / 4 : ℝ)
    rw [hrdef, Real.exp_neg, inv_eq_one_div]
    calc (1 : ℝ) / Real.exp (1 / 4 : ℝ) ≤ 1 / (5 / 4 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 4 / 5 := by norm_num
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hsum_eq : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    have h := geom_sum_mul r N
    linarith [h]
  have hle : (∑ k ∈ Finset.range N, r ^ k) ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1r]
    rw [hsum_eq]
    have hnn : 0 ≤ r ^ N := pow_nonneg hrnn N
    linarith
  refine le_trans hle ?_
  rw [div_le_iff₀ h1r]
  linarith [hr45]

/-- Finite grid layer cake: for `Y ∈ [0, 1]`, `Y ^ p` is at most the
telescoping grid sum of level differences times the level indicators. -/
theorem pow_le_sum_grid {Y : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) {p N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) :
    Y ^ p ≤ ∑ k ∈ Finset.range N,
      ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
        (if (k : ℝ) / (N : ℝ) < Y then 1 else 0) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set j : ℕ := ⌈(N : ℝ) * Y⌉₊ with hjdef
  have hfilter : (Finset.range N).filter (fun k : ℕ => (k : ℝ) / (N : ℝ) < Y) =
      Finset.range (min j N) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hkN, hkY⟩
      have hklt : (k : ℝ) < (N : ℝ) * Y := by
        have h := (div_lt_iff₀ hNpos).mp hkY
        linarith [h]
      have hkj : k < j := by
        rw [hjdef]
        exact_mod_cast lt_of_lt_of_le hklt (Nat.le_ceil _)
      exact lt_min_iff.mpr ⟨hkj, hkN⟩
    · intro hk
      have hkj : k < j := lt_of_lt_of_le hk (Nat.min_le_left j N)
      have hkN : k < N := lt_of_lt_of_le hk (Nat.min_le_right j N)
      refine ⟨hkN, ?_⟩
      have h1 : (k : ℝ) < (N : ℝ) * Y := by
        rw [hjdef] at hkj
        exact Nat.lt_ceil.mp hkj
      rw [div_lt_iff₀ hNpos]
      linarith [h1]
  have hsum_eq : (∑ k ∈ Finset.range N,
        ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
          (if (k : ℝ) / (N : ℝ) < Y then 1 else 0)) =
      (((min j N : ℕ) : ℝ) / (N : ℝ)) ^ p := by
    have hterm : ∀ k ∈ Finset.range N,
        ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
            (if (k : ℝ) / (N : ℝ) < Y then (1 : ℝ) else 0) =
          if (k : ℝ) / (N : ℝ) < Y then
            ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) else 0 := by
      intro k _
      by_cases hk : (k : ℝ) / (N : ℝ) < Y <;> simp [hk]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilter]
    have hcast : ∀ k ∈ Finset.range (min j N),
        ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) =
          (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p := by
      intro k _
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hcast]
    have htele := Finset.sum_range_sub (fun i => (((i : ℝ) / (N : ℝ)) ^ p)) (min j N)
    rw [htele]
    simp only [Nat.cast_zero, zero_div, zero_pow (show p ≠ 0 by omega), sub_zero]
  have hle : Y ≤ ((min j N : ℕ) : ℝ) / (N : ℝ) := by
    rcases le_total j N with hjN | hjN
    · rw [min_eq_left hjN]
      rw [le_div_iff₀ hNpos]
      have h := Nat.le_ceil ((N : ℝ) * Y)
      have hcast : ((j : ℝ)) = ((⌈(N : ℝ) * Y⌉₊ : ℕ) : ℝ) := by rw [hjdef]
      linarith [h]
    · rw [min_eq_right hjN, div_self hNpos.ne']
      exact hY1
  calc Y ^ p ≤ (((min j N : ℕ) : ℝ) / (N : ℝ)) ^ p :=
        pow_le_pow_left₀ hY0 hle p
    _ = ∑ k ∈ Finset.range N,
        ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
          (if (k : ℝ) / (N : ℝ) < Y then 1 else 0) := hsum_eq.symm

/-- Grid-sum bound: the sum of level powers against the exponential tail
is at most `(120 p / s) ^ p`. -/
theorem grid_sum_le {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : 1 ≤ p) :
    (∑ k ∈ Finset.range ⌈s⌉₊,
      (((k : ℝ) + 1) / (⌈s⌉₊ : ℝ)) ^ p *
        (2 * Real.exp (-s * ((k : ℝ) / (⌈s⌉₊ : ℝ))))) ≤
      (120 * (p : ℝ) / s) ^ p := by
  set N : ℕ := ⌈s⌉₊ with hNdef
  have hNge : s ≤ (N : ℝ) := Nat.le_ceil s
  have hNle : (N : ℝ) ≤ 2 * s := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ s by linarith)
    have hcastN : (N : ℝ) = ((⌈s⌉₊ : ℕ) : ℝ) := by rw [hNdef]
    linarith [h, hs, hcastN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hspos : (0 : ℝ) < s := by linarith
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
    have h1 : Real.exp (1 / 4 : ℝ) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hsN : (1 / 2 : ℝ) ≤ s / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    linarith [hNle]
  have hterm : ∀ k : ℕ,
      (((k : ℝ) + 1) / (N : ℝ)) ^ p * (2 * Real.exp (-s * ((k : ℝ) / (N : ℝ)))) ≤
        (6 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p) * (Real.exp (-(1 / 4 : ℝ))) ^ k := by
    intro k
    have hjnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hpowexp : ((k : ℝ) + 1) ^ p * Real.exp (-(((k : ℝ) + 1) / 4)) ≤
        (4 * (p : ℝ)) ^ p :=
      pow_mul_exp_neg_quarter_le hjnn p
    have hexple : Real.exp (-s * ((k : ℝ) / (N : ℝ))) ≤
        Real.exp (1 / 4 : ℝ) * Real.exp (-(((k : ℝ) + 1) / 4)) *
          (Real.exp (-(1 / 4 : ℝ))) ^ k := by
      have h1 : Real.exp (-s * ((k : ℝ) / (N : ℝ))) ≤ Real.exp (-(k : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        have h2 : (1 / 2 : ℝ) * (k : ℝ) ≤ s * ((k : ℝ) / (N : ℝ)) := by
          have h3 := mul_le_mul_of_nonneg_right hsN (Nat.cast_nonneg k)
          have heq : s * ((k : ℝ) / (N : ℝ)) = (s / (N : ℝ)) * (k : ℝ) := by ring
          rw [heq]
          exact h3
        linarith [h2]
      refine le_trans h1 (le_of_eq ?_)
      rw [← Real.exp_nat_mul (-(1 / 4 : ℝ)) k, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc (((k : ℝ) + 1) / (N : ℝ)) ^ p * (2 * Real.exp (-s * ((k : ℝ) / (N : ℝ))))
        = (2 / (N : ℝ) ^ p) *
          (((k : ℝ) + 1) ^ p * Real.exp (-s * ((k : ℝ) / (N : ℝ)))) := by
          rw [div_pow]
          ring
      _ ≤ (2 / (N : ℝ) ^ p) *
          (((k : ℝ) + 1) ^ p * (Real.exp (1 / 4 : ℝ) *
            Real.exp (-(((k : ℝ) + 1) / 4)) * (Real.exp (-(1 / 4 : ℝ))) ^ k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexple (pow_nonneg hjnn p))
            (by positivity)
      _ ≤ (2 / (N : ℝ) ^ p) *
          (((4 * (p : ℝ)) ^ p * 3) * (Real.exp (-(1 / 4 : ℝ))) ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : ((k : ℝ) + 1) ^ p * (Real.exp (1 / 4 : ℝ) *
                Real.exp (-(((k : ℝ) + 1) / 4)) * (Real.exp (-(1 / 4 : ℝ))) ^ k) =
              (((k : ℝ) + 1) ^ p * Real.exp (-(((k : ℝ) + 1) / 4))) *
                (Real.exp (1 / 4 : ℝ) * (Real.exp (-(1 / 4 : ℝ))) ^ k) := by ring
          rw [h3]
          have hfactor : Real.exp (1 / 4 : ℝ) * (Real.exp (-(1 / 4 : ℝ))) ^ k ≤
              3 * (Real.exp (-(1 / 4 : ℝ))) ^ k :=
            mul_le_mul_of_nonneg_right hexp14
              (pow_nonneg (Real.exp_pos _).le k)
          have htarget : (((k : ℝ) + 1) ^ p * Real.exp (-(((k : ℝ) + 1) / 4))) *
                (Real.exp (1 / 4 : ℝ) * (Real.exp (-(1 / 4 : ℝ))) ^ k) =
              (((k : ℝ) + 1) ^ p * Real.exp (-(((k : ℝ) + 1) / 4))) *
                (Real.exp (1 / 4 : ℝ) * (Real.exp (-(1 / 4 : ℝ))) ^ k) := rfl
          calc (((k : ℝ) + 1) ^ p * Real.exp (-(((k : ℝ) + 1) / 4))) *
                (Real.exp (1 / 4 : ℝ) * (Real.exp (-(1 / 4 : ℝ))) ^ k)
              ≤ (4 * (p : ℝ)) ^ p * (3 * (Real.exp (-(1 / 4 : ℝ))) ^ k) :=
                mul_le_mul hpowexp hfactor
                  (mul_nonneg (Real.exp_pos _).le
                    (pow_nonneg (Real.exp_pos _).le k))
                  (pow_nonneg (by positivity) p)
            _ = ((4 * (p : ℝ)) ^ p * 3) * (Real.exp (-(1 / 4 : ℝ))) ^ k := by ring
      _ = (6 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p) * (Real.exp (-(1 / 4 : ℝ))) ^ k := by
          ring
  calc (∑ k ∈ Finset.range N,
        (((k : ℝ) + 1) / (N : ℝ)) ^ p *
          (2 * Real.exp (-s * ((k : ℝ) / (N : ℝ)))))
      ≤ ∑ k ∈ Finset.range N,
        (6 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p) * (Real.exp (-(1 / 4 : ℝ))) ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (6 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p) *
        (∑ k ∈ Finset.range N, (Real.exp (-(1 / 4 : ℝ))) ^ k) :=
        (Finset.mul_sum ..).symm
    _ ≤ (6 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p) * 5 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_quarter_pow_le N) (by positivity)
    _ = 30 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p := by ring
    _ ≤ (120 * (p : ℝ) / s) ^ p := by
        have h1 : 30 * (4 * (p : ℝ)) ^ p / (N : ℝ) ^ p ≤
            30 * (4 * (p : ℝ)) ^ p / s ^ p := by
          refine div_le_div_of_nonneg_left (by positivity) (pow_pos hspos p) ?_
          exact pow_le_pow_left₀ hspos.le hNge p
        have h2 : (30 : ℝ) ≤ (30 : ℝ) ^ p := by
          calc (30 : ℝ) = (30 : ℝ) ^ 1 := by norm_num
            _ ≤ (30 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
        have h3 : 30 * (4 * (p : ℝ)) ^ p / s ^ p ≤
            (30 : ℝ) ^ p * (4 * (p : ℝ)) ^ p / s ^ p := by
          refine div_le_div_of_nonneg_right ?_ (pow_pos hspos p).le
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by positivity) p)
        have h4 : (30 : ℝ) ^ p * (4 * (p : ℝ)) ^ p / s ^ p =
            (120 * (p : ℝ) / s) ^ p := by
          rw [div_pow, ← mul_pow]
          congr 1
          ring
        exact le_trans h1 (le_trans h3 (le_of_eq h4))

/-- Moment bound from an exponential tail: if `E ∈ [0, 1]` and
`Pr (E > τ) ≤ 2 exp (-s τ)` for all `τ > 0`, then
`E [E ^ p] ≤ (120 p / s) ^ p`. -/
theorem moment_le_of_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    {E : Ω → ℝ} (hE0 : ∀ a, 0 ≤ E a) (hE1 : ∀ a, E a ≤ 1)
    {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : 1 ≤ p)
    (htail : ∀ τ : ℝ, 0 < τ →
      ∑ a ∈ Finset.univ.filter (fun a => τ < E a), w a ≤
        2 * Real.exp (-s * τ)) :
    ∑ a, w a * (E a) ^ p ≤ (120 * (p : ℝ) / s) ^ p := by
  classical
  by_cases hs1 : 1 ≤ s
  · set N : ℕ := ⌈s⌉₊ with hNdef
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by
        calc (1 : ℝ) ≤ s := hs1
          _ ≤ (N : ℝ) := Nat.le_ceil s
      linarith
    have hN1 : 1 ≤ N := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by
        calc (1 : ℝ) ≤ s := hs1
          _ ≤ (N : ℝ) := Nat.le_ceil s
      exact_mod_cast h1
    have hpoint : ∀ a, (E a) ^ p ≤ ∑ k ∈ Finset.range N,
        ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
          (if (k : ℝ) / (N : ℝ) < E a then (1 : ℝ) else 0) :=
      fun a => pow_le_sum_grid (hE0 a) (hE1 a) hp hN1
    have hexp_eq : (∑ a, w a * (∑ k ∈ Finset.range N,
          ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
            (if (k : ℝ) / (N : ℝ) < E a then (1 : ℝ) else 0))) =
        ∑ k ∈ Finset.range N,
          ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
            (∑ a ∈ Finset.univ.filter (fun a => (k : ℝ) / (N : ℝ) < E a), w a) := by
      have h1 : (∑ a, w a * (∑ k ∈ Finset.range N,
            ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
              (if (k : ℝ) / (N : ℝ) < E a then (1 : ℝ) else 0))) =
          ∑ a, ∑ k ∈ Finset.range N,
            ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
              (w a * (if (k : ℝ) / (N : ℝ) < E a then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hk : (k : ℝ) / (N : ℝ) < E a <;> simp [hk]
    calc ∑ a, w a * (E a) ^ p
        ≤ ∑ a, w a * (∑ k ∈ Finset.range N,
            ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
              (if (k : ℝ) / (N : ℝ) < E a then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hpoint a) (hw0 a)
      _ = ∑ k ∈ Finset.range N,
            ((((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p) *
              (∑ a ∈ Finset.univ.filter (fun a => (k : ℝ) / (N : ℝ) < E a), w a) :=
          hexp_eq
      _ ≤ ∑ k ∈ Finset.range N,
            (((k : ℝ) + 1) / (N : ℝ)) ^ p *
              (2 * Real.exp (-s * ((k : ℝ) / (N : ℝ)))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdnn : (0 : ℝ) ≤ (((k : ℝ) + 1) / (N : ℝ)) ^ p -
              ((k : ℝ) / (N : ℝ)) ^ p := by
            refine sub_nonneg.mpr ?_
            refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg k) hNpos.le) ?_ p
            rw [div_le_div_iff₀ hNpos hNpos]
            exact mul_le_mul_of_nonneg_right (by linarith) hNpos.le
          have hdle : (((k : ℝ) + 1) / (N : ℝ)) ^ p - ((k : ℝ) / (N : ℝ)) ^ p ≤
              (((k : ℝ) + 1) / (N : ℝ)) ^ p :=
            sub_le_self _ (pow_nonneg (div_nonneg (Nat.cast_nonneg k) hNpos.le) p)
          have hPr : (∑ a ∈ Finset.univ.filter
                (fun a => (k : ℝ) / (N : ℝ) < E a), w a) ≤
              2 * Real.exp (-s * ((k : ℝ) / (N : ℝ))) := by
            rcases Nat.eq_zero_or_pos k with hk0 | hk0
            · subst hk0
              simp only [Nat.cast_zero, zero_div, mul_zero, Real.exp_zero, mul_one]
              calc ∑ a ∈ Finset.univ.filter (fun a => (0 : ℝ) < E a), w a
                  ≤ ∑ a, w a :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun a _ _ => hw0 a)
                _ = 1 := hw1
                _ ≤ 2 := by norm_num
            · have hτpos : (0 : ℝ) < (k : ℝ) / (N : ℝ) :=
                div_pos (by exact_mod_cast hk0) hNpos
              have h := htail ((k : ℝ) / (N : ℝ)) hτpos
              have heq : -s * ((k : ℝ) / (N : ℝ)) = -s * ((k : ℝ) / (N : ℝ)) := rfl
              exact h
          have hPrnn : (0 : ℝ) ≤ ∑ a ∈ Finset.univ.filter
              (fun a => (k : ℝ) / (N : ℝ) < E a), w a :=
            Finset.sum_nonneg fun a _ => hw0 a
          exact mul_le_mul hdle hPr hPrnn
            (pow_nonneg (div_nonneg (by positivity) hNpos.le) p)
      _ ≤ (120 * (p : ℝ) / s) ^ p := grid_sum_le hs1 hp
  · have hle1 : (∑ a, w a * (E a) ^ p) ≤ 1 := by
      calc (∑ a, w a * (E a) ^ p) ≤ ∑ a, w a * 1 :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (pow_le_one₀ (hE0 a) (hE1 a)) (hw0 a)
        _ = 1 := by simpa using hw1
    have hge1 : (1 : ℝ) ≤ (120 * (p : ℝ) / s) ^ p := by
      apply one_le_pow₀
      rw [le_div_iff₀ hs]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      nlinarith [hs1, hp1]
    linarith [hle1, hge1]

/-- Sampler moment bound (5) in the `EmpiricalTailMoment` interface form:
the empirical deviation excess of Bernoulli summands has
`p`-th moment at most `(120 p / (m u)) ^ p`. -/
theorem empirical_moment_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) :
    EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
      (fun x : Fin m → Ω => max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0)
      p (120 * (p : ℝ) / ((m : ℝ) * u)) := by
  classical
  have hf0 : 0 ≤ f := by
    rw [← hf]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (hY0 a)
  have hf1 : f ≤ 1 := by
    rw [← hf]
    calc ∑ a, w a * Y a ≤ ∑ a, w a * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hY1 a) (hw0 a)
      _ = 1 := by simpa using hw1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hE0 : ∀ x : Fin m → Ω,
      0 ≤ max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0 :=
    fun x => le_max_right _ _
  have hE1 : ∀ x : Fin m → Ω,
      max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0 ≤ 1 := by
    intro x
    have havg0 : 0 ≤ (∑ j, Y (x j)) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => hY0 _) hmpos.le
    have havg1 : (∑ j, Y (x j)) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      calc ∑ j, Y (x j) ≤ ∑ _j : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => hY1 _
        _ = (m : ℝ) := by simp
    have habs : |(∑ j, Y (x j)) / (m : ℝ) - f| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [havg0, havg1, hf0, hf1]
    apply max_le
    · have huf : 0 ≤ u * f := mul_nonneg hu0.le hf0
      linarith [habs, huf]
    · norm_num
  have hs : (0 : ℝ) < (m : ℝ) * u := mul_pos hmpos hu0
  have htail : ∀ τ : ℝ, 0 < τ →
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin m → Ω => τ < max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0),
          productWeight (fun _ : Fin m => w) x ≤
        2 * Real.exp (-((m : ℝ) * u) * τ) := by
    intro τ hτ
    have h := empirical_bernstein_tail w hw0 hw1 Y hY0 hY1 hf hm hu0.le hu1 hτ
    have heq : -(m : ℝ) * u * τ = -((m : ℝ) * u) * τ := by ring
    rw [heq] at h
    exact h
  have hpw1 : ∑ x : Fin m → Ω, productWeight (fun _ : Fin m => w) x = 1 := by
    have h := Fintype.prod_sum (fun _ : Fin m => w)
    simp only [hw1, Finset.prod_const_one] at h
    simp only [productWeight]
    exact h.symm
  unfold EmpiricalTailMoment
  exact moment_le_of_tail (w := productWeight (fun _ : Fin m => w))
    (fun x => Finset.prod_nonneg fun i _ => hw0 (x i)) hpw1 hE0 hE1 hs hp htail

end Erdos787Analytic
