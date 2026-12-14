import Mathlib

/-!
# Relative-sampler core lemmas

This module formalizes the deterministic core of the relative failure-set
sampler in §1 of the internally audited `1/13` synthesis
(`paper/luna_1_13_integrated_audit_2026-12-05.md`).

The sampler is the genuinely new mathematical ingredient of the `1/13`
route.  Its probabilistic part (an empirical Bernstein bound for the failure
indicator) and its Fourier part (Chang--Sanders plus the A.5 bootstrap) are
analytic inputs.  What is purely combinatorial is:

* `sampler_counting_core` (equation (7) of the audit): if at least half of
  all `m`-tuples from `D` are good, then some translate `b` has a set
  `T b` of shifts with `|T b| / |B₀| >= (1/2) (|D| / |B|)^m`, where
  `B` is the ambient translate set `D + B₀`.
* `sampler_step_inequality` (equation (8)): the pointwise comparison between
  the true failure function and an empirical average at two linked tuples.
* `sampler_iterate_bound` and `sampler_iterate_budget`: the `r`-fold
  iteration of that inequality with an explicit geometric error sum, and
  the numerical budget `ε/16 · 3/2 + ε/32 = ε/8`.

The analytic inputs are not proved here.  In particular this file does not
prove Beker's Theorem A.5, the Chang--Sanders relative lemma, or the
density-increment trichotomy of the `1/13` synthesis.
-/

namespace Erdos787Analytic

/-! ## Finite counting step -/

/-- The counting core of the relative sampler (audit equation (7)).

`D` is the sampling set, `B₀` the set of shifts, and `B` an ambient set
containing all translates.  `add` and `sub` are the two inverse operations on
`m`-tuples (only these two inverse laws are used).

If a finite family `G` of `m`-tuples from `D` has at least
`(1/2) |D|^m` elements, then some `b : Fin m → B` has a set of shifts
`s ∈ B₀` of relative size at least `(1/2) (|D| / |B|)^m`, where a shift is
admissible when `b - s` is good. -/
theorem sampler_counting_core
    {D B₀ B : Type*} [Fintype D] [Fintype B₀] [Fintype B]
    [DecidableEq D] [DecidableEq B₀] [DecidableEq B]
    [Nonempty B₀] [Nonempty B]
    (m : ℕ)
    (add : (Fin m → D) → B₀ → (Fin m → B))
    (sub : (Fin m → B) → B₀ → (Fin m → D))
    (hsub : ∀ b s, add (sub b s) s = b)
    (hadd : ∀ a s, sub (add a s) s = a)
    (G : Finset (Fin m → D))
    (hG : (Fintype.card D : ℝ) ^ m ≤ 2 * (G.card : ℝ)) :
    ∃ b : Fin m → B,
      (1 / 2) * ((Fintype.card D : ℝ) / (Fintype.card B : ℝ)) ^ m ≤
        (((Finset.univ.filter (fun s : B₀ => sub b s ∈ G)).card : ℕ) : ℝ) /
          (Fintype.card B₀ : ℝ) := by
  let T : (Fin m → B) → Finset B₀ := fun b =>
    Finset.univ.filter (fun s : B₀ => sub b s ∈ G)
  let S : Finset ((Fin m → D) × B₀) := G.product Finset.univ
  have hfib : ∀ b : Fin m → B,
      (S.filter (fun p => add p.1 p.2 = b)).card = (T b).card := by
    intro b
    refine Finset.card_nbij'
      (fun p : (Fin m → D) × B₀ => p.2) (fun s : B₀ => (sub b s, s)) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p ∈ S.filter (fun p => add p.1 p.2 = b) := by simpa using hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp').1
      have hpadd : add p.1 p.2 = b := (Finset.mem_filter.mp hp').2
      have hpG : p.1 ∈ G := by simpa [S] using hpS
      have hsubeq : sub b p.2 = p.1 := by
        rw [← hpadd, hadd]
      have hmem : sub b p.2 ∈ G := by rwa [hsubeq]
      simpa [T] using hmem
    · intro s hs
      have hs' : s ∈ T b := by simpa using hs
      have hsG : sub b s ∈ G := (Finset.mem_filter.mp hs').2
      show (sub b s, s) ∈ S.filter (fun p => add p.1 p.2 = b)
      rw [Finset.mem_filter]
      exact ⟨by
        show (sub b s, s) ∈ G.product (Finset.univ : Finset B₀)
        exact Finset.mem_product.mpr ⟨hsG, Finset.mem_univ s⟩, hsub b s⟩
    · intro p hp
      have hp' : p ∈ S.filter (fun p => add p.1 p.2 = b) := by simpa using hp
      have hpadd : add p.1 p.2 = b := (Finset.mem_filter.mp hp').2
      have hsubeq : sub b p.2 = p.1 := by
        rw [← hpadd, hadd]
      exact Prod.ext hsubeq rfl
    · intro s _
      rfl
  have hsum : ∑ b : Fin m → B, (T b).card = G.card * Fintype.card B₀ := by
    have hfiber := Finset.sum_fiberwise S
      (fun p : (Fin m → D) × B₀ => add p.1 p.2) (fun _ => (1 : ℕ))
    have hfiber' : ∑ b : Fin m → B,
        (S.filter (fun p => add p.1 p.2 = b)).card = S.card := by
      rw [Finset.card_eq_sum_ones S, ← hfiber]
      exact Finset.sum_congr rfl fun b _ => Finset.card_eq_sum_ones _
    calc
      ∑ b : Fin m → B, (T b).card =
          ∑ b : Fin m → B, (S.filter (fun p => add p.1 p.2 = b)).card :=
        Finset.sum_congr rfl fun b _ => (hfib b).symm
      _ = S.card := hfiber'
      _ = G.card * Fintype.card B₀ := by
        have h := Finset.card_product G (Finset.univ : Finset B₀)
        rw [Finset.card_univ] at h
        exact h
  have hB₀pos : (0 : ℝ) < (Fintype.card B₀ : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos
  let R : ℝ := (1 / 2) * (Fintype.card D : ℝ) ^ m * (Fintype.card B₀ : ℝ) /
    (Fintype.card B : ℝ) ^ m
  have hle : ∑ _b : Fin m → B, R ≤ ∑ b : Fin m → B, ((T b).card : ℝ) := by
    have hsumR : ∑ _b : Fin m → B, R =
        (Fintype.card B : ℝ) ^ m * R := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast
      ring
    have hsumT : ∑ b : Fin m → B, ((T b).card : ℝ) =
        (G.card : ℝ) * (Fintype.card B₀ : ℝ) := by
      have := congrArg (fun z : ℕ => (z : ℝ)) hsum
      push_cast at this
      exact this
    rw [hsumR, hsumT]
    have hRval : (Fintype.card B : ℝ) ^ m * R =
        (1 / 2) * (Fintype.card D : ℝ) ^ m * (Fintype.card B₀ : ℝ) := by
      dsimp [R]
      field_simp
    rw [hRval]
    have hhalf : (1 / 2) * (Fintype.card D : ℝ) ^ m ≤ (G.card : ℝ) := by
      linarith
    exact mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    Finset.univ_nonempty hle
  refine ⟨b, ?_⟩
  have hRdiv : R / (Fintype.card B₀ : ℝ) =
      (1 / 2) * ((Fintype.card D : ℝ) / (Fintype.card B : ℝ)) ^ m := by
    dsimp [R]
    rw [div_pow]
    field_simp
  calc
    (1 / 2) * ((Fintype.card D : ℝ) / (Fintype.card B : ℝ)) ^ m =
        R / (Fintype.card B₀ : ℝ) := hRdiv.symm
    _ ≤ ((T b).card : ℝ) / (Fintype.card B₀ : ℝ) := by
      gcongr
    _ = (((Finset.univ.filter
          (fun s : B₀ => sub b s ∈ G)).card : ℕ) : ℝ) /
        (Fintype.card B₀ : ℝ) := by rfl

/-! ## Pointwise step inequality -/

/-- Audit equation (8): if two empirical tuples `fa₀` at `x` and `fa₁` at
`x + t` agree (`fa₁ = fa₀`), and each is within `u f + E` of the true
failure function `f`, then the true value at `x + t` is controlled by the
true value at `x` plus both errors. -/
theorem sampler_step_inequality
    {u f₀ f₁ fa₀ fa₁ E₀ E₁ : ℝ}
    (hu : u < 1)
    (h₀ : |fa₀ - f₀| ≤ u * f₀ + E₀)
    (h₁ : |fa₁ - f₁| ≤ u * f₁ + E₁)
    (hlink : fa₁ = fa₀) :
    f₁ ≤ (1 + u) / (1 - u) * f₀ + (E₀ + E₁) / (1 - u) := by
  have hden : 0 < 1 - u := by linarith
  have h₁' : (1 - u) * f₁ ≤ fa₀ + E₁ := by
    have h := (abs_le.mp h₁).1
    rw [hlink] at h
    linarith
  have h₀' : fa₀ ≤ (1 + u) * f₀ + E₀ := by
    have h := (abs_le.mp h₀).2
    linarith
  have hcomb : (1 - u) * f₁ ≤ (1 + u) * f₀ + (E₀ + E₁) := by
    linarith
  have hmain : f₁ ≤ ((1 + u) * f₀ + (E₀ + E₁)) / (1 - u) := by
    rw [le_div_iff₀ hden, mul_comm]
    exact hcomb
  have hright : ((1 + u) * f₀ + (E₀ + E₁)) / (1 - u) =
      (1 + u) / (1 - u) * f₀ + (E₀ + E₁) / (1 - u) := by
    field_simp
  rwa [hright] at hmain

/-! ## Iteration -/

/-- `r`-fold iteration of `f (s+1) ≤ q f s + e s`, with the explicit
geometric error sum. -/
theorem sampler_iterate_bound
    (q : ℝ) (hq : 0 ≤ q) (f e : ℕ → ℝ) (r : ℕ)
    (hstep : ∀ s < r, f (s + 1) ≤ q * f s + e s) :
    f r ≤ q ^ r * f 0 + ∑ s ∈ Finset.range r, q ^ (r - 1 - s) * e s := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hstep' : ∀ s < r, f (s + 1) ≤ q * f s + e s :=
        fun s hs => hstep s (by omega)
      have hrec := ih hstep'
      have hlast : f (r + 1) ≤ q * f r + e r := hstep r (by omega)
      have hsumstep : q * (∑ s ∈ Finset.range r, q ^ (r - 1 - s) * e s) =
          ∑ s ∈ Finset.range r, q ^ (r - s) * e s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s hs => by
          have hs' : s < r := Finset.mem_range.mp hs
          have hpow : q * q ^ (r - 1 - s) = q ^ (r - s) := by
            rw [mul_comm, ← pow_succ]
            congr 1
            omega
          rw [← mul_assoc, hpow]
      have htarget : ∑ s ∈ Finset.range (r + 1), q ^ (r + 1 - 1 - s) * e s =
          ∑ s ∈ Finset.range r, q ^ (r - s) * e s + e r := by
        rw [Finset.sum_range_succ]
        have hlast : q ^ (r + 1 - 1 - r) * e r = e r := by
          rw [show r + 1 - 1 - r = 0 by omega, pow_zero, one_mul]
        rw [hlast]
        have hsums : ∑ x ∈ Finset.range r, q ^ (r + 1 - 1 - x) * e x =
            ∑ s ∈ Finset.range r, q ^ (r - s) * e s := by
          apply Finset.sum_congr rfl
          intro s _
          rw [show r + 1 - 1 - s = r - s by omega]
        rw [hsums]
      have hqpow : q * q ^ r = q ^ (r + 1) := by
        rw [mul_comm, ← pow_succ]
      calc
        f (r + 1) ≤ q * f r + e r := hlast
        _ ≤ q * (q ^ r * f 0 + ∑ s ∈ Finset.range r, q ^ (r - 1 - s) * e s) +
              e r := by gcongr
        _ = q ^ (r + 1) * f 0 +
              ∑ s ∈ Finset.range (r + 1), q ^ (r + 1 - 1 - s) * e s := by
            rw [mul_add, hsumstep, htarget]
            have hqassoc : q * (q ^ r * f 0) = q ^ (r + 1) * f 0 := by
              rw [← mul_assoc, hqpow]
            rw [hqassoc]
            ring

/-- Numerical budget for the iterated sampler: the initial mean `ε/16`,
multiplied by at most `3/2`, plus an accumulated error of at most `ε/32`,
is at most `ε/8`. -/
theorem sampler_iterate_budget
    {q ε : ℝ} {f e : ℕ → ℝ} {r : ℕ}
    (hq0 : 0 ≤ q) (hf0_nonneg : 0 ≤ f 0)
    (hstep : ∀ s < r, f (s + 1) ≤ q * f s + e s)
    (hqr : q ^ r ≤ 3 / 2)
    (herr : ∑ s ∈ Finset.range r, q ^ (r - 1 - s) * e s ≤ ε / 32)
    (hf0 : f 0 ≤ ε / 16) :
    f r ≤ ε / 8 := by
  have hmain := sampler_iterate_bound q hq0 f e r hstep
  have h1 : q ^ r * f 0 ≤ (3 / 2) * (ε / 16) := by
    calc
      q ^ r * f 0 ≤ (3 / 2) * f 0 := mul_le_mul_of_nonneg_right hqr hf0_nonneg
      _ ≤ (3 / 2) * (ε / 16) := by
        exact mul_le_mul_of_nonneg_left hf0 (by norm_num)
  linarith

end Erdos787Analytic
