import Erdos787Analytic.Sub200Close

/-!
# Sub201: final `n`-form lower bound in terms of `hostMaxOfHost200`

Scratch only: `C:\Temp\opencode\sub201_finalg.lean`. No in-tree file edited.
No `sorry`/`native_decide`. No `lake build` run.

## Source facts used (verified by reading the tree scratch file
`proofs/analytic/Erdos787Analytic/Sub200Close.lean`, whose olean exists)

* `Erdos787Analytic.Sub200Close.scaled_transfer_closed200` (lines 368-374):
  for `x ≥ Real.exp 4000`,
  `((1/51200)/4) * x^(14/13:ℝ) * (Real.log x)^(-(22/13:ℝ)) ≤ ↑(hostMax200 x)`,
  where `hostMax200 x := hostMaxOfHost200 (Icc 1 ↑⌊Real.exp x⌋₊)`
  (lines 335-342, 358-362).
* `Erdos787Analytic.Sub200Close.exists_card_eq_hostMaxOfHost200` (lines 325-333):
  the maximum in `hostMaxOfHost200 A` is attained by a subset `S ⊆ A`
  with `Sub42PrefixBridge.SumFreeWrt S A`.
* `Sub42PrefixBridge.SumFreeWrt` verbatim
  (`TuranConflict.lean:13244-13245`):
  `def SumFreeWrt (S A : Finset ℤ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A`.

There is no in-tree `g(n)` definition (Sub200 header §3 flagged this), so the
honest target here defines `g201 n := hostMaxOfHost200 (Icc 1 ↑n)` in scratch
and states the bound both via `g201` and via `hostMaxOfHost200` directly.

## Translation (no constant loss)

Put `x := Real.log (n:ℝ)`. Then `Real.log x = Real.log (Real.log (n:ℝ))`
*exactly*, and `⌊Real.exp (Real.log (n:ℝ))⌋₊ = n` for `n ≥ 1`
(`Real.exp_log` + `Nat.floor_natCast`). Hence `hostMax200 (Real.log n)` is
*congruent-equal* to `hostMaxOfHost200 (Icc 1 ↑n)`, and instantiating
`scaled_transfer_closed200` at `x := Real.log n` gives the `(log n)`-form
with the same constant `((1/51200)/4) = 1/204800`.

Threshold: `N0201 := ⌈Real.exp (Real.exp 4000)⌉₊`. For `n ≥ N0201`,
`(n:ℝ) ≥ Real.exp (Real.exp 4000)` (by `Nat.le_ceil`), so
`Real.log (n:ℝ) ≥ Real.exp 4000` (by monotonicity of `log` and `Real.log_exp`).
-/

namespace Erdos787Analytic.Sub201FinalG

open Erdos787Analytic

/-! ## 1. `SumFreeWrt` equivalence with the host filter predicate -/

/-- `SumFreeWrt S A` is *definitionally* the host filter predicate
`∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A` used in
`Sub200Close.sumFreeFamilyOfHost200`. Proof is `Iff.rfl`. -/
theorem sumFreeWrt_iff_hostPred201 (S A : Finset ℤ) :
    Sub42PrefixBridge.SumFreeWrt S A ↔
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A) :=
  Iff.rfl

/-- Membership in Sub200's host-sum-free family, restated with the
unfolded predicate. -/
theorem mem_sumFreeFamily201 {A S : Finset ℤ} :
    S ∈ Sub200Close.sumFreeFamilyOfHost200 A ↔
      S ⊆ A ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ A) := by
  rw [Sub200Close.mem_sumFreeFamilyOfHost200]
  exact and_congr_right fun _ => sumFreeWrt_iff_hostPred201 S A

/-! ## 2. The honest scratch `g` and the `log n` translation -/

/-- **Scratch `g(n)`**: the largest cardinality of a
`SumFreeWrt`-subset of `Icc 1 ↑n`, via Sub200's `hostMaxOfHost200`.
(No tree `g` exists; see header.) -/
noncomputable def g201 (n : ℕ) : ℕ :=
  Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ)))

theorem g201_eq201 (n : ℕ) :
    g201 n =
      Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) :=
  rfl

/-- Explicit threshold `N0 = ⌈exp (exp 4000)⌉₊`. -/
noncomputable def N0201 : ℕ :=
  ⌈Real.exp (Real.exp 4000)⌉₊

/-- `⌊exp (log n)⌋₊ = n` for `n ≥ 1`. -/
theorem floor_exp_log_nat201 {n : ℕ} (hn : 0 < n) :
    Nat.floor (Real.exp (Real.log (n : ℝ))) = n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.exp_log hnR, Nat.floor_natCast]

/-- `hostMax200 (log n) = hostMaxOfHost200 (Icc 1 ↑n)` for `n ≥ 1`,
by congruence on the floor computation. -/
theorem hostMax200_log_nat201 {n : ℕ} (hn : 0 < n) :
    Sub200Close.hostMax200 (Real.log (n : ℝ)) =
      Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) := by
  rw [Sub200Close.hostMax200_eq200, floor_exp_log_nat201 hn]

/-- From `n ≥ N0201 = ⌈exp (exp 4000)⌉₊`, get `exp 4000 ≤ log n`. -/
theorem exp4000_le_log_of_ge201 {n : ℕ} (hn : N0201 ≤ n) :
    Real.exp 4000 ≤ Real.log (n : ℝ) := by
  have hnR : Real.exp (Real.exp 4000) ≤ (n : ℝ) := by
    calc Real.exp (Real.exp 4000) ≤ ((N0201 : ℕ) : ℝ) :=
          Nat.le_ceil _
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (Real.exp_pos (Real.exp 4000)) hnR
  rwa [Real.log_exp] at hlog

/-- `n ≥ N0201` implies `n ≥ 1` (in fact `exp 4000 ≤ log n`, so `n` is huge). -/
theorem pos_nat_of_ge201 {n : ℕ} (hn : N0201 ≤ n) : 0 < n := by
  have h3 : (1 : ℝ) < Real.exp (Real.exp 4000) :=
    Real.one_lt_exp_iff.mpr (Real.exp_pos 4000)
  have hle : (1 : ℝ) ≤ ((N0201 : ℕ) : ℝ) :=
    le_trans h3.le (Nat.le_ceil _)
  have h1 : 1 ≤ N0201 := by exact_mod_cast hle
  omega

/-- **Main theorem (explicit threshold, `hostMaxOfHost200` form).**
For `n ≥ N0201 = ⌈exp (exp 4000)⌉₊`,
`(1/204800) * (log n)^(14/13) * (log (log n))^(-(22/13)) ≤ ↑(hostMaxOfHost200 (Icc 1 ↑n))`,
with **no constant loss** relative to `scaled_transfer_closed200`
(`((1/51200)/4) = 1/204800`). -/
theorem final_lower_bound201_explicit {n : ℕ} (hn : N0201 ≤ n) :
    (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
        * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
      ≤ ((Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ) := by
  have hn0 : 0 < n := pos_nat_of_ge201 hn
  have hlog : Real.exp 4000 ≤ Real.log (n : ℝ) := exp4000_le_log_of_ge201 hn
  have h := (Sub200Close.scaled_transfer_closed200
    (x := Real.log (n : ℝ)) hlog).2
  rw [hostMax200_log_nat201 hn0] at h
  have hconst : ((1 / 51200 : ℝ) / 4) = 1 / 204800 := by norm_num
  rw [hconst] at h
  exact h

/-- **Main theorem (`∃ N0` form, `hostMaxOfHost200` form).** -/
theorem final_lower_bound201 :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ) :=
  ⟨N0201, fun _n hn => final_lower_bound201_explicit hn⟩

/-- **Main theorem (`g201` form).** Same statement with `↑(g201 n)`. -/
theorem final_lower_bound_g201 :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((g201 n : ℕ) : ℝ) :=
  ⟨N0201, fun _n hn => final_lower_bound201_explicit hn⟩

/-- **Main theorem (eventually form).** -/
theorem final_lower_bound201_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((Sub200Close.hostMaxOfHost200 (Finset.Icc (1 : ℤ) ((n : ℤ))) : ℕ) : ℝ) :=
  Filter.eventually_atTop.mpr ⟨N0201, fun _n hn => final_lower_bound201_explicit hn⟩

/-! ## 3. Attainment form: a large sum-free subset exists -/

/-- **Attainment (explicit threshold).** For `n ≥ N0201` there is
`S ⊆ Icc 1 ↑n`, sum-free (unfolded predicate) w.r.t. `Icc 1 ↑n`, with
`(1/204800) * (log n)^(14/13) * (log (log n))^(-(22/13)) ≤ ↑(S.card)`. -/
theorem exists_large_sumFree201_explicit {n : ℕ} (hn : N0201 ≤ n) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) ((n : ℤ))
      ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Finset.Icc (1 : ℤ) ((n : ℤ)))
      ∧ (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
          * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
        ≤ ((S.card : ℕ) : ℝ) := by
  obtain ⟨S, hsub, hfree, hcard⟩ :=
    Sub200Close.exists_card_eq_hostMaxOfHost200
      (Finset.Icc (1 : ℤ) ((n : ℤ)))
  refine ⟨S, hsub, (sumFreeWrt_iff_hostPred201 S _).mp hfree, ?_⟩
  rw [hcard]
  exact final_lower_bound201_explicit hn

/-- **Attainment (`∃ N0` form).** -/
theorem exists_large_sumFree201 :
    ∃ N0 : ℕ, ∀ n ≥ N0,
      ∃ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) ((n : ℤ))
        ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Finset.Icc (1 : ℤ) ((n : ℤ)))
        ∧ (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
          ≤ ((S.card : ℕ) : ℝ) :=
  ⟨N0201, fun _n hn => exists_large_sumFree201_explicit hn⟩

/-- Attainment, eventually form. -/
theorem exists_large_sumFree201_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) ((n : ℤ))
        ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ Finset.Icc (1 : ℤ) ((n : ℤ)))
        ∧ (1 / 204800 : ℝ) * (Real.log (n : ℝ)) ^ (14 / 13 : ℝ)
            * (Real.log (Real.log (n : ℝ))) ^ (-(22 / 13) : ℝ)
          ≤ ((S.card : ℕ) : ℝ) :=
  Filter.eventually_atTop.mpr ⟨N0201, fun _n hn => exists_large_sumFree201_explicit hn⟩

end Erdos787Analytic.Sub201FinalG

#print axioms Erdos787Analytic.Sub201FinalG.sumFreeWrt_iff_hostPred201
#print axioms Erdos787Analytic.Sub201FinalG.mem_sumFreeFamily201
#print axioms Erdos787Analytic.Sub201FinalG.floor_exp_log_nat201
#print axioms Erdos787Analytic.Sub201FinalG.hostMax200_log_nat201
#print axioms Erdos787Analytic.Sub201FinalG.exp4000_le_log_of_ge201
#print axioms Erdos787Analytic.Sub201FinalG.pos_nat_of_ge201
#print axioms Erdos787Analytic.Sub201FinalG.final_lower_bound201_explicit
#print axioms Erdos787Analytic.Sub201FinalG.final_lower_bound201
#print axioms Erdos787Analytic.Sub201FinalG.final_lower_bound_g201
#print axioms Erdos787Analytic.Sub201FinalG.final_lower_bound201_eventually
#print axioms Erdos787Analytic.Sub201FinalG.exists_large_sumFree201_explicit
#print axioms Erdos787Analytic.Sub201FinalG.exists_large_sumFree201
#print axioms Erdos787Analytic.Sub201FinalG.exists_large_sumFree201_eventually
