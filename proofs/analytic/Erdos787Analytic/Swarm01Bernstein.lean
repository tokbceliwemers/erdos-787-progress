import Erdos787Analytic.SamplerEmpiricalBernstein
import Erdos787Analytic.SamplerBernsteinTail
import Erdos787Analytic.BoundedMGF
import Erdos787Analytic.SamplerMomentBound
import Erdos787Analytic.SamplerTailInterface

/-!
# Packaged empirical Bernstein bound for the relative sampler

This module packages the verified Bernstein ingredients of §2 of
`paper/luna_1_13_proof_2026-12-10.md` (equation (4′) and its moment
consequence (5)) in their usable uniform form:

* `bernsteinExcess Y f u x = max (|(∑ j, Y (x j)) / m - f| - u f, 0)`
  is the deviation excess `E` of the empirical mean of `m` independent
  copies of a `[0, 1]`-valued variable `Y` with mean `f`, at relative
  slack `u`;
* `bernstein_empirical_tail_uniform`: for every `t > 0`,
  `Pr (E > t) ≤ 2 exp (-(m u t))`.  The constant `2` and the exponent
  rate `m u` are independent of the underlying finite space, of `Y`,
  and of `f ∈ [0, 1]`; only `1 ≤ m` and `0 ≤ u ≤ 1` are used.  This is
  equation (4′) of the paper, proved by applying
  `empirical_bernstein_tail` (`SamplerEmpiricalBernstein`), which in
  turn rests on `mgf_fin_prod_le_of_bounded` (`SamplerBernsteinTail`)
  and `exp_moment_le_of_bounded` (`BoundedMGF`);
* `bernstein_moment_uniform`: the `EmpiricalTailMoment` form (5) with
  the explicit constant `120`: `E [E ^ p] ≤ (120 p / (m u)) ^ p`,
  proved by applying `empirical_moment_le` (`SamplerMomentBound`);
* `bernstein_tail_le_half_uniform`: explicit-constant corollary — if
  `log 4 ≤ m u t` then `Pr (E > t) ≤ 1 / 2`;
* `bernstein_half_good_uniform`: explicit-constant corollary in the
  Markov form used by the sampler — if `240 p / (m u) ≤ ζ` then at
  least half of the product weight has `E ≤ ζ`, proved from
  `bernstein_moment_uniform` via `half_good_of_tail_moment`
  (`SamplerTailInterface`).

All four theorems are unconditional: the only hypotheses are the
explicit finite-probability ones (`w ≥ 0`, `∑ w = 1`, `0 ≤ Y ≤ 1`,
`∑ w Y = f`, `0 ≤ f ≤ 1`, `1 ≤ m`, `0 ≤ u ≤ 1`).  The bounds
`0 ≤ f ≤ 1` are recorded explicitly; they also follow from the mean
identity, as proved inside `empirical_bernstein_tail`.
-/

namespace Erdos787Analytic

open Finset

/-- The empirical deviation excess `max (|avg - f| - u f, 0)` of `m`
independent copies of `Y`. -/
noncomputable def bernsteinExcess {Ω : Type*} (Y : Ω → ℝ) {m : ℕ}
    (f u : ℝ) : (Fin m → Ω) → ℝ :=
  fun x => max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0

/-- Uniform empirical Bernstein tail, equation (4′): for `0 ≤ f ≤ 1`,
`1 ≤ m`, `0 ≤ u ≤ 1` and every `t > 0`,
`Pr (E > t) ≤ 2 exp (-(m u t))`, uniformly in the underlying finite
probability space, `Y`, and `f`. -/
theorem bernstein_empirical_tail_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ t : ℝ, 0 < t →
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin m → Ω => t < bernsteinExcess Y f u x),
          productWeight (fun _ => w) x ≤
        2 * Real.exp (-((m : ℝ) * u * t)) := by
  intro t ht
  have h := empirical_bernstein_tail w hw0 hw1 Y hY0 hY1 hf hm hu0 hu1 ht
  have hexp : -(m : ℝ) * u * t = -((m : ℝ) * u * t) := by ring
  rw [hexp] at h
  exact h

/-- Moment form, equation (5), with explicit constant `120`:
`E [E ^ p] ≤ (120 p / (m u)) ^ p`, in the `EmpiricalTailMoment`
interface form. -/
theorem bernstein_moment_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) :
    EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
      (bernsteinExcess Y f u) p (120 * (p : ℝ) / ((m : ℝ) * u)) :=
  empirical_moment_le w hw0 hw1 Y hY0 hY1 hf hm hu0 hu1 hp

/-- Explicit-constant corollary: if `log 4 ≤ m u t` then
`Pr (E > t) ≤ 1 / 2`. -/
theorem bernstein_tail_le_half_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {t : ℝ} (ht : 0 < t) (hlog : Real.log 4 ≤ (m : ℝ) * u * t) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin m → Ω => t < bernsteinExcess Y f u x),
        productWeight (fun _ => w) x ≤ 1 / 2 := by
  have hmain := bernstein_empirical_tail_uniform w hw0 hw1 Y hY0 hY1 hf hf0 hf1
    hm hu0 hu1 t ht
  have hexp : Real.exp (-((m : ℝ) * u * t)) ≤ 1 / 4 := by
    calc Real.exp (-((m : ℝ) * u * t)) ≤ Real.exp (-Real.log 4) :=
          Real.exp_le_exp.mpr (by linarith [hlog])
      _ = 1 / 4 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          norm_num
  linarith [hmain, hexp]

/-- Explicit-constant Markov corollary: if `240 p / (m u) ≤ ζ` then at
least half of the product weight is good (`E ≤ ζ`).  This is the
`2K ≤ ζ` step of `half_good_of_tail_moment` at `K = 120 p / (m u)`. -/
theorem bernstein_half_good_uniform {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) {ζ : ℝ} (hζ : 0 < ζ)
    (hKζ : 240 * (p : ℝ) / ((m : ℝ) * u) ≤ ζ) :
    (1 : ℝ) / 2 ≤ ∑ x ∈ Finset.univ.filter
        (fun x : Fin m → Ω => bernsteinExcess Y f u x ≤ ζ),
        productWeight (fun _ => w) x := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpw1 : ∑ x : Fin m → Ω, productWeight (fun _ : Fin m => w) x = 1 := by
    have h := Fintype.prod_sum (fun _ : Fin m => w)
    simp only [hw1, Finset.prod_const_one] at h
    simp only [productWeight]
    exact h.symm
  have hK0 : (0 : ℝ) ≤ 120 * (p : ℝ) / ((m : ℝ) * u) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p))
      (mul_pos hmpos hu0).le
  have h2K : 2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ≤ ζ := by
    have heq : 2 * (120 * (p : ℝ) / ((m : ℝ) * u)) =
        240 * (p : ℝ) / ((m : ℝ) * u) := by ring
    rw [heq]
    exact hKζ
  exact half_good_of_tail_moment (productWeight (fun _ : Fin m => w))
    (fun x => Finset.prod_nonneg fun i _ => hw0 (x i)) hpw1
    (bernsteinExcess Y f u) (fun x => le_max_right _ _) hp hK0 hζ
    (bernstein_moment_uniform w hw0 hw1 Y hY0 hY1 hf hf0 hf1 hm hu0 hu1 hp)
    h2K

end Erdos787Analytic
