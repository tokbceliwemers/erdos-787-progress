import Erdos787Analytic.BernsteinChang

/-!
# Sub570: general-measure Chang bound (Track 1 Theorem A / Track 4 Theorem G)

Canonical module (proposed integration, Round 3 R3-A):
`Erdos787Analytic.Sub570ChangGeneral`. This is the Round 2
`ChangGeneral.lean` proof (`experiments/next-2026-12-15/round2-chang-formalize/`)
promoted verbatim except for this header: the namespace stays
`Erdos787Analytic`, as in the frozen `BernsteinChang`/`ChangDissociated`
core modules it imports, so all theorem names (and Round 2 axiom probes)
are unchanged. No statement is weakened.

For an arbitrary probability `p : G → ℝ` on a finite abelian group `G`,
and a dissociated set `σ` of characters,

`∑ γ ∈ σ, ‖fourierCoeff (M • p) γ‖² ≤ 2 * log (M * ∑ x, p x ^ 2)`

where `M = Fintype.card G` and `(M • p) x = (M : ℂ) * (p x : ℂ)`.
This is Track 1 Theorem A (`track1-chang/CHANG.md` §2), with the
Bernstein ingredient `sum_exp_bern_le` reused from the frozen module
`Erdos787Analytic.BernsteinChang`, together with:
* weighted Jensen under `p`,
* the `p`-average of `bernFun` equals `∑ ‖a γ‖²`,
* a Cauchy--Schwarz step `(∑ p e^{tB})² ≤ (∑ p²)(∑ e^{2tB})`
  (the squared form of Track 1 Step 3's `L²` transfer).

This file only imports the frozen `BernsteinChang` module.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
/-- Weighted Jensen for `exp`: for nonnegative weights summing to `1`,
`exp (t * ∑ p x * F x) ≤ ∑ p x * exp (t * F x)`.
Weighted analogue of the frozen `exp_avg_le_avg_exp`. -/
theorem exp_weighted_avg_le_avg_exp_general {p : G → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (F : G → ℝ) (t : ℝ) :
    Real.exp (t * ∑ x, p x * F x) ≤ ∑ x, p x * Real.exp (t * F x) := by
  have h := convexOn_exp.map_sum_le (s := Set.univ) (t := Finset.univ)
    (w := p) (p := fun x => t * F x) (fun x _ => hp0 x) hp1
    (fun x _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have heq : (∑ x, p x * (t * F x)) = t * ∑ x, p x * F x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq] at h
  exact h

omit [DecidableEq G] in
/-- The Fourier coefficient of the measure density `M • p`, unfolded:
it is `∑ x, p x * conj (γ x)`. -/
theorem fourierCoeff_measureDensity_apply_general (p : G → ℝ)
    (γ : AddChar G ℂ) :
    fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ =
      ∑ x, (p x : ℂ) * (starRingEnd ℂ) (γ x) := by
  have hM : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold fourierCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

omit [DecidableEq G] in
/-- The `p`-weighted average of `bernFun`: if `a γ = ∑ x, p x * conj (γ x)`
(as holds for a real probability `p`), then
`∑ x, p x * bernFun a σ x = ∑ γ ∈ σ, ‖a γ‖ ^ 2`.
Weighted analogue of the frozen `bernFun_avg_subset`. -/
theorem bernFun_weighted_avg_general {p : G → ℝ} {a : AddChar G ℂ → ℂ}
    (ha : ∀ γ, a γ = ∑ x, (p x : ℂ) * (starRingEnd ℂ) (γ x))
    (σ : Finset (AddChar G ℂ)) :
    ∑ x, p x * bernFun a σ x = ∑ γ ∈ σ, ‖a γ‖ ^ 2 := by
  have hconj : ∀ γ, (∑ x, (p x : ℂ) * γ x) = (starRingEnd ℂ) (a γ) := by
    intro γ
    rw [ha γ]
    simp [map_sum]
  have hper : ∀ γ ∈ σ, (∑ x, p x * (a γ * γ x).re) = ‖a γ‖ ^ 2 := by
    intro γ _
    have hfactor : (∑ x, (p x : ℂ) * (a γ * γ x)) =
        a γ * (∑ x, (p x : ℂ) * γ x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    calc (∑ x, p x * (a γ * γ x).re)
        = (∑ x, ((p x : ℂ) * (a γ * γ x)).re) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [Complex.mul_re]
      _ = (∑ x, (p x : ℂ) * (a γ * γ x)).re := (Complex.re_sum _ _).symm
      _ = (a γ * (∑ x, (p x : ℂ) * γ x)).re := by rw [hfactor]
      _ = (a γ * (starRingEnd ℂ) (a γ)).re := by rw [hconj γ]
      _ = ‖a γ‖ ^ 2 := by
          rw [Complex.mul_conj]
          simp only [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hterm : ∀ x ∈ Finset.univ, p x * bernFun a σ x =
      ∑ γ ∈ σ, p x * (a γ * γ x).re := by
    intro x _
    rw [bernFun, Finset.mul_sum]
  calc (∑ x, p x * bernFun a σ x)
      = ∑ γ ∈ σ, ∑ x, p x * (a γ * γ x).re := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    _ = ∑ γ ∈ σ, ‖a γ‖ ^ 2 := Finset.sum_congr rfl hper

omit [DecidableEq G] in
/-- Positivity of `M * P2` for a probability `p` (in fact `1 ≤ M * P2`
by Cauchy--Schwarz; only positivity is needed below). -/
theorem card_mul_sum_sq_pos_general {p : G → ℝ} (hp1 : ∑ x, p x = 1) :
    0 < (Fintype.card G : ℝ) * ∑ x, p x ^ 2 := by
  have hM : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hex : ∃ x, p x ≠ 0 := by
    by_contra hc
    have hall : ∀ x, p x = 0 := by
      intro x
      by_contra hx
      exact hc ⟨x, hx⟩
    simp [hall] at hp1
  obtain ⟨x0, hx0⟩ := hex
  have hsingle : p x0 ^ 2 ≤ ∑ x, p x ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg (p x)) (Finset.mem_univ x0)
  have hpos : 0 < p x0 ^ 2 := sq_pos_of_ne_zero hx0
  exact mul_pos hM (lt_of_lt_of_le hpos hsingle)

/-- **General-measure Chang bound (Track 1 Theorem A).** For an arbitrary
probability `p : G → ℝ` and a dissociated set `σ` of characters,
`∑ γ ∈ σ, ‖fourierCoeff (M • p) γ‖ ^ 2 ≤ 2 * log (M * ∑ x, p x ^ 2)`,
with `M = Fintype.card G`. Proof: weighted Jensen under `p`, the squared
Cauchy--Schwarz transfer `(∑ p·e^{tB})² ≤ (∑ p²)(∑ e^{2tB})`, and the
frozen Bernstein bound `sum_exp_bern_le` at `2t`, concluded at `t = 1/2`. -/
theorem sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general {p : G → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ) :
    ∑ γ ∈ σ, ‖fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ‖ ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) * ∑ x, p x ^ 2) := by
  classical
  set a : AddChar G ℂ → ℂ :=
    fun γ => fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ with hadef
  have ha : ∀ γ, a γ = ∑ x, (p x : ℂ) * (starRingEnd ℂ) (γ x) := by
    intro γ
    exact fourierCoeff_measureDensity_apply_general p γ
  set S1 : ℝ := ∑ γ ∈ σ, ‖a γ‖ ^ 2 with hS1def
  have hMP2 : 0 < (Fintype.card G : ℝ) * ∑ x, p x ^ 2 :=
    card_mul_sum_sq_pos_general hp1
  have hP2 : (0 : ℝ) ≤ ∑ x, p x ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg (p x)
  have key : ∀ t : ℝ, 2 * t * S1 ≤
      Real.log ((Fintype.card G : ℝ) * ∑ x, p x ^ 2) + 2 * t ^ 2 * S1 := by
    intro t
    have hJ := exp_weighted_avg_le_avg_exp_general hp0 hp1 (bernFun a σ) t
    rw [bernFun_weighted_avg_general ha, ← hS1def] at hJ
    have hCauchy : (∑ x, p x * Real.exp (t * bernFun a σ x)) ^ 2 ≤
        (∑ x, p x ^ 2) * ∑ x, Real.exp ((2 * t) * bernFun a σ x) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => p x) (fun x => Real.exp (t * bernFun a σ x))
      have hexp : ∀ x, (Real.exp (t * bernFun a σ x)) ^ 2 =
          Real.exp ((2 * t) * bernFun a σ x) := by
        intro x
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hsumexp : (∑ x, (Real.exp (t * bernFun a σ x)) ^ 2) =
          ∑ x, Real.exp ((2 * t) * bernFun a σ x) :=
        Finset.sum_congr rfl fun x _ => hexp x
      rw [hsumexp] at h1
      exact h1
    have hBern2 := sum_exp_bern_le (a := a) (t := 2 * t) hdis
    have hcosh : ∏ γ ∈ σ, Real.cosh ((2 * t) * ‖a γ‖) ≤
        Real.exp (2 * t ^ 2 * S1) := by
      calc ∏ γ ∈ σ, Real.cosh ((2 * t) * ‖a γ‖)
          ≤ ∏ γ ∈ σ, Real.exp (((2 * t) * ‖a γ‖) ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun γ _ => (Real.cosh_pos _).le)
              (fun γ _ => Real.cosh_le_exp_half_sq _)
        _ = Real.exp (∑ γ ∈ σ, ((2 * t) * ‖a γ‖) ^ 2 / 2) :=
            (Real.exp_sum σ _).symm
        _ = Real.exp (2 * t ^ 2 * S1) := by
            congr 1
            rw [hS1def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => by ring
    have hBernSum : ∑ x, Real.exp ((2 * t) * bernFun a σ x) ≤
        (Fintype.card G : ℝ) * Real.exp (2 * t ^ 2 * S1) :=
      le_trans hBern2 (mul_le_mul_of_nonneg_left hcosh (Nat.cast_nonneg _))
    have hsq : (Real.exp (t * S1)) ^ 2 ≤
        ((Fintype.card G : ℝ) * ∑ x, p x ^ 2) * Real.exp (2 * t ^ 2 * S1) := by
      calc (Real.exp (t * S1)) ^ 2
          ≤ (∑ x, p x * Real.exp (t * bernFun a σ x)) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hJ 2
        _ ≤ (∑ x, p x ^ 2) * ∑ x, Real.exp ((2 * t) * bernFun a σ x) := hCauchy
        _ ≤ (∑ x, p x ^ 2) *
              ((Fintype.card G : ℝ) * Real.exp (2 * t ^ 2 * S1)) :=
            mul_le_mul_of_nonneg_left hBernSum hP2
        _ = ((Fintype.card G : ℝ) * ∑ x, p x ^ 2) *
              Real.exp (2 * t ^ 2 * S1) := by ring
    have hlog := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_exp,
      Real.log_mul hMP2.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    push_cast at hlog
    linarith [hlog]
  have hfinal := key (1 / 2)
  linarith [hfinal]

/-- Cardinality form of the general-measure Chang bound: a dissociated
subset of the `η`-large spectrum of an arbitrary probability `p` satisfies
`(card) * η² ≤ 2 log (M * P2)`. -/
theorem card_mul_sq_le_two_mul_log_measure_general {p : G → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ) {η : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ γ ∈ σ,
      η ≤ ‖fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ‖) :
    (σ.card : ℝ) * η ^ 2 ≤
      2 * Real.log ((Fintype.card G : ℝ) * ∑ x, p x ^ 2) := by
  refine le_trans ?_
    (sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general hp0 hp1 hdis)
  calc (σ.card : ℝ) * η ^ 2 = ∑ γ ∈ σ, η ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ σ,
          ‖fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ‖ ^ 2 :=
        Finset.sum_le_sum fun γ hγ => pow_le_pow_left₀ hη (hspec γ hγ) 2

/-- Weakened Phase-4 quoted form: the same bound with `log (2 + M * P2)`
in place of `log (M * P2)`. -/
theorem sum_norm_sq_fourierCoeff_measure_le_two_mul_log_two_add_general
    {p : G → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {σ : Finset (AddChar G ℂ)} (hdis : DissociatedSet σ) :
    ∑ γ ∈ σ, ‖fourierCoeff (fun x => (Fintype.card G : ℂ) * (p x : ℂ)) γ‖ ^ 2 ≤
      2 * Real.log (2 + (Fintype.card G : ℝ) * ∑ x, p x ^ 2) := by
  have hMP2 : 0 < (Fintype.card G : ℝ) * ∑ x, p x ^ 2 :=
    card_mul_sum_sq_pos_general hp1
  refine le_trans
    (sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general hp0 hp1 hdis) ?_
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hMP2 (by linarith)) (by norm_num)

/-- Specialization to `G = ZMod M` (Phase 4's group), with `M` written
explicitly instead of `Fintype.card (ZMod M)`. The characters are elements
of `AddChar (ZMod M) ℂ` (e.g. those given by `stdAddChar`); the bound is
parametrization-independent. -/
theorem sum_norm_sq_fourierCoeff_measure_zmod_le_two_mul_log_general
    {M : ℕ} [NeZero M] {p : ZMod M → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {σ : Finset (AddChar (ZMod M) ℂ)} (hdis : DissociatedSet σ) :
    ∑ γ ∈ σ, ‖fourierCoeff (fun x => (M : ℂ) * (p x : ℂ)) γ‖ ^ 2 ≤
      2 * Real.log ((M : ℝ) * ∑ x, p x ^ 2) := by
  have h := sum_norm_sq_fourierCoeff_measure_le_two_mul_log_general
    (G := ZMod M) hp0 hp1 hdis
  rwa [ZMod.card M] at h

end Erdos787Analytic
