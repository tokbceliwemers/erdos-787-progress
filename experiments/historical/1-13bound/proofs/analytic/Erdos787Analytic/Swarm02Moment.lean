import Erdos787Analytic.SamplerMomentBound
import Erdos787Analytic.SamplerTailInterface
import Erdos787Analytic.SamplerAverage

/-!
# Swarm 02: packaged moment bound, Markov step, and minimal choice of `m`

Clean packaged restatements of the sampler moment/Markov chain in §2 of
`paper/luna_1_13_proof_2026-12-10.md` (equations (4'), (5), (6)), proved
by applying the existing theorems in `SamplerMomentBound`,
`SamplerTailInterface`, and `SamplerAverage`:

* (a) Moment bound from a tail hypothesis: if `E ∈ [0, 1]` and
  `Pr (E > τ) ≤ 2 exp (-s τ)` for all `τ > 0`, then
  `∑ a, w a * (E a) ^ p ≤ (120 p / s) ^ p`, i.e.
  `EmpiricalTailMoment w E p (120 p / s)`.  This abstract form is
  *conditional on the named hypothesis `htail`*; it is exactly
  `moment_le_of_tail`.  The sampler specialization
  `swarm02_empirical_moment_le` (with `s = m u`) is
  `empirical_moment_le`, whose tail input is discharged upstream by the
  empirical Bernstein theorem.
* (b) Markov: if `EmpiricalTailMoment w E p K` and `2K ≤ ζ`, then the
  good-set weight `∑ ω ∈ {E ω ≤ ζ}, w ω` is at least `1/2`.  This is
  `half_good_of_tail_moment`, together with its tail-hypothesis form
  `swarm02_half_good_of_tail` and the `X`-averaged form
  `half_good_avg_pow` from `SamplerAverage` (where the hypothesis is
  `2K ^ p ≤ ζ ^ p` and the conclusion is about the `X`-averaged
  `p`-th moment `(card X)⁻¹ ∑ x ∈ X, (E a x) ^ p ≤ ζ ^ p`).
* (c) Combined minimal choice: with `C = 120`, the paper chooses the
  *least* `m ≥ 1` with `240 p₀ / (m u) ≤ ζ` (i.e. `2C p₀ / (m u) ≤ ζ`).
  Then `120 p₀ / (m u) ≤ ζ / 2`, so the moment bound of (a) in the form
  `E [E ^ p₀] ≤ (120 p₀ / (m u)) ^ p₀` improves to
  `E [E ^ p₀] ≤ (ζ / 2) ^ p₀`, and (b) gives good-set weight `≥ 1/2`.
  Minimality is essential, not just the inequality: it is what bounds
  `m ≤ 240 p₀ / (u ζ) + 1` (used for the rank budget (11) in the paper).
  `swarm02_exists_minimal_m` supplies this least `m` unconditionally
  for `p₀ ≥ 1`, `u > 0`, `ζ > 0`, and
  `swarm02_exists_minimal_m_empirical` packages the least choice with
  the empirical moment bound `≤ (ζ / 2) ^ p₀` and the half-good conclusion.

No new analytic input is proved here: every theorem is a direct
application of `moment_le_of_tail`, `empirical_moment_le`,
`half_good_of_tail_moment`, `half_good_avg_pow`, or
`sum_weighted_avg_pow_le_of_pointwise` from the three imported files,
plus elementary arithmetic and `Nat.find` for the least `m`.
-/

namespace Erdos787Analytic

/-- (a) Moment bound from an exponential tail hypothesis, in both the
`EmpiricalTailMoment` interface form and the raw finite-sum form
`E [E ^ p] ≤ (120 p / s) ^ p` of paper §2, equation (5).

Conditionality: this is conditional on the named tail hypothesis
`htail`; see `swarm02_empirical_moment_le` for the sampler
specialization whose tail is discharged upstream. -/
theorem swarm02_moment_le_of_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    {E : Ω → ℝ} (hE0 : ∀ a, 0 ≤ E a) (hE1 : ∀ a, E a ≤ 1)
    {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : 1 ≤ p)
    (htail : ∀ τ : ℝ, 0 < τ →
      ∑ a ∈ Finset.univ.filter (fun a => τ < E a), w a ≤
        2 * Real.exp (-s * τ)) :
    EmpiricalTailMoment w E p (120 * (p : ℝ) / s) ∧
      ∑ a, w a * (E a) ^ p ≤ (120 * (p : ℝ) / s) ^ p := by
  have h := moment_le_of_tail hw0 hw1 hE0 hE1 hs hp htail
  exact ⟨h, h⟩

/-- (a) Sampler specialization with `s = m * u`: the empirical deviation
excess of Bernoulli summands has `p`-th moment at most
`(120 p / (m u)) ^ p`, in `EmpiricalTailMoment` form.  This is
`empirical_moment_le`; unlike `swarm02_moment_le_of_tail` it takes no
tail hypothesis, because the empirical Bernstein tail is proved
upstream in `SamplerEmpiricalBernstein`. -/
theorem swarm02_empirical_moment_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) :
    EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
      (fun x : Fin m → Ω => max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0)
      p (120 * (p : ℝ) / ((m : ℝ) * u)) :=
  empirical_moment_le w hw0 hw1 Y hY0 hY1 hf hm hu0 hu1 hp

/-- (b) Markov step, scalar form: if the `p`-th moment of `E` is at most
`K ^ p` and `2K ≤ ζ`, then at least half of the weight is good
(`E ω ≤ ζ`).  This is `half_good_of_tail_moment` from
`SamplerTailInterface` (paper §2, equation (6)). -/
theorem swarm02_half_good_of_moment
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℝ) (hE : ∀ ω, 0 ≤ E ω)
    {p : ℕ} (hp : 1 ≤ p) {K ζ : ℝ} (hK0 : 0 ≤ K) (hζ : 0 < ζ)
    (hmoment : EmpiricalTailMoment w E p K) (hKζ : 2 * K ≤ ζ) :
    (1 : ℝ) / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω :=
  half_good_of_tail_moment w hw0 hw1 E hE hp hK0 hζ hmoment hKζ

/-- (a)+(b) combined in one step: from the exponential tail hypothesis
of (a) and the threshold condition `2 * (120 p / s) ≤ ζ`, at least half
of the weight has `E ω ≤ ζ`.  Conditional on `htail`, as in (a). -/
theorem swarm02_half_good_of_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    {E : Ω → ℝ} (hE0 : ∀ a, 0 ≤ E a) (hE1 : ∀ a, E a ≤ 1)
    {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : 1 ≤ p)
    (htail : ∀ τ : ℝ, 0 < τ →
      ∑ a ∈ Finset.univ.filter (fun a => τ < E a), w a ≤
        2 * Real.exp (-s * τ))
    {ζ : ℝ} (hζ : 0 < ζ) (hKζ : 2 * (120 * (p : ℝ) / s) ≤ ζ) :
    (1 : ℝ) / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω := by
  have hmoment := (swarm02_moment_le_of_tail hw0 hw1 hE0 hE1 hs hp htail).1
  have hK0 : (0 : ℝ) ≤ 120 * (p : ℝ) / s :=
    div_nonneg (by positivity) hs.le
  exact swarm02_half_good_of_moment w hw0 hw1 E hE0 hp hK0 hζ hmoment hKζ

/-- (b) Markov step, `X`-averaged form from `SamplerAverage`: if every
pointwise `p`-th moment over tuples is at most `K ^ p` and
`2K ^ p ≤ ζ ^ p`, then at least half of the tuple weight has
`X`-averaged `p`-th error moment at most `ζ ^ p`.  This is
`half_good_avg_pow`. -/
theorem swarm02_half_good_avg_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset Ω} (hX : X.Nonempty)
    {wT : ι → ℝ} (hwT0 : ∀ a, 0 ≤ wT a) (hwT1 : (∑ a, wT a) = 1)
    {E : ι → Ω → ℝ} (hE : ∀ a x, 0 ≤ E a x) (p : ℕ)
    {K ζ : ℝ} (hK0 : 0 ≤ K) (hζ : 0 < ζ)
    (hmoment : ∀ x ∈ X, (∑ a, wT a * (E a x) ^ p) ≤ K ^ p)
    (hKζ : 2 * K ^ p ≤ ζ ^ p) :
    (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
      (fun a => ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p ≤ ζ ^ p), wT a :=
  half_good_avg_pow hX hwT0 hwT1 hE p hK0 hζ hmoment hKζ

/-- Arithmetic core of (c): `240 p₀ / (m u) ≤ ζ` is `2 * (120 p₀ / (m u)) ≤ ζ`,
hence `120 p₀ / (m u) ≤ ζ / 2`. -/
theorem swarm02_one_twenty_le_half_of_240_le {p₀ m : ℕ} (hm : 1 ≤ m)
    {u : ℝ} (hu : 0 < u) {ζ : ℝ}
    (h240 : 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ) :
    120 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ / 2 ∧
      0 ≤ 120 * (p₀ : ℝ) / ((m : ℝ) * u) ∧
      2 * (120 * (p₀ : ℝ) / ((m : ℝ) * u)) ≤ ζ := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hKnn : (0 : ℝ) ≤ 120 * (p₀ : ℝ) / ((m : ℝ) * u) :=
    div_nonneg (by positivity) (mul_nonneg hmpos.le hu.le)
  have heq : (240 : ℝ) * (p₀ : ℝ) / ((m : ℝ) * u) =
      2 * (120 * (p₀ : ℝ) / ((m : ℝ) * u)) := by ring
  have h2K : 2 * (120 * (p₀ : ℝ) / ((m : ℝ) * u)) ≤ ζ := by
    rw [← heq]
    exact h240
  exact ⟨by linarith, hKnn, h2K⟩

/-- Arithmetic core of (c) in the powered form used by
`half_good_avg_pow`: `240 p₀ / (m u) ≤ ζ` implies
`2 * (120 p₀ / (m u)) ^ p₀ ≤ ζ ^ p₀` for `p₀ ≥ 1`. -/
theorem swarm02_two_mul_pow_le_of_240_le {p₀ : ℕ} (hp₀ : 1 ≤ p₀)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u)
    {ζ : ℝ} (hζ : 0 < ζ)
    (h240 : 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ) :
    2 * (120 * (p₀ : ℝ) / ((m : ℝ) * u)) ^ p₀ ≤ ζ ^ p₀ := by
  obtain ⟨hKhalf, hKnn, -⟩ := swarm02_one_twenty_le_half_of_240_le hm hu h240
  have hple : (120 * (p₀ : ℝ) / ((m : ℝ) * u)) ^ p₀ ≤ (ζ / 2) ^ p₀ :=
    pow_le_pow_left₀ hKnn hKhalf p₀
  have h2p : (2 : ℝ) ≤ 2 ^ p₀ := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p₀ := pow_le_pow_right₀ (by norm_num) hp₀
  have hζp : (0 : ℝ) ≤ ζ ^ p₀ := pow_nonneg hζ.le p₀
  calc 2 * (120 * (p₀ : ℝ) / ((m : ℝ) * u)) ^ p₀ ≤ 2 * (ζ / 2) ^ p₀ :=
        mul_le_mul_of_nonneg_left hple (by norm_num)
    _ = (2 / 2 ^ p₀) * ζ ^ p₀ := by
        rw [div_pow]
        ring
    _ ≤ 1 * ζ ^ p₀ :=
        mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity : (0 : ℝ) < 2 ^ p₀)).mpr h2p) hζp
    _ = ζ ^ p₀ := one_mul _

/-- (c) Combined, scalar tail form: if `m ≥ 1` satisfies
`240 p₀ / (m u) ≤ ζ` and the tail hypothesis holds with `s = m u`, then
`E [E ^ p₀] ≤ (ζ / 2) ^ p₀` (both as `EmpiricalTailMoment w E p₀ (ζ / 2)`
and as the raw finite sum), and at least half of the weight is good
(`E ω ≤ ζ`).  Follows from (a) with `s = m u`, the arithmetic lemma, and (b).
Conditional on `htail`, as in (a). -/
theorem swarm02_moment_le_half_zeta_of_240_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Ω → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    {E : Ω → ℝ} (hE0 : ∀ a, 0 ≤ E a) (hE1 : ∀ a, E a ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 < u)
    {p₀ : ℕ} (hp₀ : 1 ≤ p₀) {ζ : ℝ} (hζ : 0 < ζ)
    (htail : ∀ τ : ℝ, 0 < τ →
      ∑ a ∈ Finset.univ.filter (fun a => τ < E a), w a ≤
        2 * Real.exp (-((m : ℝ) * u) * τ))
    (h240 : 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ) :
    EmpiricalTailMoment w E p₀ (ζ / 2) ∧
      ∑ a, w a * (E a) ^ p₀ ≤ (ζ / 2) ^ p₀ ∧
      (1 : ℝ) / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => E ω ≤ ζ), w ω := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  obtain ⟨hKhalf, hKnn, h2K⟩ :=
    swarm02_one_twenty_le_half_of_240_le hm hu h240
  have hmoment120 := (swarm02_moment_le_of_tail hw0 hw1 hE0 hE1
    (mul_pos hmpos hu) hp₀ htail).1
  have hmomhalf : EmpiricalTailMoment w E p₀ (ζ / 2) :=
    le_trans hmoment120 (pow_le_pow_left₀ hKnn hKhalf p₀)
  have hgood := swarm02_half_good_of_moment w hw0 hw1 E hE0 hp₀ hKnn hζ
    hmoment120 h2K
  exact ⟨hmomhalf, hmomhalf, hgood⟩

/-- (c) Combined, empirical sampler form: if `m ≥ 1` satisfies
`240 p₀ / (m u) ≤ ζ`, then the empirical deviation excess has
`EmpiricalTailMoment … p₀ (ζ / 2)`, i.e. its `p₀`-moment is at most
`(ζ / 2) ^ p₀`, and at least half of the product weight is good
(`E ≤ ζ`).  No tail hypothesis is needed: the moment input is
`swarm02_empirical_moment_le`. -/
theorem swarm02_empirical_moment_le_half_zeta_of_240_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p₀ : ℕ} (hp₀ : 1 ≤ p₀) {ζ : ℝ} (hζ : 0 < ζ)
    (h240 : 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ) :
    EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
        (fun x : Fin m → Ω =>
          max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0) p₀ (ζ / 2) ∧
      (1 : ℝ) / 2 ≤ ∑ x ∈ Finset.univ.filter
        (fun x : Fin m → Ω =>
          max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0 ≤ ζ),
        productWeight (fun _ : Fin m => w) x := by
  classical
  have h120 := swarm02_empirical_moment_le w hw0 hw1 Y hY0 hY1 hf hm hu0 hu1 hp₀
  obtain ⟨hKhalf, hKnn, h2K⟩ :=
    swarm02_one_twenty_le_half_of_240_le hm hu0 h240
  have hpw1 : ∑ x : Fin m → Ω, productWeight (fun _ : Fin m => w) x = 1 := by
    have h := Fintype.prod_sum (fun _ : Fin m => w)
    simp only [hw1, Finset.prod_const_one] at h
    simp only [productWeight]
    exact h.symm
  have hE0 : ∀ x : Fin m → Ω,
      0 ≤ max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0 :=
    fun x => le_max_right _ _
  have hmomhalf : EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
        (fun x : Fin m → Ω =>
          max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0) p₀ (ζ / 2) :=
    le_trans h120 (pow_le_pow_left₀ hKnn hKhalf p₀)
  have hgood := swarm02_half_good_of_moment (productWeight (fun _ : Fin m => w))
    (fun x => Finset.prod_nonneg fun i _ => hw0 (x i)) hpw1
    (fun x : Fin m → Ω => max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0) hE0
    hp₀ hKnn hζ h120 h2K
  exact ⟨hmomhalf, hgood⟩

/-- (c) Combined, averaged (`‖E‖_{p₀}^{p₀}` over `X`) form: if every
pointwise moment over tuples is at most `(120 p₀ / (m u)) ^ p₀` and
`240 p₀ / (m u) ≤ ζ`, then the tuple-average of the `X`-averaged
`p₀`-th moment is at most `(ζ / 2) ^ p₀`, and at least half of the tuple
weight has `X`-averaged `p₀`-th moment at most `ζ ^ p₀`.  This is the
finite-Fubini/`SamplerAverage` form of paper §2 (`E_a ‖E_a‖_{L^{p₀}}^{p₀}`). -/
theorem swarm02_avg_moment_le_half_zeta_of_240_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset Ω} (hX : X.Nonempty)
    {wT : ι → ℝ} (hwT0 : ∀ a, 0 ≤ wT a) (hwT1 : (∑ a, wT a) = 1)
    {E : ι → Ω → ℝ} (hE : ∀ a x, 0 ≤ E a x)
    {p₀ : ℕ} (hp₀ : 1 ≤ p₀) {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ} (hu : 0 < u) {ζ : ℝ} (hζ : 0 < ζ)
    (hpoint : ∀ x ∈ X, (∑ a, wT a * (E a x) ^ p₀) ≤
      (120 * (p₀ : ℝ) / ((m : ℝ) * u)) ^ p₀)
    (h240 : 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ) :
    (∑ a, wT a * (((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p₀)) ≤ (ζ / 2) ^ p₀ ∧
      (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
        (fun a => ((X.card : ℝ))⁻¹ * ∑ x ∈ X, (E a x) ^ p₀ ≤ ζ ^ p₀), wT a := by
  obtain ⟨hKhalf, hKnn, -⟩ := swarm02_one_twenty_le_half_of_240_le hm hu h240
  have hpointζ : ∀ x ∈ X, (∑ a, wT a * (E a x) ^ p₀) ≤ (ζ / 2) ^ p₀ :=
    fun x hx => le_trans (hpoint x hx)
      (pow_le_pow_left₀ hKnn hKhalf p₀)
  have havg := sum_weighted_avg_pow_le_of_pointwise hX hwT0 hE p₀ hpointζ
  have hgood := half_good_avg_pow hX hwT0 hwT1 hE p₀ hKnn hζ hpoint
    (swarm02_two_mul_pow_le_of_240_le hp₀ hm hu hζ h240)
  exact ⟨havg, hgood⟩

/-- Existence of the *least* `m ≥ 1` with `240 p₀ / (m u) ≤ ζ`, together
with the upper bound that minimality (not the inequality alone) gives:
`(m : ℝ) ≤ 240 p₀ / (u ζ) + 1`.  The last clause is the `m ≍ p₀ / (u ζ)`
bound used for the rank budget in paper §2, equation (11). -/
theorem swarm02_exists_minimal_m {p₀ : ℕ} (hp₀ : 1 ≤ p₀)
    {u ζ : ℝ} (hu : 0 < u) (hζ : 0 < ζ) :
    ∃ m : ℕ, 1 ≤ m ∧ 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ ∧
      (∀ k : ℕ, 1 ≤ k → k < m → ζ < 240 * (p₀ : ℝ) / ((k : ℝ) * u)) ∧
      (m : ℝ) ≤ 240 * (p₀ : ℝ) / (u * ζ) + 1 := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (240 * (p₀ : ℝ) / (u * ζ))
    have hm1nat : 1 ≤ max N 1 := le_max_right N 1
    have hmposN : 0 < max N 1 := lt_of_lt_of_le (by norm_num) hm1nat
    have hmpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hmposN
    have hmN : N ≤ max N 1 := le_max_left N 1
    have hNm : 240 * (p₀ : ℝ) / (u * ζ) < ((max N 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast hmN)
    have h1 : 240 * (p₀ : ℝ) < ((max N 1 : ℕ) : ℝ) * (u * ζ) :=
      (div_lt_iff₀ (mul_pos hu hζ)).mp hNm
    refine ⟨max N 1, hm1nat, ?_⟩
    rw [div_le_iff₀ (mul_pos hmpos hu)]
    calc 240 * (p₀ : ℝ) ≤ ((max N 1 : ℕ) : ℝ) * (u * ζ) := h1.le
      _ = ζ * (((max N 1 : ℕ) : ℝ) * u) := by ring
  set m₀ : ℕ := Nat.find hex with hm₀def
  have hm₀spec := Nat.find_spec hex
  obtain ⟨hm1, hmLe⟩ := hm₀spec
  have hnot : ∀ k : ℕ, k < m₀ →
      ¬ (1 ≤ k ∧ 240 * (p₀ : ℝ) / ((k : ℝ) * u) ≤ ζ) :=
    fun k hk => Nat.find_min hex hk
  have hmin : ∀ k : ℕ, 1 ≤ k → k < m₀ →
      ζ < 240 * (p₀ : ℝ) / ((k : ℝ) * u) := by
    intro k hk1 hklt
    have hkn := hnot k hklt
    have hkn' : ¬ (240 * (p₀ : ℝ) / ((k : ℝ) * u) ≤ ζ) := by
      intro hle
      exact hkn ⟨hk1, hle⟩
    exact not_le.mp hkn'
  have hupper : (m₀ : ℝ) ≤ 240 * (p₀ : ℝ) / (u * ζ) + 1 := by
    by_cases hm_eq : m₀ = 1
    · rw [hm_eq]
      have htermnn : (0 : ℝ) ≤ 240 * (p₀ : ℝ) / (u * ζ) :=
        div_nonneg (by positivity) (mul_nonneg hu.le hζ.le)
      simp only [Nat.cast_one]
      linarith
    · have hm2 : 2 ≤ m₀ := by omega
      have hk1 : 1 ≤ m₀ - 1 := by omega
      have hklt : m₀ - 1 < m₀ := by omega
      have hfail := hmin (m₀ - 1) hk1 hklt
      have hposk : (0 : ℝ) < (((m₀ - 1 : ℕ) : ℝ) * u) := by
        have h1 : (0 : ℝ) < (((m₀ - 1 : ℕ) : ℝ)) := by
          exact_mod_cast (show 0 < m₀ - 1 by omega)
        exact mul_pos h1 hu
      have hlt : ζ * ((((m₀ - 1 : ℕ) : ℝ)) * u) < 240 * (p₀ : ℝ) :=
        (lt_div_iff₀ hposk).mp hfail
      have hylt : (((m₀ - 1 : ℕ) : ℝ)) < 240 * (p₀ : ℝ) / (u * ζ) := by
        rw [lt_div_iff₀ (mul_pos hu hζ)]
        have heq : (((m₀ - 1 : ℕ) : ℝ)) * (u * ζ) =
            ζ * ((((m₀ - 1 : ℕ) : ℝ)) * u) := by ring
        rw [heq]
        exact hlt
      have hm₀eq : (m₀ : ℝ) = (((m₀ - 1 : ℕ) : ℝ)) + 1 := by
        calc (m₀ : ℝ) = ((((m₀ - 1) + 1 : ℕ)) : ℝ) := by
              rw [Nat.sub_add_cancel hm1]
          _ = (((m₀ - 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
      rw [hm₀eq]
      linarith
  exact ⟨m₀, hm1, hmLe, hmin, hupper⟩

/-- (c) Culminating packaged form: for the empirical sampler, *choose*
the least `m ≥ 1` with `240 p₀ / (m u) ≤ ζ`.  For this `m`:
`m ≤ 240 p₀ / (u ζ) + 1`, every smaller positive `k` fails the
`240`-inequality, the empirical `p₀`-moment is at most `(ζ / 2) ^ p₀`,
and at least half of the product weight is good (`E ≤ ζ`). -/
theorem swarm02_exists_minimal_m_empirical
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (Y : Ω → ℝ) (hY0 : ∀ a, 0 ≤ Y a) (hY1 : ∀ a, Y a ≤ 1)
    {f : ℝ} (hf : ∑ a, w a * Y a = f)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p₀ : ℕ} (hp₀ : 1 ≤ p₀) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ m : ℕ, 1 ≤ m ∧ 240 * (p₀ : ℝ) / ((m : ℝ) * u) ≤ ζ ∧
      (∀ k : ℕ, 1 ≤ k → k < m → ζ < 240 * (p₀ : ℝ) / ((k : ℝ) * u)) ∧
      (m : ℝ) ≤ 240 * (p₀ : ℝ) / (u * ζ) + 1 ∧
      EmpiricalTailMoment (productWeight (fun _ : Fin m => w))
          (fun x : Fin m → Ω =>
            max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0) p₀ (ζ / 2) ∧
      (1 : ℝ) / 2 ≤ ∑ x ∈ Finset.univ.filter
          (fun x : Fin m → Ω =>
            max (|(∑ j, Y (x j)) / (m : ℝ) - f| - u * f) 0 ≤ ζ),
          productWeight (fun _ : Fin m => w) x := by
  obtain ⟨m, hm1, hm240, hmin, hupper⟩ :=
    swarm02_exists_minimal_m hp₀ hu0 hζ
  obtain ⟨hmom, hgood⟩ :=
    swarm02_empirical_moment_le_half_zeta_of_240_le
      w hw0 hw1 Y hY0 hY1 hf hm1 hu0 hu1 hp₀ hζ hm240
  exact ⟨m, hm1, hm240, hmin, hupper, hmom, hgood⟩

end Erdos787Analytic
