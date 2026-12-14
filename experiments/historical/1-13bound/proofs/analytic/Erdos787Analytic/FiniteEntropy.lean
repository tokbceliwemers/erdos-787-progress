import Erdos787Analytic.ChangDissociated

/-!
# Finite entropy and relative entropy

This module formalizes finite entropy and the Gibbs inequality
\(D(p\|q)\ge0\), together with the entropy computation for a uniform
dissociated subset-sum distribution.  These are the first ingredients of
the entropy proof of Chang's theorem; the entropy-increment argument itself
is not proved here.
-/

namespace Erdos787Analytic

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shannon entropy of a finite probability mass function (with the
convention `0 * log 0 = 0`, matching `Real.log 0 = 0`). -/
noncomputable def entropy (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- Relative entropy \(D(p\|q)=\sum_i p_i\log(p_i/q_i)\). -/
noncomputable def relEntropy (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

omit [DecidableEq ι] in
/-- Gibbs' inequality: relative entropy is nonnegative. -/
theorem relEntropy_nonneg (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ relEntropy p q := by
  have hterm : ∀ i, p i * Real.log (q i / p i) ≤ q i - p i := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0, (hq i).le]
    · have hppos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) hppos)
      calc
        p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
          mul_le_mul_of_nonneg_left hlog (hp i)
        _ = q i - p i := by field_simp [hp0]
  have hsum : (∑ i, p i * Real.log (q i / p i)) ≤ 0 := by
    calc
      (∑ i, p i * Real.log (q i / p i)) ≤ ∑ i, (q i - p i) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, q i) - ∑ i, p i := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hq1, hp1]; norm_num
  have heq : ∀ i, p i * Real.log (p i / q i) =
      -(p i * Real.log (q i / p i)) := by
    intro i
    by_cases hp0 : p i = 0
    · simp [hp0]
    · rw [Real.log_div hp0 (hq i).ne', Real.log_div (hq i).ne' hp0]
      ring
  unfold relEntropy
  rw [Finset.sum_congr rfl fun i _ => heq i, Finset.sum_neg_distrib]
  linarith

/-- Entropy of the uniform distribution on a nonempty finite set. -/
theorem entropy_uniform (s : Finset ι) (hs : s.Nonempty) :
    entropy (fun i => if i ∈ s then ((s.card : ℝ))⁻¹ else 0) =
      Real.log (s.card : ℝ) := by
  have hs0 : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold entropy
  have hterm : ∀ i : ι,
      (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) *
          Real.log (if i ∈ s then ((s.card : ℝ))⁻¹ else 0) =
        if i ∈ s then ((s.card : ℝ))⁻¹ * Real.log ((s.card : ℝ))⁻¹ else 0 := by
    intro i
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Real.log_inv]
  field_simp [hs0]

set_option maxHeartbeats 400000 in
/-- Padé lower bound for the logarithm on `[1, ∞)`:
\(\log x \ge 2(x-1)/(x+1)\). -/
theorem log_ge_padé {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun t : ℝ => Real.log t - 2 * ((t - 1) / (t + 1)))
        (1 / t - 4 / (t + 1) ^ 2) t := by
    intro t ht
    have ht1 : 1 < t := ht
    have htpos : 0 < t := by linarith
    have ht1ne : t + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt Real.log t⁻¹ t :=
      Real.hasDerivAt_log (ne_of_gt htpos)
    have h2 : HasDerivAt (fun t : ℝ => (t - 1) / (t + 1)) (2 / (t + 1) ^ 2) t := by
      have hdiv := ((hasDerivAt_id t).sub_const (1 : ℝ)).div
        ((hasDerivAt_id t).add_const (1 : ℝ)) ht1ne
      convert hdiv using 1
      · funext s
        simp
      · field_simp [ht1ne]
        simp only [id_eq]
        ring
    have h := h1.sub (h2.const_mul (2 : ℝ))
    convert h using 1
    rw [one_div]
    ring_nf
  have hcont : ContinuousOn
      (fun t : ℝ => Real.log t - 2 * ((t - 1) / (t + 1))) (Set.Ici 1) := by
    apply ContinuousOn.sub
    · exact Real.continuousOn_log.mono (fun y hy => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hy1 : 1 ≤ y := hy
        linarith)
    · apply ContinuousOn.const_mul
      apply ContinuousOn.div
      · exact continuousOn_id.sub continuousOn_const
      · exact continuousOn_id.add continuousOn_const
      · intro y hy
        have hy1 : 1 ≤ y := hy
        exact ne_of_gt (add_pos_of_nonneg_of_pos (le_trans zero_le_one hy1) one_pos)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ)) hcont
    (f' := fun t => 1 / t - 4 / (t + 1) ^ 2)
    (fun t ht => by
      rw [interior_Ici] at ht
      exact (hderiv t ht).hasDerivWithinAt)
    (by
      intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := ht
      have htpos : 0 < t := by linarith [ht1]
      have heq : (1 : ℝ) / t - 4 / (t + 1) ^ 2 =
          (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp [htpos.ne']
        ring
      rw [heq]
      exact div_nonneg (sq_nonneg _) (mul_nonneg htpos.le (sq_nonneg _)))
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.log_one] at hle
  simp at hle
  rw [mul_div_assoc]
  linarith [hle]

/-- Monotonicity of the derivative of binary KL divergence: for
`0 < a₁ < a₂ < 1` and `0 < b < 1`,
\(\log\frac{a_1(1-b)}{b(1-a_1)}-4(a_1-b)
\le \log\frac{a_2(1-b)}{b(1-a_2)}-4(a_2-b)\).
This is the calculus core of binary Pinsker's inequality. -/
theorem binaryKL_deriv_mono {b a1 a2 : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (ha1 : 0 < a1) (h12 : a1 < a2) (ha2 : a2 < 1) :
    Real.log (a1 * (1 - b) / (b * (1 - a1))) - 4 * (a1 - b) ≤
      Real.log (a2 * (1 - b) / (b * (1 - a2))) - 4 * (a2 - b) := by
  have hΔ : 0 < a2 - a1 := sub_pos.mpr h12
  have hpad1 : 2 * (a2 - a1) / (a2 + a1) ≤ Real.log (a2 / a1) := by
    have hx : 1 ≤ a2 / a1 := (le_div_iff₀ ha1).mpr (by simpa using h12.le)
    have h := log_ge_padé hx
    have heq : 2 * (a2 / a1 - 1) / (a2 / a1 + 1) =
        2 * (a2 - a1) / (a2 + a1) := by
      field_simp [ha1.ne']
    rwa [heq] at h
  have hpad2 : 2 * (a2 - a1) / (2 - a1 - a2) ≤
      Real.log ((1 - a1) / (1 - a2)) := by
    have hpos : 0 < 1 - a2 := by linarith
    have hx : 1 ≤ (1 - a1) / (1 - a2) :=
      (le_div_iff₀ hpos).mpr (by linarith [h12.le])
    have h := log_ge_padé hx
    have heq : 2 * ((1 - a1) / (1 - a2) - 1) / ((1 - a1) / (1 - a2) + 1) =
        2 * (a2 - a1) / (2 - a1 - a2) := by
      field_simp [hpos.ne']
      ring
    rwa [heq] at h
  have hsumge : 4 * (a2 - a1) ≤
      Real.log (a2 / a1) + Real.log ((1 - a1) / (1 - a2)) := by
    have hdenpos : 0 < (a1 + a2) * (2 - a1 - a2) :=
      mul_pos (by linarith) (by linarith)
    have hden1 : (a1 + a2) * (2 - a1 - a2) ≤ 1 := by
      nlinarith [sq_nonneg ((a1 + a2) - 1)]
    have heq : 2 * (a2 - a1) / (a2 + a1) + 2 * (a2 - a1) / (2 - a1 - a2) =
        4 * (a2 - a1) / ((a1 + a2) * (2 - a1 - a2)) := by
      have h1 : a1 + a2 ≠ 0 := ne_of_gt (by linarith [ha1, h12])
      have h2 : (2 - a1 - a2) ≠ 0 := by linarith
      rw [add_comm a2 a1, div_add_div _ _ h1 h2]
      congr 1
      ring
    calc
      4 * (a2 - a1) ≤ 4 * (a2 - a1) / ((a1 + a2) * (2 - a1 - a2)) := by
        refine (le_div_iff₀ hdenpos).mpr ?_
        have h := mul_le_mul_of_nonneg_left hden1 (show (0 : ℝ) ≤ 4 * (a2 - a1) by linarith [hΔ.le])
        simpa using h
      _ = 2 * (a2 - a1) / (a2 + a1) + 2 * (a2 - a1) / (2 - a1 - a2) := heq.symm
      _ ≤ Real.log (a2 / a1) + Real.log ((1 - a1) / (1 - a2)) :=
        add_le_add hpad1 hpad2
  have hlogdiff : Real.log (a2 * (1 - b) / (b * (1 - a2))) -
        Real.log (a1 * (1 - b) / (b * (1 - a1))) =
      Real.log (a2 / a1) + Real.log ((1 - a1) / (1 - a2)) := by
    have hprod_eq : a2 * (1 - b) / (b * (1 - a2)) =
        (a2 / a1) * ((1 - a1) / (1 - a2)) *
          (a1 * (1 - b) / (b * (1 - a1))) := by
      field_simp [ha1.ne', hb0.ne', show (1 - a1) ≠ 0 by linarith,
        show (1 - a2) ≠ 0 by linarith]
    rw [hprod_eq,
      Real.log_mul (mul_ne_zero (div_ne_zero (ne_of_gt (lt_trans ha1 h12)) ha1.ne')
        (div_ne_zero (by linarith) (by linarith)))
        (div_ne_zero (mul_ne_zero ha1.ne' (by linarith))
          (mul_ne_zero hb0.ne' (by linarith))),
      Real.log_mul (div_ne_zero (ne_of_gt (lt_trans ha1 h12)) ha1.ne')
        (div_ne_zero (by linarith) (by linarith))]
    ring
  linarith [hsumge, hlogdiff]

set_option maxHeartbeats 800000 in
theorem hasDerivAt_binaryKL {b t : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt
      (fun t : ℝ => t * Real.log (t / b) +
        (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2)
      (Real.log (t * (1 - b) / (b * (1 - t))) - 4 * (t - b)) t := by
  have ht1ne : (1 - t) ≠ 0 := by linarith
  have hb1ne : (1 - b) ≠ 0 := by linarith
  have hlogdiv : HasDerivAt (fun t : ℝ => Real.log (t / b)) (1 / t) t := by
    have hdiv : HasDerivAt (fun t : ℝ => t / b) (1 / b) t :=
      (hasDerivAt_id t).div_const b
    have hcomp := (Real.hasDerivAt_log (div_ne_zero ht0.ne' hb0.ne')).comp t hdiv
    convert hcomp using 1
    · funext s
      rfl
    · field_simp [ht0.ne', hb0.ne']
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log (t / b))
      (Real.log (t / b) + 1) t := by
    have h := (hasDerivAt_id t).mul hlogdiv
    convert h using 1
    · funext s
      simp only [Pi.mul_apply, id_eq]
    · simp only [id_eq]
      rw [mul_one_div_cancel ht0.ne']
      ring
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℝ)
  have hlogdiv2 : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - b)))
      (-1 / (1 - t)) t := by
    have hdiv : HasDerivAt (fun t : ℝ => (1 - t) / (1 - b)) (-1 / (1 - b)) t :=
      hsub.div_const (1 - b)
    have hcomp := (Real.hasDerivAt_log
      (div_ne_zero ht1ne hb1ne)).comp t hdiv
    convert hcomp using 1
    · funext s
      congr 1
    · field_simp [ht1ne, hb1ne]
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - b)))
      (-Real.log ((1 - t) / (1 - b)) - 1) t := by
    have h := hsub.mul hlogdiv2
    convert h using 1
    field_simp [ht1ne]
    ring
  have h3 : HasDerivAt (fun t : ℝ => 2 * (t - b) ^ 2) (4 * (t - b)) t := by
    have hpow := (((hasDerivAt_id t).sub_const b).pow 2).const_mul (2 : ℝ)
    convert hpow using 1
    · funext s
      simp [Pi.pow_apply]
    · simp
      ring
  have h := (h1.add h2).sub h3
  convert h using 1
  rw [Real.log_div ht0.ne' hb0.ne',
    Real.log_div ht1ne hb1ne,
    Real.log_div (mul_ne_zero ht0.ne' hb1ne) (mul_ne_zero hb0.ne' ht1ne),
    Real.log_mul ht0.ne' hb1ne, Real.log_mul hb0.ne' ht1ne]
  ring

set_option maxHeartbeats 800000 in
/-- Binary Pinsker's inequality: for `a b ∈ (0,1)`,
\(2(a-b)^2 \le a\log(a/b)+(1-a)\log((1-a)/(1-b))\). -/
theorem binaryKL_ge {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    2 * (a - b) ^ 2 ≤
      a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  set φ : ℝ → ℝ := fun t =>
    t * Real.log (t / b) + (1 - t) * Real.log ((1 - t) / (1 - b)) -
      2 * (t - b) ^ 2 with hφdef
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv φ t = Real.log (t * (1 - b) / (b * (1 - t))) - 4 * (t - b) :=
    fun t ht => (hasDerivAt_binaryKL hb0 hb1 ht.1 ht.2).deriv
  have hφb : φ b = 0 := by
    rw [hφdef]
    simp [div_self hb0.ne', div_self (show (1 - b) ≠ 0 by linarith)]
  have hgb : Real.log (b * (1 - b) / (b * (1 - b))) - 4 * (b - b) = 0 := by
    simp [div_self (mul_ne_zero hb0.ne' (show (1 - b) ≠ 0 by linarith))]
  rcases lt_trichotomy a b with hlt | heq | hgt
  · obtain ⟨c, hc, hcderiv⟩ := exists_deriv_eq_slope φ hlt
      (fun x hx => ((hasDerivAt_binaryKL hb0 hb1 (lt_of_lt_of_le ha0 hx.1)
        (lt_of_le_of_lt hx.2 hb1)).continuousAt).continuousWithinAt)
      (fun x hx => ((hasDerivAt_binaryKL hb0 hb1 (lt_trans ha0 hx.1)
        (lt_trans hx.2 hb1)).differentiableAt).differentiableWithinAt)
    have hgc : deriv φ c ≤ 0 := by
      rw [hder c ⟨lt_trans ha0 hc.1, lt_trans hc.2 hb1⟩]
      have hmono := binaryKL_deriv_mono hb0 hb1 (lt_trans ha0 hc.1) hc.2 hb1
      rwa [hgb] at hmono
    rw [hφb] at hcderiv
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hle : (0 - φ a) / (b - a) ≤ 0 := by rwa [hcderiv] at hgc
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    simp only [zero_mul] at hmul
    have hφa : (0 : ℝ) ≤ φ a := by linarith
    have hφa2 : (0 : ℝ) ≤ a * Real.log (a / b) +
        (1 - a) * Real.log ((1 - a) / (1 - b)) - 2 * (a - b) ^ 2 := hφa
    linarith
  · subst heq
    simp [div_self ha0.ne', div_self (show (1 - a) ≠ 0 by linarith)]
  · obtain ⟨c, hc, hcderiv⟩ := exists_deriv_eq_slope φ hgt
      (fun x hx => ((hasDerivAt_binaryKL hb0 hb1 (lt_of_lt_of_le hb0 hx.1)
        (lt_of_le_of_lt hx.2 ha1)).continuousAt).continuousWithinAt)
      (fun x hx => ((hasDerivAt_binaryKL hb0 hb1 (lt_trans hb0 hx.1)
        (lt_trans hx.2 ha1)).differentiableAt).differentiableWithinAt)
    have hgc : 0 ≤ deriv φ c := by
      rw [hder c ⟨lt_trans hb0 hc.1, lt_trans hc.2 ha1⟩]
      have hmono := binaryKL_deriv_mono hb0 hb1 hb0 hc.1
        (lt_trans hc.2 ha1)
      rwa [hgb] at hmono
    rw [hφb] at hcderiv
    have hpos : 0 < a - b := sub_pos.mpr hgt
    have hge : (0 : ℝ) ≤ (φ a - 0) / (a - b) := by rwa [hcderiv] at hgc
    have hmul := mul_le_mul_of_nonneg_right hge hpos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    simp only [zero_mul] at hmul
    have hφa : (0 : ℝ) ≤ φ a := by linarith
    have hφa2 : (0 : ℝ) ≤ a * Real.log (a / b) +
        (1 - a) * Real.log ((1 - a) / (1 - b)) - 2 * (a - b) ^ 2 := hφa
    linarith

section SubsetSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
open Classical in
/-- Entropy of the uniform distribution on subset sums of a dissociated set
of characters: it is \(|D|\log 2\). -/
theorem entropy_uniform_subsetSums {D : Finset (AddChar G ℂ)}
    (hD : DissociatedSet D) :
    entropy (fun χ => if χ ∈ D.powerset.image (fun S => ∑ ψ ∈ S, ψ)
        then ((2 ^ D.card : ℝ))⁻¹ else 0) =
      (D.card : ℝ) * Real.log 2 := by
  have hcard : (D.powerset.image (fun S => ∑ ψ ∈ S, ψ)).card = 2 ^ D.card := by
    rw [Finset.card_image_of_injOn, Finset.card_powerset]
    intro S hS T hT hsum
    exact hD S (Finset.mem_coe.mp hS) T (Finset.mem_coe.mp hT) hsum
  have hne : (D.powerset.image (fun S => ∑ ψ ∈ S, ψ)).Nonempty := by
    refine ⟨∑ ψ ∈ (∅ : Finset (AddChar G ℂ)), ψ, ?_⟩
    simp only [Finset.mem_image, Finset.mem_powerset]
    exact ⟨∅, Finset.empty_subset D, rfl⟩
  have h := entropy_uniform (D.powerset.image (fun S => ∑ ψ ∈ S, ψ)) hne
  rw [hcard] at h
  push_cast at h
  rw [h]
  rw [Real.log_pow]

theorem relEntropy_subset_uniform {A : Finset G} (hA : A.Nonempty) :
    relEntropy (fun i => if i ∈ A then ((A.card : ℝ))⁻¹ else 0)
        (fun _ => ((Fintype.card G : ℝ))⁻¹) =
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hA0 : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  unfold relEntropy
  have hterm : ∀ i : G,
      (if i ∈ A then ((A.card : ℝ))⁻¹ else 0) *
          Real.log ((if i ∈ A then ((A.card : ℝ))⁻¹ else 0) /
            ((Fintype.card G : ℝ))⁻¹) =
        if i ∈ A then ((A.card : ℝ))⁻¹ *
          Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) else 0 := by
    intro i
    split_ifs with hi
    · congr 1
      have hdiv : ((A.card : ℝ))⁻¹ / ((Fintype.card G : ℝ))⁻¹ =
          (Fintype.card G : ℝ) / (A.card : ℝ) := by
        rw [div_inv_eq_mul, mul_comm, div_eq_mul_inv]
      rw [hdiv]
    · simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hA0, one_mul]

end SubsetSums

set_option maxHeartbeats 800000 in
omit [Fintype ι] [DecidableEq ι] in
/-- Log-sum inequality for a finite set `B`: the binary relative entropy of
the aggregated masses is at most the full relative entropy contribution. -/
theorem log_sum_le_sum (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (B : Finset ι) :
    (∑ i ∈ B, p i) * Real.log ((∑ i ∈ B, p i) / (∑ i ∈ B, q i)) ≤
      ∑ i ∈ B, p i * Real.log (p i / q i) := by
  by_cases hPB : (∑ i ∈ B, p i) = 0
  · have hp0 : ∀ i ∈ B, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hPB
    have hsum0 : (∑ i ∈ B, p i * Real.log (p i / q i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hp0 i hi]; simp
    simp [hPB, hsum0]
  · have hPpos : 0 < ∑ i ∈ B, p i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hPB)
    have hQpos : 0 < ∑ i ∈ B, q i := by
      by_contra hnot
      have hQ0 : (∑ i ∈ B, q i) = 0 :=
        le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun i _ => (hq i).le)
      have hq0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => (hq i).le)).mp hQ0
      obtain ⟨i, hiB, _⟩ :=
        (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hPpos
      exact (ne_of_gt (hq i)) (hq0 i hiB)
    have hG := relEntropy_nonneg (fun i : B => p i / (∑ j ∈ B, p j))
      (fun i : B => q i / (∑ j ∈ B, q j))
      (fun i => div_nonneg (hp i) hPpos.le)
      (fun i => div_pos (hq i) hQpos)
      (by
        have hsumcoe : (∑ i : B, p i / (∑ j ∈ B, p j)) =
            ∑ i ∈ B, p i / (∑ j ∈ B, p j) :=
          Finset.sum_coe_sort B (fun i : ι => p i / (∑ j ∈ B, p j))
        rw [hsumcoe, ← Finset.sum_div]
        exact div_self hPpos.ne')
      (by
        have hsumcoe : (∑ i : B, q i / (∑ j ∈ B, q j)) =
            ∑ i ∈ B, q i / (∑ j ∈ B, q j) :=
          Finset.sum_coe_sort B (fun i : ι => q i / (∑ j ∈ B, q j))
        rw [hsumcoe, ← Finset.sum_div]
        exact div_self hQpos.ne')
    have hterm : ∀ i ∈ B,
        (p i / (∑ j ∈ B, p j)) *
            Real.log ((p i / (∑ j ∈ B, p j)) / (q i / (∑ j ∈ B, q j))) =
          (1 / (∑ j ∈ B, p j)) *
            (p i * Real.log (p i / q i) -
              p i * Real.log ((∑ j ∈ B, p j) / (∑ j ∈ B, q j))) := by
      intro i _
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hpipos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
        have hlogeq : Real.log ((p i / (∑ j ∈ B, p j)) /
            (q i / (∑ j ∈ B, q j))) =
            Real.log (p i / q i) -
              Real.log ((∑ j ∈ B, p j) / (∑ j ∈ B, q j)) := by
          have hratio : (p i / (∑ j ∈ B, p j)) / (q i / (∑ j ∈ B, q j)) =
              (p i / q i) / ((∑ j ∈ B, p j) / (∑ j ∈ B, q j)) := by
            field_simp [hPpos.ne', hQpos.ne', hpipos.ne', (hq i).ne']
          rw [hratio, Real.log_div (div_ne_zero hpi (hq i).ne')
            (div_ne_zero hPpos.ne' hQpos.ne'),
            Real.log_div hpi (hq i).ne',
            Real.log_div hPpos.ne' hQpos.ne']
        rw [hlogeq]
        field_simp [hPpos.ne']
    unfold relEntropy at hG
    have hsumcoeG : (∑ i : B, (p i / (∑ j ∈ B, p j)) *
          Real.log ((p i / (∑ j ∈ B, p j)) / (q i / (∑ j ∈ B, q j)))) =
        ∑ i ∈ B, (p i / (∑ j ∈ B, p j)) *
          Real.log ((p i / (∑ j ∈ B, p j)) / (q i / (∑ j ∈ B, q j))) :=
      Finset.sum_coe_sort B (fun i : ι => (p i / (∑ j ∈ B, p j)) *
        Real.log ((p i / (∑ j ∈ B, p j)) / (q i / (∑ j ∈ B, q j))))
    rw [hsumcoeG] at hG
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul] at hG
    have hX : (0 : ℝ) ≤ (∑ i ∈ B, p i * Real.log (p i / q i)) -
        (∑ i ∈ B, p i) * Real.log ((∑ i ∈ B, p i) / (∑ i ∈ B, q i)) := by
      have h := mul_le_mul_of_nonneg_left hG hPpos.le
      rw [mul_zero, ← mul_assoc, mul_one_div_cancel hPpos.ne', one_mul] at h
      exact h
    linarith

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
/-- Pinsker's inequality for finite distributions:
\((\sum_i |p_i-q_i|)^2/2 \le D(p\|q)\). -/
theorem relEntropy_ge_half_sq_sum_abs_sub (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, |p i - q i|) ^ 2 / 2 ≤ relEntropy p q := by
  classical
  set A : Finset ι := Finset.univ.filter (fun i => q i ≤ p i) with hAdef
  set P : ℝ := ∑ i ∈ A, p i with hPdef
  set Q : ℝ := ∑ i ∈ A, q i with hQdef
  have hA_mem : ∀ i ∈ A, q i ≤ p i := fun i hi => (Finset.mem_filter.mp hi).2
  have hP_le1 : P ≤ 1 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := A) (t := Finset.univ)
      (Finset.subset_univ A) (fun i _ _ => hp i)
    rwa [hp1] at h
  have hQ_le1 : Q ≤ 1 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := A) (t := Finset.univ)
      (Finset.subset_univ A) (fun i _ _ => (hq i).le)
    rwa [hq1] at h
  have hPQ0 : 0 ≤ P - Q := by
    have h : (0 : ℝ) ≤ ∑ i ∈ A, (p i - q i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hA_mem i hi)
    rwa [Finset.sum_sub_distrib] at h
  have hpsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => q i ≤ p i) p
  have hqsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => q i ≤ p i) q
  have hPnot : ∑ i ∈ Finset.univ.filter (fun i => ¬q i ≤ p i), p i = 1 - P := by
    linarith [hpsplit, hp1]
  have hQnot : ∑ i ∈ Finset.univ.filter (fun i => ¬q i ≤ p i), q i = 1 - Q := by
    linarith [hqsplit, hq1]
  have hTV : (∑ i, |p i - q i|) = 2 * (P - Q) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => q i ≤ p i) (fun i => |p i - q i|)
    have hA1 : (∑ i ∈ A, |p i - q i|) = P - Q := by
      rw [Finset.sum_congr rfl (fun i hi =>
        abs_of_nonneg (sub_nonneg.mpr (hA_mem i hi))), Finset.sum_sub_distrib]
    have hA2 : (∑ i ∈ Finset.univ.filter (fun i => ¬q i ≤ p i),
        |p i - q i|) = P - Q := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i => ¬q i ≤ p i),
          |p i - q i| = q i - p i := by
        intro i hi
        have hlt : p i < q i := not_le.mp (Finset.mem_filter.mp hi).2
        rw [abs_of_nonpos (sub_nonpos.mpr hlt.le)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hQnot, hPnot]
      ring
    linarith [hsplit, hA1, hA2]
  have hlogsumA := log_sum_le_sum p q hp hq A
  have hlogsumAc := log_sum_le_sum p q hp hq
    (Finset.univ.filter (fun i => ¬q i ≤ p i))
  rw [hPnot, hQnot] at hlogsumAc
  have hDsplit : relEntropy p q =
      (∑ i ∈ A, p i * Real.log (p i / q i)) +
        ∑ i ∈ Finset.univ.filter (fun i => ¬q i ≤ p i),
          p i * Real.log (p i / q i) := by
    unfold relEntropy
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => q i ≤ p i) (fun i => p i * Real.log (p i / q i))).symm
  have hBinary : 2 * (P - Q) ^ 2 ≤
      P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
    by_cases hQ0 : Q = 0
    · have hAempty : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hqi : q i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hq i).le)).mp hQ0 i hi
        exact (ne_of_gt (hq i)) hqi
      have hP0 : P = 0 := by
        rw [hPdef, hAempty]
        simp
      simp [hP0, hQ0]
    · by_cases hQ1 : Q = 1
      · have hP1 : P = 1 := by linarith [hPQ0, hP_le1]
        simp [hQ1, hP1]
      · by_cases hP1 : P = 1
        · have hQpos : 0 < Q :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => (hq i).le) (Ne.symm hQ0)
          have hlog : 2 * (1 - Q) / (1 + Q) ≤ Real.log (1 / Q) := by
            have hpad := log_ge_padé (x := 1 / Q)
              ((le_div_iff₀ hQpos).mpr (by simpa using hQ_le1))
            have heq : 2 * (1 / Q - 1) / (1 / Q + 1) =
                2 * (1 - Q) / (1 + Q) := by
              field_simp [hQpos.ne']
            rwa [heq] at hpad
          have hge : 2 * (1 - Q) ^ 2 ≤ 2 * (1 - Q) / (1 + Q) := by
            rw [le_div_iff₀ (by linarith [hQpos] : (0 : ℝ) < 1 + Q)]
            nlinarith [sq_nonneg (1 - Q), sq_nonneg Q, hQpos.le, hQ_le1]
          rw [hP1]
          simp only [one_mul]
          have hlog' : Real.log (1 / Q) = Real.log (1 / Q) := rfl
          linarith [hlog, hge]
        · have hQpos : 0 < Q :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => (hq i).le) (Ne.symm hQ0)
          have hPpos : 0 < P := by
            by_contra hnot
            have hP0 : P = 0 :=
              le_antisymm (not_lt.mp hnot)
                (Finset.sum_nonneg fun i _ => hp i)
            have hQ0' : Q = 0 := by linarith [hPQ0, hP0]
            exact hQ0 hQ0'
          exact binaryKL_ge hQpos (lt_of_le_of_ne hQ_le1 hQ1)
            hPpos (lt_of_le_of_ne hP_le1 hP1)
  calc
    (∑ i, |p i - q i|) ^ 2 / 2 = 2 * (P - Q) ^ 2 := by
      rw [hTV]
      ring
    _ ≤ P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) :=
      hBinary
    _ ≤ relEntropy p q := by
      rw [hDsplit]
      linarith [hlogsumA, hlogsumAc]

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
/-- Data processing for relative entropy under a function `Φ`: pushing
forward both distributions along `Φ` does not increase relative entropy.
Proof by the log-sum inequality on each fiber. -/
theorem relEntropy_map_le {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : ι → κ)
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (_hp1 : ∑ i, p i = 1) (_hq1 : ∑ i, q i = 1) :
    relEntropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i)
        (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), q i) ≤
      relEntropy p q := by
  unfold relEntropy
  calc
    (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        Real.log ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) /
          (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), q i))) ≤
        ∑ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v),
          p i * Real.log (p i / q i) :=
      Finset.sum_le_sum fun v _ => log_sum_le_sum p q hp hq _
    _ = ∑ i, p i * Real.log (p i / q i) :=
      Finset.sum_fiberwise Finset.univ Φ _

omit [DecidableEq ι] in
/-- Mean form of Pinsker: if `∑ q i * z i = 0` and `‖z i‖ ≤ 1`, then
\(\|\sum_i p_i z_i\|^2/2 \le D(p\|q)\). -/
theorem sq_abs_sum_mul_le_relEntropy (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hsumz : ∑ i, (q i : ℂ) * z i = 0) :
    ‖∑ i, (p i : ℂ) * z i‖ ^ 2 / 2 ≤ relEntropy p q := by
  have heq : (∑ i, (p i : ℂ) * z i) = ∑ i, ((p i - q i : ℝ) : ℂ) * z i := by
    calc
      (∑ i, (p i : ℂ) * z i) =
          (∑ i, (p i : ℂ) * z i) - ∑ i, (q i : ℂ) * z i := by
        rw [hsumz]
        simp
      _ = ∑ i, ((p i - q i : ℝ) : ℂ) * z i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
  have h1 : ‖∑ i, (p i : ℂ) * z i‖ ≤ ∑ i, |p i - q i| := by
    calc
      ‖∑ i, (p i : ℂ) * z i‖ = ‖∑ i, ((p i - q i : ℝ) : ℂ) * z i‖ := by
        rw [heq]
      _ ≤ ∑ i, ‖((p i - q i : ℝ) : ℂ) * z i‖ := norm_sum_le _ _
      _ = ∑ i, |p i - q i| * ‖z i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i, |p i - q i| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_right (abs_nonneg _) (hz i)
  have h2 := relEntropy_ge_half_sq_sum_abs_sub p q hp hq hp1 hq1
  have hpow : ‖∑ i, (p i : ℂ) * z i‖ ^ 2 ≤ (∑ i, |p i - q i|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith [hpow, h2]

omit [DecidableEq ι] in
/-- Entropy deficit from a large mean: if `∑ i, z i = 0` and `‖z i‖ ≤ 1`,
then \(H(p) \le \log|\iota| - \|\sum_i p_i z_i\|^2/2\). -/
theorem entropy_le_log_card_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hsumz : ∑ i, z i = 0) :
    entropy p ≤
      Real.log (Fintype.card ι) - ‖∑ i, (p i : ℂ) * z i‖ ^ 2 / 2 := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set u : ι → ℝ := fun _ => ((Fintype.card ι : ℝ))⁻¹ with hudef
  have hu : ∀ i, 0 < u i := fun _ => inv_pos.mpr hN
  have hu1 : ∑ i, u i = 1 := by
    simp only [hudef, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  have hsumz' : ∑ i, (u i : ℂ) * z i = 0 := by
    calc
      (∑ i, (u i : ℂ) * z i) =
          ∑ i, (((Fintype.card ι : ℝ))⁻¹ : ℂ) * z i :=
        Finset.sum_congr rfl fun i _ => by simp only [hudef, Complex.ofReal_inv]
      _ = (((Fintype.card ι : ℝ))⁻¹ : ℂ) * ∑ i, z i := by
        rw [Finset.mul_sum]
      _ = 0 := by rw [hsumz]; simp
  have hPinsker := sq_abs_sum_mul_le_relEntropy p u hp hu hp1 hu1 z hz hsumz'
  have hD : relEntropy p u = Real.log (Fintype.card ι : ℝ) - entropy p := by
    unfold relEntropy entropy
    have hterm : ∀ i, p i * Real.log (p i / u i) =
        p i * Real.log (p i) + p i * Real.log (Fintype.card ι : ℝ) := by
      intro i
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hpipos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
        rw [Real.log_div hpi (inv_pos.mpr hN).ne', Real.log_inv]
        ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      ← Finset.sum_mul, hp1, one_mul]
    ring
  linarith [hPinsker, hD]

set_option maxHeartbeats 800000 in
/-- Conditional-mean Jensen step: for a probability mass function `p` on
`ι`, a map `Φ : ι → κ`, and `Z : ι → ℂ`,
\(\|\sum_i p_i Z_i\|^2 \le \sum_v P_v \|m_v\|^2\),
where `P_v` is the mass of the fiber `Φ⁻¹(v)` and `m_v` is the conditional
mean of `Z` on that fiber. -/
theorem sq_abs_sum_le_sum_sq_abs_condMean {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (Φ : ι → κ) (Z : ι → ℂ) :
    ‖∑ i, (p i : ℂ) * Z i‖ ^ 2 ≤
      ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
          ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2 := by
  classical
  set Pv : κ → ℝ := fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i with hPvdef
  set Sv : κ → ℂ := fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v),
    (p i : ℂ) * Z i with hSvdef
  have hPv0 : ∀ v, 0 ≤ Pv v := fun v =>
    Finset.sum_nonneg fun i _ => hp i
  have hSv0 : ∀ v, Pv v = 0 → Sv v = 0 := by
    intro v hv
    have hp0 : ∀ i ∈ Finset.univ.filter (fun i => Φ i = v), p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hv
    simp only [hSvdef]
    exact Finset.sum_eq_zero fun i hi => by rw [hp0 i hi]; simp
  have hsumS : (∑ v, Sv v) = ∑ i, (p i : ℂ) * Z i := by
    simp only [hSvdef]
    exact Finset.sum_fiberwise Finset.univ Φ _
  have hsumP : (∑ v, Pv v) = 1 := by
    have h : (∑ v, Pv v) = ∑ i, p i := by
      simp only [hPvdef]
      exact Finset.sum_fiberwise Finset.univ Φ _
    rwa [hp1] at h
  have htri : ‖∑ i, (p i : ℂ) * Z i‖ ≤ ∑ v, ‖Sv v‖ := by
    rw [← hsumS]
    exact norm_sum_le _ _
  have hCS : (∑ v, ‖Sv v‖) ^ 2 ≤ ∑ v, ‖Sv v‖ ^ 2 / Pv v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v => Real.sqrt (Pv v)) (fun v => ‖Sv v‖ / Real.sqrt (Pv v))
    have hfg : (∑ v, Real.sqrt (Pv v) * (‖Sv v‖ / Real.sqrt (Pv v))) =
        ∑ v, ‖Sv v‖ := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : Pv v = 0
      · rw [hSv0 v hv, hv]
        simp
      · have hpos : 0 < Pv v := lt_of_le_of_ne (hPv0 v) (Ne.symm hv)
        exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
    have hf2 : (∑ v, (Real.sqrt (Pv v)) ^ 2) = 1 := by
      rw [← hsumP]
      exact Finset.sum_congr rfl fun v _ => Real.sq_sqrt (hPv0 v)
    have hg2 : (∑ v, (‖Sv v‖ / Real.sqrt (Pv v)) ^ 2) =
        ∑ v, ‖Sv v‖ ^ 2 / Pv v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : Pv v = 0
      · rw [hSv0 v hv, hv]
        simp
      · rw [div_pow, Real.sq_sqrt (hPv0 v)]
    rwa [hfg, hf2, hg2, one_mul] at h
  have hRHS : (∑ v, ‖Sv v‖ ^ 2 / Pv v) =
      ∑ v, Pv v * ‖Sv v / ((Pv v : ℝ) : ℂ)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : Pv v = 0
    · rw [hSv0 v hv, hv]
      simp
    · have hpos : 0 < Pv v := lt_of_le_of_ne (hPv0 v) (Ne.symm hv)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos.le,
        div_pow]
      field_simp [hpos.ne']
  calc
    ‖∑ i, (p i : ℂ) * Z i‖ ^ 2 ≤ (∑ v, ‖Sv v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ ∑ v, ‖Sv v‖ ^ 2 / Pv v := hCS
    _ = ∑ v, Pv v * ‖Sv v / ((Pv v : ℝ) : ℂ)‖ ^ 2 := hRHS

set_option maxHeartbeats 800000 in
/-- Per-fiber conditional entropy deficit, summed over fibers: if
\(\sum_{i\in F_v} Z_i=0\) on every \(\Phi\)-fiber, then the conditional
entropy of the domain given `Φ` is at most the weighted log fiber sizes
minus half the weighted squared conditional means. -/
theorem sum_mul_entropy_cond_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (_hp1 : ∑ i, p i = 1) (Φ : ι → κ) (Z : ι → ℂ) (hZ : ∀ i, ‖Z i‖ ≤ 1)
    (hsum : ∀ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), Z i = 0) :
    (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        entropy (fun i : (Finset.univ.filter (fun i => Φ i = v)) =>
          p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j))) ≤
      ∑ v, ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
        (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
            ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2) := by
  classical
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hPv : (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) = 0
  · rw [hPv]
    simp
  · have hPpos : 0 < ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hPv)
    obtain ⟨i0, hi0, _⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp hPpos
    haveI : Nonempty (Finset.univ.filter (fun i => Φ i = v)) := ⟨⟨i0, hi0⟩⟩
    have hsumcoe : (∑ i : (Finset.univ.filter (fun i => Φ i = v)), Z i) =
        ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), Z i :=
      Finset.sum_coe_sort _ Z
    have hdef := entropy_le_log_card_sub
      (fun i : (Finset.univ.filter (fun i => Φ i = v)) =>
        p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j))
      (fun i => div_nonneg (hp i) hPpos.le)
      (by
        have hsumcoe1 : (∑ i : (Finset.univ.filter (fun i => Φ i = v)),
              p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j)) =
            ∑ i ∈ Finset.univ.filter (fun i => Φ i = v),
              p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j) :=
          Finset.sum_coe_sort _
            (fun i : ι => p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j))
        rw [hsumcoe1, ← Finset.sum_div]
        exact div_self hPpos.ne')
      (fun i : (Finset.univ.filter (fun i => Φ i = v)) => Z i)
      (fun i => hZ i)
      (by rw [hsumcoe]; exact hsum v)
    rw [Fintype.card_coe] at hdef
    have hm : (∑ i : (Finset.univ.filter (fun i => Φ i = v)),
          ((p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j) : ℝ) : ℂ) *
            Z i) =
        (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
          ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ) := by
      have hsumcoe2 : (∑ i : (Finset.univ.filter (fun i => Φ i = v)),
            ((p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j) : ℝ) : ℂ) *
              Z i) =
          ∑ i ∈ Finset.univ.filter (fun i => Φ i = v),
            ((p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j) : ℝ) : ℂ) *
              Z i :=
        Finset.sum_coe_sort _
          (fun i : ι => ((p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j) : ℝ) : ℂ) *
            Z i)
      rw [hsumcoe2, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [div_mul_eq_mul_div]
    rw [hm] at hdef
    have hmul := mul_le_mul_of_nonneg_left hdef hPpos.le
    calc
      (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          entropy (fun i : (Finset.univ.filter (fun i => Φ i = v)) =>
            p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j)) ≤
          (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            (Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
              ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
                ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2 / 2) :=
        hmul
      _ = (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
          (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * Z i) /
              ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2 := by
        ring

set_option maxHeartbeats 1200000 in
/-- One-step entropy chain rule: for a probability mass function `p` on
`ι` and maps `Φ : ι → κ`, `Z : ι → τ` between finite types, the entropy of
the joint pushforward equals the entropy of the `Φ`-pushforward plus the
expected conditional entropy of `Z` given `Φ`. -/
theorem entropy_prod_eq_add_entropy_cond {ι κ τ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (_hp1 : ∑ i, p i = 1)
    (Φ : ι → κ) (Z : ι → τ) :
    entropy (fun q : κ × τ =>
        ∑ i ∈ Finset.univ.filter (fun i => Φ i = q.1 ∧ Z i = q.2), p i) =
      entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) +
        ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          entropy (fun z =>
            (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ Z i = z), p i) /
              (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i)) := by
  classical
  set Pv : κ → ℝ := fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i with hPvdef
  set Pvz : κ → τ → ℝ := fun v z =>
    ∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ Z i = z), p i with hPvzdef
  have hPv0 : ∀ v, 0 ≤ Pv v := fun v =>
    Finset.sum_nonneg fun i _ => hp i
  have hPvz_le : ∀ v z, Pvz v z ≤ Pv v := by
    intro v z
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hp i)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hsum_pvz : ∀ v, (∑ z, Pvz v z) = Pv v := by
    intro v
    have h1 : (∑ z, Pvz v z) =
        ∑ z, ∑ i ∈ (Finset.univ.filter (fun i => Φ i = v)).filter
          (fun i => Z i = z), p i := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hPvzdef, Finset.filter_filter]
    rw [h1]
    exact Finset.sum_fiberwise _ _ _
  have hper : ∀ v, (∑ z, -(Pvz v z * Real.log (Pvz v z))) =
      -(Pv v * Real.log (Pv v)) +
        Pv v * entropy (fun z => Pvz v z / Pv v) := by
    intro v
    by_cases hPv : Pv v = 0
    · have hvz : ∀ z, Pvz v z = 0 := fun z =>
        le_antisymm (by rw [← hPv]; exact hPvz_le v z)
          (Finset.sum_nonneg fun i _ => hp i)
      simp [hPv, hvz, entropy]
    · have hPpos : 0 < Pv v := lt_of_le_of_ne (hPv0 v) (Ne.symm hPv)
      have hterm : ∀ z, -(Pvz v z * Real.log (Pvz v z)) =
          Pvz v z * (-Real.log (Pvz v z / Pv v)) - Pvz v z * Real.log (Pv v) := by
        intro z
        by_cases hz : Pvz v z = 0
        · simp [hz]
        · have hzpos : 0 < Pvz v z :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hz)
          rw [Real.log_div hz hPpos.ne']
          ring
      calc
        (∑ z, -(Pvz v z * Real.log (Pvz v z))) =
            ∑ z, (Pvz v z * (-Real.log (Pvz v z / Pv v)) -
              Pvz v z * Real.log (Pv v)) :=
          Finset.sum_congr rfl fun z _ => hterm z
        _ = (∑ z, Pvz v z * (-Real.log (Pvz v z / Pv v))) -
              (∑ z, Pvz v z * Real.log (Pv v)) := by
          rw [Finset.sum_sub_distrib]
        _ = Pv v * entropy (fun z => Pvz v z / Pv v) -
              Pv v * Real.log (Pv v) := by
          congr 1
          · unfold entropy
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            field_simp [hPpos.ne']
          · rw [← Finset.sum_mul, hsum_pvz v]
        _ = -(Pv v * Real.log (Pv v)) +
              Pv v * entropy (fun z => Pvz v z / Pv v) := by ring
  calc
    entropy (fun q : κ × τ =>
        ∑ i ∈ Finset.univ.filter (fun i => Φ i = q.1 ∧ Z i = q.2), p i) =
        -∑ v, ∑ z, Pvz v z * Real.log (Pvz v z) := by
      unfold entropy
      rw [Fintype.sum_prod_type]
    _ = ∑ v, (-(Pv v * Real.log (Pv v)) +
          Pv v * entropy (fun z => Pvz v z / Pv v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact hper v
    _ = entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) +
          ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            entropy (fun z =>
              (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ Z i = z), p i) /
                (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i)) := by
      unfold entropy
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]

set_option maxHeartbeats 800000 in
omit [DecidableEq ι] in
/-- Entropy does not increase under pushforward by a function: grouping
the atoms by their images can only merge mass. -/
theorem entropy_map_le {κ : Type*} [Fintype κ] [DecidableEq κ] (Φ : ι → κ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) ≤
      entropy p := by
  classical
  have hfiber : ∀ v : κ,
      (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i * Real.log (p i)) ≤
        (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) := by
    intro v
    set B : Finset ι := Finset.univ.filter (fun i => Φ i = v) with hBdef
    set P : ℝ := ∑ i ∈ B, p i with hPdef
    by_cases hP : P = 0
    · have hp0 : ∀ i ∈ B, p i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hP
      have hsum0 : (∑ i ∈ B, p i * Real.log (p i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hp0 i hi]; simp
      rw [hsum0, hP]
      simp
    · have hPpos : 0 < P :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hP)
      have hterm : ∀ i ∈ B, p i * Real.log (p i) ≤ p i * Real.log P := by
        intro i hi
        by_cases hpi : p i = 0
        · simp [hpi]
        · have hpipos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
          have hle : p i ≤ P :=
            Finset.single_le_sum (fun j _ => hp j) hi
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log hpipos hle) (hp i)
      calc
        (∑ i ∈ B, p i * Real.log (p i)) ≤ ∑ i ∈ B, p i * Real.log P :=
          Finset.sum_le_sum hterm
        _ = P * Real.log P := by
          rw [← Finset.sum_mul]
  have hsum : (∑ i, p i * Real.log (p i)) ≤
      ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) := by
    calc
      (∑ i, p i * Real.log (p i)) =
          ∑ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v),
            p i * Real.log (p i) :=
        (Finset.sum_fiberwise Finset.univ Φ _).symm
      _ ≤ ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) :=
        Finset.sum_le_sum fun v _ => hfiber v
  unfold entropy
  linarith [hsum]

set_option maxHeartbeats 800000 in
omit [DecidableEq ι] in
/-- Conditional entropy of a function of a finitely supported distribution
does not exceed the entropy of the distribution conditioned on a set `B`:
pushing the normalized restriction to `B` forward along `Z` only merges
mass. -/
theorem entropy_cond_map_le {τ : Type*} [Fintype τ] [DecidableEq τ]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (B : Finset ι) (Z : ι → τ)
    (hB : 0 < ∑ i ∈ B, p i) :
    entropy (fun z => (∑ i ∈ B.filter (fun i => Z i = z), p i) /
        (∑ i ∈ B, p i)) ≤
      entropy (fun i : B => p i / (∑ j ∈ B, p j)) := by
  classical
  set P : ℝ := ∑ i ∈ B, p i with hPdef
  set q : ι → ℝ := fun i => if i ∈ B then p i / P else 0 with hqdef
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    by_cases hi : i ∈ B <;> simp [hqdef, hi, div_nonneg (hp i) hB.le]
  have hmap := entropy_map_le Z q hq
  have hpush : (fun z => ∑ i ∈ Finset.univ.filter (fun i => Z i = z), q i) =
      fun z => (∑ i ∈ B.filter (fun i => Z i = z), p i) / P := by
    funext z
    have hfilter : (Finset.univ.filter (fun i => Z i = z)).filter
          (fun i => i ∈ B) =
        B.filter (fun i => Z i = z) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    calc
      (∑ i ∈ Finset.univ.filter (fun i => Z i = z), q i) =
          ∑ i ∈ Finset.univ.filter (fun i => Z i = z),
            if i ∈ B then p i / P else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ B <;> simp [hqdef, hi]
      _ = ∑ i ∈ (Finset.univ.filter (fun i => Z i = z)).filter
            (fun i => i ∈ B), p i / P := (Finset.sum_filter _ _).symm
      _ = (∑ i ∈ B.filter (fun i => Z i = z), p i) / P := by
        rw [hfilter, Finset.sum_div]
  have hentq : entropy q =
      entropy (fun i : B => p i / (∑ j ∈ B, p j)) := by
    unfold entropy
    have hsum : (∑ i, q i * Real.log (q i)) =
        ∑ i ∈ B, (p i / P) * Real.log (p i / P) := by
      have hterm : ∀ i : ι, q i * Real.log (q i) =
          if i ∈ B then (p i / P) * Real.log (p i / P) else 0 := by
        intro i
        by_cases hi : i ∈ B <;> simp [hqdef, hi]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [hsum, Finset.sum_coe_sort B
      (fun i : ι => (p i / P) * Real.log (p i / P))]
  rwa [hpush, hentq] at hmap

set_option maxHeartbeats 1200000 in
omit [DecidableEq ι] in
/-- One-step conditional-entropy deficit for a function `W`: the expected
entropy of `W` given `Φ` is bounded by the weighted log fiber sizes minus
half the weighted squared conditional means of a test function `U` that
sums to zero on every fiber. -/
theorem sum_mul_entropy_condZ_le {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (Φ : ι → κ) (W : ι → τ) (U : ι → ℂ)
    (hU : ∀ i, ‖U i‖ ≤ 1)
    (hsum : ∀ v, ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), U i = 0) :
    (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        entropy (fun z =>
          (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ W i = z), p i) /
            (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i))) ≤
      ∑ v, ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          Real.log ((Finset.univ.filter (fun i => Φ i = v)).card) -
        (1 / 2) * (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          ‖(∑ i ∈ Finset.univ.filter (fun i => Φ i = v), (p i : ℂ) * U i) /
            ((∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i : ℝ) : ℂ)‖ ^ 2) := by
  classical
  have hstep : (∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        entropy (fun z =>
          (∑ i ∈ Finset.univ.filter (fun i => Φ i = v ∧ W i = z), p i) /
            (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i))) ≤
      ∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
        entropy (fun i : (Finset.univ.filter (fun i => Φ i = v)) =>
          p i / (∑ j ∈ Finset.univ.filter (fun i => Φ i = v), p j)) := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hPv : (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) = 0
    · rw [hPv]
      simp
    · have hPpos : 0 < ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp i) (Ne.symm hPv)
      have hcond := entropy_cond_map_le p hp
        (Finset.univ.filter (fun i => Φ i = v)) W hPpos
      have hfun : (fun z => (∑ i ∈ (Finset.univ.filter
              (fun i => Φ i = v)).filter (fun i => W i = z), p i) /
            (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i)) =
          fun z => (∑ i ∈ Finset.univ.filter
            (fun i => Φ i = v ∧ W i = z), p i) /
            (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) := by
        funext z
        have hz : (Finset.univ.filter (fun i => Φ i = v)).filter
              (fun i => W i = z) =
            Finset.univ.filter (fun i => Φ i = v ∧ W i = z) := by
          simp only [Finset.filter_filter]
        rw [hz]
      rw [hfun] at hcond
      exact mul_le_mul_of_nonneg_left hcond hPpos.le
  exact hstep.trans (sum_mul_entropy_cond_le p hp hp1 Φ U hU hsum)

set_option maxHeartbeats 800000 in
omit [DecidableEq ι] in
/-- Entropy of a pushforward is unchanged after composing with an
injective relabelling of the values: the masses are merely reindexed,
with zeros elsewhere. -/
theorem entropy_map_comp_injective {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] (Φ : ι → κ) (e : κ → τ)
    (he : Function.Injective e) (p : ι → ℝ) (_hp : ∀ i, 0 ≤ p i) :
    entropy (fun t => ∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i) =
      entropy (fun v => ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) := by
  classical
  have hBeq : ∀ v : κ,
      (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = e v), p i) =
        ∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i := by
    intro v
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he.eq_iff]
  have hzero : ∀ t ∈ Finset.univ, t ∉ Finset.univ.image e →
      ((∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i)) = 0 := by
    intro t _ ht
    have hempty : Finset.univ.filter (fun i => e (Φ i) = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hEq
      exact ht (Finset.mem_image.mpr ⟨Φ i, Finset.mem_univ (Φ i), hEq⟩)
    simp [hempty]
  unfold entropy
  calc
    (-∑ t, (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i)) =
        -∑ t ∈ Finset.univ.image e,
          (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = t), p i) := by
      congr 1
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun t htuniv htimage => hzero t htuniv htimage)).symm
    _ = -∑ v, (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = e v), p i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => e (Φ i) = e v), p i) := by
      congr 1
      rw [Finset.sum_image (fun x _ y _ hxy => he hxy)]
    _ = -∑ v, (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => Φ i = v), p i) := by
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hBeq v]

omit [DecidableEq ι] in
/-- Entropy of a mass function supported on a finset `s` equals the entropy
of its restriction to the subtype `s`. -/
theorem entropy_eq_entropy_of_support_subset (q : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∉ s, q i = 0) :
    entropy q = entropy (fun i : s => q i) := by
  unfold entropy
  congr 1
  calc
    (∑ i, q i * Real.log (q i)) = ∑ i ∈ s, q i * Real.log (q i) := by
      refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
      intro i _ his
      rw [hs i his]
      simp
    _ = ∑ i : s, q i * Real.log (q i) :=
      (Finset.sum_coe_sort s (fun i => q i * Real.log (q i))).symm

omit [DecidableEq ι] in
/-- Entropy of a probability mass function is nonnegative. -/
theorem entropy_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ entropy p := by
  unfold entropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have hle1 : p i ≤ 1 := by
    calc
      p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      _ = 1 := hp1
  exact mul_nonpos_of_nonneg_of_nonpos (hp i)
    (Real.log_nonpos (hp i) hle1)

omit [DecidableEq ι] in
/-- Relative entropy to the uniform distribution is log-cardinality minus
entropy. -/
theorem relEntropy_uniform_eq_log_card_sub_entropy {ι : Type*} [Fintype ι]
    [Nonempty ι] (p : ι → ℝ) (_hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    relEntropy p (fun _ => ((Fintype.card ι : ℝ))⁻¹) =
      Real.log (Fintype.card ι : ℝ) - entropy p := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold relEntropy entropy
  have hterm : ∀ i : ι, p i * Real.log (p i / ((Fintype.card ι : ℝ))⁻¹) =
      p i * Real.log (p i) + p i * Real.log (Fintype.card ι : ℝ) := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi]
    · rw [Real.log_div hpi (inv_pos.mpr hN).ne', Real.log_inv]
      ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp1, one_mul]
  ring

omit [DecidableEq ι] in
/-- Bessel inequality for a probability distribution `q` on a finite type
with values `z i` on the unit circle summing to zero: the collision
probability `∑ q_i²` is at least `(1 + |mean|²) / card`. -/
theorem sum_sq_ge_one_add_sq_div_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → ℝ) (_hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hsumz : ∑ i, z i = 0)
    (c : ℂ) (hc : ‖c‖ = 1) :
    (1 + ‖∑ i, (q i : ℂ) * (starRingEnd ℂ) (z i)‖ ^ 2) /
        (Fintype.card ι : ℝ) ≤
      ∑ i, (q i) ^ 2 := by
  classical
  set r : ℝ := (Fintype.card ι : ℝ) with hrdef
  have hrpos : 0 < r := by
    rw [hrdef]
    exact_mod_cast Fintype.card_pos
  set e1 : ι → ℂ := fun i => (starRingEnd ℂ) (z i) / (starRingEnd ℂ) c with he1def
  have he1norm : ∀ i, ‖e1 i‖ = 1 := by
    intro i
    simp [he1def, hz i, hc]
  have hsum_e1 : (∑ i, e1 i) = 0 := by
    have h1 : (∑ i, (starRingEnd ℂ) (z i)) = 0 := by
      rw [← map_sum, hsumz]
      simp
    calc
      (∑ i, e1 i) = (∑ i, (starRingEnd ℂ) (z i)) / (starRingEnd ℂ) c := by
        rw [Finset.sum_div]
      _ = 0 := by rw [h1]; simp
  set μ : ℂ := ∑ i, (q i : ℂ) * e1 i with hμdef
  have hμnorm : ‖μ‖ = ‖∑ i, (q i : ℂ) * (starRingEnd ℂ) (z i)‖ := by
    have h1 : μ = (∑ i, (q i : ℂ) * (starRingEnd ℂ) (z i)) /
        (starRingEnd ℂ) c := by
      rw [hμdef, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he1def, mul_div_assoc]
    rw [h1, norm_div, Complex.norm_conj, hc, div_one]
  set α : ℂ := ((r⁻¹ : ℝ) : ℂ) with hαdef
  set β : ℂ := (starRingEnd ℂ) μ / (r : ℂ) with hβdef
  have hexpand : ∀ i : ι, ‖(q i : ℂ) - α - β * e1 i‖ ^ 2 =
      (q i) ^ 2 + ‖α + β * e1 i‖ ^ 2 -
        2 * ((q i : ℂ) * (α + β * e1 i)).re := by
    intro i
    have h1 : ‖(q i : ℂ) - α - β * e1 i‖ ^ 2 =
        ‖(q i : ℂ)‖ ^ 2 + ‖α + β * e1 i‖ ^ 2 -
          2 * (inner ℂ ((q i : ℂ)) (α + β * e1 i)).re := by
      have h := norm_sub_sq (𝕜 := ℂ) ((q i : ℂ)) (α + β * e1 i)
      rw [sub_sub, h, show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl]
      ring
    have h2 : (inner ℂ ((q i : ℂ)) (α + β * e1 i)).re =
        ((q i : ℂ) * (α + β * e1 i)).re := by
      rw [RCLike.inner_apply']
      simp
    have h3 : ‖(q i : ℂ)‖ ^ 2 = (q i) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, h2, h3]
  have hnormβ : ‖β‖ ^ 2 = ‖μ‖ ^ 2 / r ^ 2 := by
    rw [hβdef, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hrpos.le, div_pow]
  have hsum_norm_add : (∑ i, ‖α + β * e1 i‖ ^ 2) = (1 + ‖μ‖ ^ 2) / r := by
    have hterm : ∀ i : ι, ‖α + β * e1 i‖ ^ 2 =
        ‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * (α * (β * e1 i)).re := by
      intro i
      have h := norm_add_sq (𝕜 := ℂ) α (β * e1 i)
      have hinner : RCLike.re (inner ℂ α (β * e1 i)) = (α * (β * e1 i)).re := by
        rw [RCLike.inner_apply']
        simp [hαdef]
      have hnormprod : ‖β * e1 i‖ ^ 2 = ‖β‖ ^ 2 := by
        rw [norm_mul, he1norm i, mul_one]
      rw [hinner, hnormprod] at h
      exact h.trans (by ring)
    have hαnorm : ‖α‖ ^ 2 = (r⁻¹) ^ 2 := by
      rw [hαdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hrpos.le)]
    calc
      (∑ i, ‖α + β * e1 i‖ ^ 2) =
          ∑ i, (‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * (α * (β * e1 i)).re) :=
        Finset.sum_congr rfl fun i _ => hterm i
      _ = (Fintype.card ι : ℝ) * (‖α‖ ^ 2 + ‖β‖ ^ 2) +
            2 * (α * (β * (∑ i, e1 i))).re := by
        have hcross : (∑ i, 2 * (α * (β * e1 i)).re) = 0 := by
          have h1 : (∑ i, 2 * (α * (β * e1 i)).re) =
              2 * (α * (β * (∑ i, e1 i))).re := by
            rw [← Finset.mul_sum, ← Complex.re_sum]
            congr 1
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [h1, hsum_e1]
          simp
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcross, hsum_e1]
        simp
      _ = (1 + ‖μ‖ ^ 2) / r := by
        rw [hsum_e1, hαnorm, hnormβ]
        simp [hrdef]
        field_simp [hrpos.ne']
  have hsum_cross : (∑ i, ((q i : ℂ) * (α + β * e1 i)).re) =
      (1 + ‖μ‖ ^ 2) / r := by
    have hsum_c : (∑ i, (q i : ℂ) * (α + β * e1 i)) = α + ‖μ‖ ^ 2 / (r : ℂ) := by
      have h1 : (∑ i, (q i : ℂ) * (α + β * e1 i)) =
          α * (∑ i, (q i : ℂ)) + β * μ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h2 : (∑ i, (q i : ℂ)) = 1 := by
        have h := congrArg (fun t : ℝ => (t : ℂ)) hq1
        simp only [Complex.ofReal_one] at h
        rwa [Complex.ofReal_sum] at h
      have h3 : β * μ = ((‖μ‖ ^ 2 / r : ℝ) : ℂ) := by
        rw [hβdef]
        have h4 : (starRingEnd ℂ) μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul']
          simp
        calc
          (starRingEnd ℂ) μ / (r : ℂ) * μ =
              ((starRingEnd ℂ) μ * μ) / (r : ℂ) := by ring
          _ = ((‖μ‖ ^ 2 : ℝ) : ℂ) / (r : ℂ) := by rw [h4]
          _ = ((‖μ‖ ^ 2 / r : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, h3, hαdef]
      push_cast
      ring
    calc
      (∑ i, ((q i : ℂ) * (α + β * e1 i)).re) =
          (∑ i, (q i : ℂ) * (α + β * e1 i)).re := by
        rw [Complex.re_sum]
      _ = (1 + ‖μ‖ ^ 2) / r := by
        have hrneC : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
        have hcast : α + (‖μ‖ : ℂ) ^ 2 / (r : ℂ) =
            (((1 + ‖μ‖ ^ 2) / r : ℝ) : ℂ) := by
          rw [hαdef]
          push_cast
          field_simp [hrneC]
        rw [hsum_c, hcast, Complex.ofReal_re]
  have htotal : (∑ i, ‖(q i : ℂ) - α - β * e1 i‖ ^ 2) =
      (∑ i, (q i) ^ 2) - (1 + ‖μ‖ ^ 2) / r := by
    calc
      (∑ i, ‖(q i : ℂ) - α - β * e1 i‖ ^ 2) =
          ∑ i, ((q i) ^ 2 + ‖α + β * e1 i‖ ^ 2 -
            2 * ((q i : ℂ) * (α + β * e1 i)).re) :=
        Finset.sum_congr rfl fun i _ => hexpand i
      _ = (∑ i, (q i) ^ 2) + (∑ i, ‖α + β * e1 i‖ ^ 2) -
            2 * (∑ i, ((q i : ℂ) * (α + β * e1 i)).re) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i, (q i) ^ 2) - (1 + ‖μ‖ ^ 2) / r := by
        rw [hsum_norm_add, hsum_cross]
        ring
  have hnonneg : 0 ≤ ∑ i, ‖(q i : ℂ) - α - β * e1 i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [htotal] at hnonneg
  have hge : (1 + ‖μ‖ ^ 2) / r ≤ ∑ i, (q i) ^ 2 := by linarith [hnonneg]
  rwa [hμnorm] at hge

end Erdos787Analytic
