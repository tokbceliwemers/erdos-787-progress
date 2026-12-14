import Erdos787Analytic.SamplerAverage
import Erdos787Analytic.SamplerTupleCounting
import Erdos787Analytic.BohrWeight
import Erdos787Analytic.FourierSmoothing
import Erdos787Analytic.A5DefectInterface
import Erdos787Analytic.SandersAssembly

/-!
# Sampler assembly: good tuples and the ratio set `T`

Instantiation of the proved sampler pieces with the audit's data
(`paper/luna_1_13_integrated_audit_2026-12-05.md`, §1): samples
`a ∈ D` uniform, `f_a(x)` the empirical frequency of `Q` at `x`,
`E_a(x) = (|f_a(x) - f(x)| - u f(x))₊`.  The pointwise moment bound
(5) comes from `empirical_moment_le`; averaging over `B#` and the
Markov step give at least half of the tuple weight good
(`half_good_avg_pow`); restricting to tuples supported in `D^m`
(all coordinates in `D`, where the product weight is constant)
gives `|Good| ≥ (1/2)|D|^m`; the tuple pigeonhole
`exists_shift_tuple_ratio_ge` then yields a translate tuple `b`
and a set `T ⊆ B0` with `|T|/|B0| ≥ (1/2)(|D|/|D+B0|)^m` such that
every `b - (s,…,s)`, `s ∈ T`, is good.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The mean frequency `f(x)`: average over `a ∈ D` of `1_Q(x + a)`. -/
noncomputable def samplerF (D Q : Finset G) (x : G) : ℝ :=
  ∑ a, probDensity D a * (if x + a ∈ Q then (1 : ℝ) else 0)

/-- The empirical deviation excess `E_a(x)` for a tuple `a`. -/
noncomputable def samplerE (m : ℕ) (u : ℝ) (D Q : Finset G)
    (a : Fin m → G) (x : G) : ℝ :=
  max (|(∑ j, (if x + a j ∈ Q then (1 : ℝ) else 0)) / (m : ℝ) -
    samplerF D Q x| - u * samplerF D Q x) 0

theorem samplerE_nonneg (m : ℕ) (u : ℝ) (D Q : Finset G) (a : Fin m → G)
    (x : G) : 0 ≤ samplerE m u D Q a x := le_max_right _ _

/-- Pointwise moment bound (5) for the sampler error, from
`empirical_moment_le`. -/
theorem sampler_pointwise_moment {D Q : Finset G} (hD : D.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) (x : G) :
    (∑ a : Fin m → G, productWeight (fun _ : Fin m => probDensity D) a *
      (samplerE m u D Q a x) ^ p) ≤ (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p := by
  have h := empirical_moment_le (probDensity D) (probDensity_nonneg D)
    (sum_probDensity hD)
    (fun a => if x + a ∈ Q then (1 : ℝ) else 0)
    (fun a => by split_ifs <;> norm_num)
    (fun a => by split_ifs <;> norm_num)
    (f := samplerF D Q x) rfl hm hu0 hu1 hp
  exact h

/-- Total mass of the constant product weight. -/
theorem sum_productWeight_probDensity {D : Finset G} (hD : D.Nonempty)
    (m : ℕ) :
    (∑ a : Fin m → G, productWeight (fun _ : Fin m => probDensity D) a) = 1 := by
  have h1 : ∀ w : G → ℝ, (∑ a : Fin m → G,
        productWeight (fun _ : Fin m => w) a) = (∑ a, w a) ^ m := by
    intro w
    calc (∑ a : Fin m → G, productWeight (fun _ : Fin m => w) a)
        = ∑ a ∈ Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset G)),
            ∏ i, w (a i) := by simp [productWeight]
      _ = ∏ _i : Fin m, ∑ a, w a := (Finset.prod_univ_sum _ _).symm
      _ = (∑ a, w a) ^ m := by simp [Finset.prod_const]
  rw [h1, sum_probDensity hD, one_pow]

theorem productWeight_probDensity_nonneg {D : Finset G} (m : ℕ) :
    ∀ a : Fin m → G,
      0 ≤ productWeight (fun _ : Fin m => probDensity D) a :=
  fun a => Finset.prod_nonneg fun i _ => probDensity_nonneg D (a i)

/-- Good tuples and the ratio set `T` (audit (6)–(7)): with
`2(120p/(mu))^p ≤ ζ^p`, some translate tuple `b` has a set
`T ⊆ B0` of shifts landing back in the good tuples, of relative
size at least `(1/2)(|D|/|D+B0|)^m`. -/
theorem exists_good_shift_set {D Q B0 Bsharp : Finset G}
    (hD : D.Nonempty) (hB0 : B0.Nonempty) (hBsharp : Bsharp.Nonempty)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) {ζ : ℝ} (hζ : 0 < ζ)
    (hKζ : 2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p) :
    ∃ b : Fin m → G, ∃ T ⊆ B0,
      (1 / 2) * (((D.card : ℝ)) /
        (((D ×ˢ B0).image (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ) ∧
      ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤
        ζ ^ p ∧ (∀ j, b j - s ∈ D) := by
  classical
  -- The good-tuple finset: supported in `D^m` and averaged error small.
  set Good : Finset (Fin m → G) := Finset.univ.filter
    (fun a => (∀ j, a j ∈ D) ∧
      ((Bsharp.card : ℝ))⁻¹ * ∑ x ∈ Bsharp, (samplerE m u D Q a x) ^ p ≤
        ζ ^ p) with hGooddef
  have hmass : (1 : ℝ) / 2 ≤
      ∑ a ∈ Good, productWeight (fun _ : Fin m => probDensity D) a := by
    have hhalf := half_good_avg_pow hBsharp
      (wT := productWeight (fun _ : Fin m => probDensity D))
      (productWeight_probDensity_nonneg m)
      (sum_productWeight_probDensity hD m)
      (E := samplerE m u D Q) (fun a x => samplerE_nonneg m u D Q a x) p
      (K := 120 * (p : ℝ) / ((m : ℝ) * u)) (ζ := ζ)
      (by positivity) hζ
      (fun x _ => sampler_pointwise_moment hD hm hu0 hu1 hp x) hKζ
    have hsub : Good ⊆ Finset.univ.filter
        (fun a => ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q a x) ^ p ≤ ζ ^ p) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
        (Finset.mem_filter.mp ha).2.2⟩
    have hsum_eq : (∑ a ∈ Good,
          productWeight (fun _ : Fin m => probDensity D) a) =
        ∑ a ∈ Finset.univ.filter
          (fun a => ((Bsharp.card : ℝ))⁻¹ *
            ∑ x ∈ Bsharp, (samplerE m u D Q a x) ^ p ≤ ζ ^ p),
          productWeight (fun _ : Fin m => probDensity D) a := by
      refine Finset.sum_subset hsub (fun a haGoodAll haGood => ?_)
      have havg : ((Bsharp.card : ℝ))⁻¹ *
          ∑ x ∈ Bsharp, (samplerE m u D Q a x) ^ p ≤ ζ ^ p :=
        (Finset.mem_filter.mp haGoodAll).2
      have hex : ∃ j, a j ∉ D := by
        by_contra hc
        push_neg at hc
        exact haGood (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hc, havg⟩)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (probDensity_of_notMem hj)
    rw [hsum_eq]
    exact hhalf
  have hDcardpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hD
  have hGoodcard : (1 : ℝ) / 2 * ((D.card : ℝ)) ^ m ≤ (Good.card : ℝ) := by
    have hpw : ∀ a ∈ Good,
        productWeight (fun _ : Fin m => probDensity D) a =
          (((D.card : ℝ))⁻¹) ^ m := by
      intro a ha
      have hall : ∀ j, a j ∈ D := (Finset.mem_filter.mp ha).2.1
      unfold productWeight
      rw [Finset.prod_congr rfl (fun j _ => probDensity_of_mem (hall j))]
      simp [Finset.prod_const]
    have hsumGood : (∑ a ∈ Good,
          productWeight (fun _ : Fin m => probDensity D) a) =
        (Good.card : ℝ) * (((D.card : ℝ))⁻¹) ^ m := by
      rw [Finset.sum_congr rfl hpw, Finset.sum_const, nsmul_eq_mul]
    rw [hsumGood] at hmass
    rw [inv_pow] at hmass
    exact (le_mul_inv_iff₀ (pow_pos hDcardpos m)).mp hmass
  have hGoodne : Good.Nonempty := by
    have hpos : (0 : ℝ) < (Good.card : ℝ) :=
      lt_of_lt_of_le (by positivity) hGoodcard
    have hpos' : 0 < Good.card := by exact_mod_cast hpos
    exact Finset.card_pos.mp hpos'
  set DB0 : Finset G := (D ×ˢ B0).image (fun q => q.1 + q.2) with hDB0def
  have hDB0ne : DB0.Nonempty := (hD.product hB0).image _
  have hDB0cardpos : (0 : ℝ) < (DB0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hDB0ne
  have hIm : (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) ≤
      ((DB0.card : ℝ)) ^ m := by
    have hsub : (Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2) ⊆
        Fintype.piFinset (fun _ : Fin m => DB0) := by
      intro b hb
      obtain ⟨⟨a, s⟩, hp, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ha, hs⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset]
      intro j
      have haj : a j ∈ D := (Finset.mem_filter.mp ha).2.1 j
      exact Finset.mem_image.mpr ⟨(a j, s),
        Finset.mem_product.mpr ⟨haj, hs⟩, rfl⟩
    have hcard := Finset.card_le_card hsub
    have hcardpi : (Fintype.piFinset (fun _ : Fin m => DB0)).card =
        DB0.card ^ m := by
      rw [Fintype.card_piFinset]
      simp [Finset.prod_const]
    have hcardR : (((Good ×ˢ B0).image (fun p => fun j => p.1 j + p.2)).card : ℝ) ≤
        ((Fintype.piFinset (fun _ : Fin m => DB0)).card : ℝ) := by
      exact_mod_cast hcard
    rw [hcardpi] at hcardR
    push_cast at hcardR
    exact hcardR
  obtain ⟨b, _hb, hT⟩ := exists_shift_tuple_ratio_ge hB0 hGoodne
    (pow_pos hDB0cardpos m) hIm hGoodcard
  refine ⟨b, B0.filter (fun s => (fun j => b j - s) ∈ Good),
    Finset.filter_subset _ _, ?_, ?_⟩
  · have heq : (1 / 2) * (((D.card : ℝ)) / (DB0.card : ℝ)) ^ m =
        ((1 / 2) * ((D.card : ℝ)) ^ m) / ((DB0.card : ℝ)) ^ m := by
      rw [div_pow, mul_div_assoc]
    rw [heq]
    exact hT
  · intro s hs
    have haGood : (fun j => b j - s) ∈ Good := (Finset.mem_filter.mp hs).2
    exact ⟨(Finset.mem_filter.mp haGood).2.2, (Finset.mem_filter.mp haGood).2.1⟩

/-- Empirical frequency of a tuple at a point. -/
noncomputable def samplerEmp (m : ℕ) (Q : Finset G) (a : Fin m → G) (x : G) : ℝ :=
  (∑ j, (if x + a j ∈ Q then (1 : ℝ) else 0)) / (m : ℝ)

theorem samplerEmp_shift {m : ℕ} {Q : Finset G} {b : Fin m → G}
    {s s0 x : G} :
    samplerEmp m Q (fun j => b j - s) (x + (s - s0)) =
      samplerEmp m Q (fun j => b j - s0) x := by
  unfold samplerEmp
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show x + (s - s0) + (b j - s) = x + (b j - s0) by abel]

/-- The empirical frequency deviates from the mean by at most the
error excess plus `u` times the mean. -/
theorem abs_samplerEmp_sub_samplerF_le {m : ℕ} {u : ℝ} {D Q : Finset G}
    {a : Fin m → G} {x : G} :
    |samplerEmp m Q a x - samplerF D Q x| ≤
      u * samplerF D Q x + samplerE m u D Q a x :=
  abs_sub_le_add_max_sub

/-- Pointwise shift inequality (8) for the sampler mean. -/
theorem samplerF_shift_le {m : ℕ} {u : ℝ} (hu : u < 1) {D Q : Finset G}
    {b : Fin m → G} {s s0 x : G} :
    samplerF D Q (x + (s - s0)) ≤
      ((1 + u) / (1 - u)) * samplerF D Q x +
        (samplerE m u D Q (fun j => b j - s0) x +
          samplerE m u D Q (fun j => b j - s) (x + (s - s0))) / (1 - u) := by
  refine shift_le_of_abs_le hu (abs_samplerEmp_sub_samplerF_le) ?_
  have h := abs_samplerEmp_sub_samplerF_le (a := fun j => b j - s)
    (x := x + (s - s0)) (u := u) (D := D) (Q := Q) (m := m)
  rwa [samplerEmp_shift] at h

/-- Averaged one-step shift inequality: averaging (8) over `x ∈ A1`
with both error averages at most `eζ` (Hoelder step over `B#` and
over the translate `A1 + (s - s0)`). -/
theorem avg_samplerF_shift_le {m : ℕ} {u : ℝ} (hu : u < 1) {D Q Bsharp A1 : Finset G}
    {p : ℕ} (hp : p ≠ 0) {ζ : ℝ} (hζ : 0 ≤ ζ)
    {b : Fin m → G} {s s0 : G}
    (hA1 : A1.Nonempty) (hBsharp : Bsharp.Nonempty)
    (hsub0 : A1 ⊆ Bsharp) (hsubt : A1.image (· + (s - s0)) ⊆ Bsharp)
    (hratio : ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤ Real.exp p)
    (hgood0 : ((Bsharp.card : ℝ))⁻¹ *
      ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s0) x) ^ p ≤ ζ ^ p)
    (hgoods : ((Bsharp.card : ℝ))⁻¹ *
      ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤ ζ ^ p) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + (s - s0)) ≤
      ((1 + u) / (1 - u)) * (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x) +
        (Real.exp 1 * ζ + Real.exp 1 * ζ) / (1 - u) := by
  have h1u : (0 : ℝ) < 1 - u := sub_pos.mpr hu
  have hA1cardne : ((A1.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA1).ne'
  have hE0avg : ((A1.card : ℝ))⁻¹ *
      ∑ x ∈ A1, samplerE m u D Q (fun j => b j - s0) x ≤ Real.exp 1 * ζ :=
    avg_le_exp_mul_of_subset_avg_pow hsub0 hA1 hBsharp
      (fun x _ => samplerE_nonneg m u D Q _ x) p hp hζ hgood0 hratio
  have hcardimg : (A1.image (· + (s - s0))).card = A1.card :=
    Finset.card_image_of_injective _ (Equiv.addRight (s - s0)).injective
  have hratio' : ((Bsharp.card : ℝ) /
      ((A1.image (· + (s - s0))).card : ℝ)) ≤ Real.exp p := by
    rwa [hcardimg]
  have hEaavgimg : (((A1.image (· + (s - s0))).card : ℝ))⁻¹ *
      ∑ y ∈ A1.image (· + (s - s0)),
        samplerE m u D Q (fun j => b j - s) y ≤ Real.exp 1 * ζ :=
    avg_le_exp_mul_of_subset_avg_pow hsubt (hA1.image _) hBsharp
      (fun x _ => samplerE_nonneg m u D Q _ x) p hp hζ hgoods hratio'
  have hEaavg : ((A1.card : ℝ))⁻¹ *
      ∑ x ∈ A1, samplerE m u D Q (fun j => b j - s) (x + (s - s0)) ≤
      Real.exp 1 * ζ := by
    have hsumimg : (∑ y ∈ A1.image (· + (s - s0)),
          samplerE m u D Q (fun j => b j - s) y) =
        ∑ x ∈ A1, samplerE m u D Q (fun j => b j - s) (x + (s - s0)) := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact add_right_cancel hxy
    rwa [hcardimg, hsumimg] at hEaavgimg
  have hpoint : ∀ x : G, samplerF D Q (x + (s - s0)) ≤
      ((1 + u) / (1 - u)) * samplerF D Q x +
        (samplerE m u D Q (fun j => b j - s0) x +
          samplerE m u D Q (fun j => b j - s) (x + (s - s0))) / (1 - u) :=
    fun x => samplerF_shift_le hu
  calc ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + (s - s0))
      ≤ ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          (((1 + u) / (1 - u)) * samplerF D Q x +
            (samplerE m u D Q (fun j => b j - s0) x +
              samplerE m u D Q (fun j => b j - s) (x + (s - s0))) / (1 - u)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((1 + u) / (1 - u)) * (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x) +
          ((((A1.card : ℝ))⁻¹ *
              ∑ x ∈ A1, samplerE m u D Q (fun j => b j - s0) x) +
            (((A1.card : ℝ))⁻¹ *
              ∑ x ∈ A1, samplerE m u D Q (fun j => b j - s) (x + (s - s0)))) /
            (1 - u) := by
        have hsum : (∑ x ∈ A1,
              (((1 + u) / (1 - u)) * samplerF D Q x +
                (samplerE m u D Q (fun j => b j - s0) x +
                  samplerE m u D Q (fun j => b j - s) (x + (s - s0))) /
                (1 - u))) =
            ((1 + u) / (1 - u)) * (∑ x ∈ A1, samplerF D Q x) +
              ((∑ x ∈ A1, samplerE m u D Q (fun j => b j - s0) x) +
                (∑ x ∈ A1,
                  samplerE m u D Q (fun j => b j - s) (x + (s - s0)))) /
                (1 - u) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            Finset.sum_add_distrib]
        rw [hsum]
        field_simp [h1u.ne']
    _ ≤ ((1 + u) / (1 - u)) * (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x) +
          (Real.exp 1 * ζ + Real.exp 1 * ζ) / (1 - u) :=
        add_le_add_right
          ((div_le_div_iff_of_pos_right h1u).mpr (add_le_add hE0avg hEaavg)) _

/-- Iterated shift bound (9): averaging the sampler mean over
`A1` after `r` shifts from `X = T - s0` (each shift `t j + s0 ∈ T`,
all psum translates of `A1` inside `B#`) stays at most `ε / 8`,
from the initial average bound `ε / 16` and per-step error
`eζ` with `ζ = ε / (1000r)`. -/
theorem avg_samplerF_iterate_le {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    {D Q Bsharp A1 : Finset G} {p : ℕ} (hp : p ≠ 0)
    {r : ℕ} (hr : 1 ≤ r)
    {ε ζ : ℝ} (hε : 0 ≤ ε) (hζeq : ζ = ε / (1000 * (r : ℝ))) (hζnn : 0 ≤ ζ)
    (hqpow : ((1 + u) / (1 - u)) ^ r ≤ 3 / 2)
    {b : Fin m → G} {s0 : G} {T : Finset G} (hs0T : s0 ∈ T)
    (hA1 : A1.Nonempty) (hBsharp : Bsharp.Nonempty)
    (hratio : ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤ Real.exp p)
    (hgood : ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
      ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤ ζ ^ p)
    {t : ℕ → G} (ht : ∀ j < r, t j + s0 ∈ T)
    (hsub : ∀ j ≤ r, A1.image (· + ∑ i ∈ Finset.range j, t i) ⊆ Bsharp)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16) :
    ((A1.card : ℝ))⁻¹ *
      ∑ x ∈ A1, samplerF D Q (x + ∑ i ∈ Finset.range r, t i) ≤ ε / 8 := by
  classical
  have hu1' : u < 1 := by linarith [hu1]
  have h1u : (0 : ℝ) < 1 - u := by linarith [hu1]
  set psum : ℕ → G := fun j => ∑ i ∈ Finset.range j, t i with hpsumdef
  set F : ℕ → ℝ := fun j =>
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + psum j) with hFdef
  have hFnn : ∀ j, 0 ≤ F j := by
    intro j
    rw [hFdef]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    refine Finset.sum_nonneg fun x _ => ?_
    unfold samplerF
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (probDensity_nonneg D a) (by split_ifs <;> norm_num)
  have hratio' : ∀ j, ((Bsharp.card : ℝ) /
      ((A1.image (· + psum j)).card : ℝ)) ≤ Real.exp p := by
    intro j
    have hcardimg : (A1.image (· + psum j)).card = A1.card :=
      Finset.card_image_of_injective _ (Equiv.addRight (psum j)).injective
    rwa [hcardimg]
  have havgimg : ∀ (g : G → ℝ) (j : ℕ),
      (((A1.image (· + psum j)).card : ℝ))⁻¹ *
          ∑ y ∈ A1.image (· + psum j), g y =
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, g (x + psum j) := by
    intro g j
    have hcardimg : (A1.image (· + psum j)).card = A1.card :=
      Finset.card_image_of_injective _ (Equiv.addRight (psum j)).injective
    have hsumimg : (∑ y ∈ A1.image (· + psum j), g y) =
        ∑ x ∈ A1, g (x + psum j) := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact add_right_cancel hxy
    rw [hcardimg, hsumimg]
  -- One-step bound for `j < r`, at the psum translate `A1 + psum j`.
  have hstep_r : ∀ j < r, F (j + 1) ≤ ((1 + u) / (1 - u)) * F j +
      (Real.exp 1 * ζ + Real.exp 1 * ζ) / (1 - u) := by
    intro j hjr
    have hsj : t j + s0 ∈ T := ht j hjr
    have hsubt : (A1.image (· + psum j)).image (· + (t j + s0 - s0)) ⊆
        Bsharp := by
      intro y hy
      obtain ⟨y0, hy0, hyeq⟩ := Finset.mem_image.mp hy
      obtain ⟨x, hxA1, hxeq⟩ := Finset.mem_image.mp hy0
      refine hsub (j + 1) (Nat.succ_le_of_lt hjr) ?_
      refine Finset.mem_image.mpr ⟨x, hxA1, ?_⟩
      rw [← hyeq, ← hxeq, Finset.sum_range_succ]
      show x + (psum j + t j) = x + psum j + (t j + s0 - s0)
      rw [add_assoc]
      congr 1
      exact congrArg (psum j + ·) (add_sub_cancel_right (t j) s0).symm
    have hone := avg_samplerF_shift_le hu1' hp hζnn (b := b)
      (s := t j + s0) (s0 := s0) (A1 := A1.image (· + psum j))
      (D := D) (Q := Q) (Bsharp := Bsharp)
      (hA1.image _) hBsharp (hsub j (le_of_lt hjr)) hsubt (hratio' j)
      (hgood s0 hs0T) (hgood _ hsj)
    simp only [add_sub_cancel_right] at hone
    have hpart : psum (j + 1) = psum j + t j :=
      Finset.sum_range_succ t j
    have hFeq1 : (((A1.image (· + psum j)).card : ℝ))⁻¹ *
          ∑ y ∈ A1.image (· + psum j), samplerF D Q (y + t j) =
        F (j + 1) := by
      rw [havgimg]
      show ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q ((x + psum j) + t j) =
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + psum (j + 1))
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [hpart, add_assoc]
    have hFeq0 : (((A1.image (· + psum j)).card : ℝ))⁻¹ *
          ∑ y ∈ A1.image (· + psum j), samplerF D Q y = F j :=
      havgimg _ _
    rw [hFeq1, hFeq0] at hone
    exact hone
  -- Clamp the sequence at `r` so the step bound holds for all `j`.
  set q : ℝ := (1 + u) / (1 - u) with hqdef
  set δe : ℝ := (Real.exp 1 * ζ + Real.exp 1 * ζ) / (1 - u) with hδdef
  have hqnn : 0 ≤ q := by
    rw [hqdef]
    exact div_nonneg (by linarith [hu0]) h1u.le
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef, one_le_div h1u]
    linarith [hu0]
  have hδnn : 0 ≤ δe := by
    rw [hδdef]
    exact div_nonneg (add_nonneg (mul_nonneg (Real.exp_pos 1).le hζnn)
      (mul_nonneg (Real.exp_pos 1).le hζnn)) h1u.le
  set F' : ℕ → ℝ := fun j => F (min j r) with hF'def
  have hstepall : ∀ j, F' (j + 1) ≤ q * F' j + δe := by
    intro j
    by_cases hjr : j < r
    · show F (min (j + 1) r) ≤ q * F (min j r) + δe
      rw [min_eq_left (Nat.succ_le_of_lt hjr), min_eq_left (le_of_lt hjr)]
      exact hstep_r j hjr
    · push_neg at hjr
      show F (min (j + 1) r) ≤ q * F (min j r) + δe
      rw [min_eq_right (le_trans hjr (Nat.le_succ j)), min_eq_right hjr]
      have h1 := mul_le_mul_of_nonneg_right hq1 (hFnn r)
      linarith [h1, hδnn]
  have hmain := iterate_shift_le hqnn hstepall r
  have hF'0 : F' 0 ≤ ε / 16 := by
    show F (min 0 r) ≤ ε / 16
    rw [min_eq_left (Nat.zero_le r)]
    have hF0eq : F 0 = ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x := by
      simp [hFdef, hpsumdef]
    rw [hF0eq]
    exact hF0
  have hgeom := sum_pow_le_card_mul_pow hq1 r
  have hbound : F' r ≤ q ^ r * (ε / 16) + δe * ((r : ℝ) * q ^ r) := by
    refine le_trans hmain ?_
    have h1 : q ^ r * F' 0 ≤ q ^ r * (ε / 16) :=
      mul_le_mul_of_nonneg_left hF'0 (pow_nonneg hqnn r)
    have h2 : δe * (∑ j ∈ Finset.range r, q ^ j) ≤ δe * ((r : ℝ) * q ^ r) :=
      mul_le_mul_of_nonneg_left hgeom hδnn
    linarith [h1, h2]
  have hbound2 : F' r ≤ (3 / 2) * (ε / 16) + δe * ((r : ℝ) * (3 / 2)) := by
    have h1 : q ^ r * (ε / 16) ≤ (3 / 2) * (ε / 16) :=
      mul_le_mul_of_nonneg_right hqpow (by linarith [hε])
    have h2 : δe * ((r : ℝ) * q ^ r) ≤ δe * ((r : ℝ) * (3 / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hqpow (Nat.cast_nonneg r)) hδnn
    linarith [hbound, h1, h2]
  have hδr : δe * ((r : ℝ) * (3 / 2)) ≤ ε / 32 := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have he3 : Real.exp 1 ≤ 3 :=
      le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have heq : δe * ((r : ℝ) * (3 / 2)) =
        (3 * Real.exp 1 * ε) / (1000 * (1 - u)) := by
      rw [hδdef, hζeq]
      field_simp [hrpos.ne', h1u.ne']
      ring
    rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < 1000 * (1 - u))]
    have h94 : (3 : ℝ) * Real.exp 1 ≤ 1000 * (1 - u) / 32 := by
      linarith [he3, hu1]
    have hmul := mul_le_mul_of_nonneg_left h94 hε
    linarith [hmul]
  have hFr : F' r = F r := by
    show F (min r r) = F r
    rw [min_self]
  show F r ≤ ε / 8
  linarith [hbound2, hδr, hFr]

/-- Per-tuple bound (9) in `Fin r` form: for a fixed shift tuple
with each coordinate in `X = T.image (· - s0)`, the `A1`-average of
`samplerF` after the total shift is at most `ε / 8`. -/
theorem avg_samplerF_sum_le {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    {D Q Bsharp A1 : Finset G} {p : ℕ} (hp : p ≠ 0)
    {r : ℕ} (hr : 1 ≤ r)
    {ε ζ : ℝ} (hε : 0 ≤ ε) (hζeq : ζ = ε / (1000 * (r : ℝ))) (hζnn : 0 ≤ ζ)
    (hqpow : ((1 + u) / (1 - u)) ^ r ≤ 3 / 2)
    {b : Fin m → G} {s0 : G} {T : Finset G} (hs0T : s0 ∈ T)
    (hA1 : A1.Nonempty) (hBsharp : Bsharp.Nonempty)
    (hratio : ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤ Real.exp p)
    (hgood : ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
      ∑ x ∈ Bsharp, (samplerE m u D Q (fun j => b j - s) x) ^ p ≤ ζ ^ p)
    {tt : Fin r → G} (htt : ∀ j, tt j ∈ T.image (· - s0))
    (hsub : ∀ j ≤ r, A1.image
      (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
        Bsharp)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8 := by
  classical
  set t : ℕ → G := fun i => if h : i < r then tt ⟨i, h⟩ else 0 with htdef
  have htT : ∀ j < r, t j + s0 ∈ T := by
    intro j hjr
    have h1 : t j = tt ⟨j, hjr⟩ := dif_pos hjr
    rw [h1]
    obtain ⟨s, hsT, hs⟩ := Finset.mem_image.mp (htt ⟨j, hjr⟩)
    have h2 : tt ⟨j, hjr⟩ + s0 = s := by rw [← hs]; abel
    rwa [h2]
  have h := avg_samplerF_iterate_le hu0 hu1 hp hr hε hζeq hζnn hqpow hs0T
    hA1 hBsharp hratio hgood htT hsub hF0
  have heq : (∑ i ∈ Finset.range r, t i) = ∑ j, tt j := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < r then tt ⟨i, h⟩ else 0) r]
    exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
  rwa [heq] at h

/-- Averaging a per-tuple bound over shift tuples: if every tuple
 average is at most `c`, so is the product-weight average. -/
theorem sum_weighted_le_of_forall_le {ι : Type*} [Fintype ι]
    {wT : ι → ℝ} (hwT0 : ∀ a, 0 ≤ wT a) (hwT1 : (∑ a, wT a) = 1)
    {F : ι → ℝ} {c : ℝ} (hF : ∀ a, F a ≤ c) :
    (∑ a, wT a * F a) ≤ c := by
  calc (∑ a, wT a * F a) ≤ ∑ a, wT a * c :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hF a) (hwT0 a)
    _ = c := by rw [← Finset.sum_mul, hwT1, one_mul]

/-- Complement identity: `samplerF` for the complement of `S` plus
the `S`-indicator average over `D` equals `1`. -/
theorem samplerF_add_avg_indicator_compl {D S : Finset G} (hD : D.Nonempty)
    (x : G) :
    samplerF D (Finset.univ \ S) x +
      (∑ a, probDensity D a * (if x + a ∈ S then (1 : ℝ) else 0)) = 1 := by
  unfold samplerF
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ a : G,
      probDensity D a * (if x + a ∈ Finset.univ \ S then (1 : ℝ) else 0) +
        probDensity D a * (if x + a ∈ S then (1 : ℝ) else 0) =
        probDensity D a := by
    intro a
    by_cases ha : x + a ∈ S <;> simp [ha]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  exact sum_probDensity hD

/-- Tuple-averaged bound (9): averaging the per-tuple bound over
shift tuples uniform on `X^r` (product weight zero outside the
support) gives at most `ε / 8`. -/
theorem tuple_avg_samplerF_le {D Q X A1 : Finset G} (hX : X.Nonempty)
    (hA1 : A1.Nonempty) {r : ℕ} {ε : ℝ}
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) :
    (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
      (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j))) ≤
      ε / 8 := by
  classical
  have hsum1 : (∑ tt : Fin r → G,
      productWeight (fun _ : Fin r => probDensity X) tt) = 1 :=
    sum_productWeight_probDensity hX r
  have hpw0 : ∀ tt : Fin r → G, ¬ (∀ j, tt j ∈ X) →
      productWeight (fun _ : Fin r => probDensity X) tt = 0 := by
    intro tt htt
    push_neg at htt
    obtain ⟨j, hj⟩ := htt
    exact Finset.prod_eq_zero (Finset.mem_univ j) (probDensity_of_notMem hj)
  have hfilter1 : (∑ tt ∈ Finset.univ.filter (fun tt : Fin r → G =>
        ∀ j, tt j ∈ X), productWeight (fun _ : Fin r => probDensity X) tt) = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)
      (fun tt _ htt => hpw0 tt (by simpa using htt))]
    exact hsum1
  have hsum_eq : (∑ tt ∈ Finset.univ.filter (fun tt : Fin r → G =>
          ∀ j, tt j ∈ X),
          productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j))) =
      ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun tt _ htt => ?_)
    have hnot : ¬ (∀ j, tt j ∈ X) :=
      fun hall => htt (Finset.mem_filter.mpr ⟨Finset.mem_univ tt, hall⟩)
    rw [hpw0 tt hnot, zero_mul]
  calc (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)))
      = ∑ tt ∈ Finset.univ.filter (fun tt : Fin r → G => ∀ j, tt j ∈ X),
          productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)) :=
        hsum_eq.symm
    _ ≤ ∑ tt ∈ Finset.univ.filter (fun tt : Fin r → G => ∀ j, tt j ∈ X),
          productWeight (fun _ : Fin r => probDensity X) tt * (ε / 8) :=
        Finset.sum_le_sum fun tt htt =>
          mul_le_mul_of_nonneg_left
            (hiter tt (Finset.mem_filter.mp htt).2)
            (productWeight_probDensity_nonneg r tt)
    _ = ε / 8 := by
        rw [← Finset.sum_mul, hfilter1, one_mul]

/-- Defect condition (10) in sampler form: the shift-tuple-averaged
good mass (complement of the failure mean `samplerF`) is at least
`1 - ε / 8`. -/
theorem defect_mass_ge {D Q X A1 : Finset G} (hX : X.Nonempty)
    (hA1 : A1.Nonempty) {r : ℕ} {ε : ℝ}
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8) :
    1 - ε / 8 ≤ ∑ tt : Fin r → G,
      productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ *
          ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j))) := by
  classical
  have hA1cardne : ((A1.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA1).ne'
  have hsum1 : (∑ tt : Fin r → G,
      productWeight (fun _ : Fin r => probDensity X) tt) = 1 :=
    sum_productWeight_probDensity hX r
  have havg : (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j))) ≤
      ε / 8 := tuple_avg_samplerF_le hX hA1 hiter
  have heq : (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ *
            ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)))) =
      1 - (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j))) := by
    have hterm : ∀ tt : Fin r → G,
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)) =
          1 - ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) := by
      intro tt
      rw [Finset.sum_sub_distrib]
      have hconst : (∑ _x ∈ A1, (1 : ℝ)) = (A1.card : ℝ) := by
        simp [Finset.sum_const]
      rw [hconst]
      field_simp [hA1cardne]
    rw [Finset.sum_congr rfl (fun tt _ => by rw [hterm tt]; ring :
      ∀ tt ∈ (Finset.univ : Finset (Fin r → G)),
        productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ *
            ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j))) =
          productWeight (fun _ : Fin r => probDensity X) tt -
            productWeight (fun _ : Fin r => probDensity X) tt *
              (((A1.card : ℝ))⁻¹ *
                ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)))]
    rw [Finset.sum_sub_distrib, hsum1]
  rw [heq]
  linarith [havg]

theorem densityOfSubset_eq_card_mul_probDensity {X : Finset G} (x : G) :
    densityOfSubset X x =
      (Fintype.card G : ℂ) * ((probDensity X x : ℝ) : ℂ) := by
  unfold densityOfSubset probDensity
  split_ifs with hx
  · push_cast
    rw [div_eq_mul_inv]
  · simp

/-- One-step convolution with a subset density is the uniform
average over the subset (reflected). -/
theorem convExp_densityOfSubset_apply {X : Finset G} {F : G → ℂ} (z : G) :
    convExp (densityOfSubset X) F z =
      ∑ a, ((probDensity X a : ℝ) : ℂ) * F (z - a) := by
  have hGne : ((Fintype.card G : ℂ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold convExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [densityOfSubset_eq_card_mul_probDensity]
  field_simp [hGne]

/-- Associativity of expectation convolution. -/
theorem convExp_assoc (f g h : G → ℂ) (x : G) :
    convExp (convExp f g) h x = convExp f (convExp g h) x := by
  have hinner : ∀ y : G,
      (∑ z, f y * g (z - y) * h (x - z)) =
        (f y) * ∑ w, g w * h (x - (y + w)) := by
    intro y
    calc (∑ z, f y * g (z - y) * h (x - z))
        = ∑ w, f y * g w * h (x - (y + w)) := by
          rw [← Equiv.sum_comp (Equiv.addLeft y)
            (fun z => f y * g (z - y) * h (x - z))]
          refine Finset.sum_congr rfl fun w _ => ?_
          show f y * g ((y + w) - y) * h (x - (y + w)) =
            f y * g w * h (x - (y + w))
          have e1 : y + w - y = w := by abel
          rw [e1]
      _ = (f y) * ∑ w, g w * h (x - (y + w)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
  have hstep : ∀ z : G, convExp f g z * h (x - z) =
      ((Fintype.card G : ℂ))⁻¹ * ∑ y, f y * g (z - y) * h (x - z) := by
    intro z
    show (((Fintype.card G : ℂ))⁻¹ * ∑ y, f y * g (z - y)) * h (x - z) = _
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  calc convExp (convExp f g) h x
      = ((Fintype.card G : ℂ))⁻¹ *
          ∑ z, convExp f g z * h (x - z) := rfl
    _ = ((Fintype.card G : ℂ))⁻¹ *
          ∑ z, ((Fintype.card G : ℂ))⁻¹ *
            ∑ y, f y * g (z - y) * h (x - z) := by
        congr 1
        exact Finset.sum_congr rfl fun z _ => hstep z
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ z, ∑ y, f y * g (z - y) * h (x - z) := by
        rw [← Finset.mul_sum, ← mul_assoc]
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ y, ∑ z, f y * g (z - y) * h (x - z) := by
        congr 1
        exact Finset.sum_comm
    _ = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ∑ y, f y * ∑ w, g w * h (x - (y + w)) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => hinner y
    _ = convExp f (convExp g h) x := by
        unfold convExp
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : ∀ w : G, h (x - (y + w)) = h ((x - y) - w) := by
          intro w
          congr 1
          rw [sub_sub]
        rw [Finset.sum_congr rfl (fun w _ => by rw [e1 w] :
          ∀ w ∈ (Finset.univ : Finset G), g w * h (x - (y + w)) =
            g w * h ((x - y) - w))]
        ring

/-- Tuple average equals reflected iterated convolution: averaging
`F` over translates by uniform-on-`X` shift tuples is the
`r`-fold expectation convolution with the subset density, evaluated
at the reflected point. -/
theorem tuple_avg_eq_convExp_reflect {X : Finset G} (hX : X.Nonempty)
    {F : G → ℂ} :
    ∀ (r : ℕ) (x : G),
      (∑ tt : Fin r → G,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            F (x + ∑ j, tt j)) =
        convExp (iterConv (densityOfSubset X) r) (fun z => F (-z)) (-x) := by
  intro r
  induction r generalizing F with
  | zero =>
      intro x
      have hGne : ((Fintype.card G : ℂ)) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have hL : (∑ tt : Fin 0 → G,
            ((productWeight (fun _ : Fin 0 => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j)) = F x := by
        simp [productWeight]
      rw [hL]
      show F x = convExp deltaFun (fun z => F (-z)) (-x)
      unfold convExp deltaFun
      rw [Finset.sum_eq_single 0]
      · simp [hGne]
      · intro y _ hy
        simp [hy]
      · simp
  | succ r ih =>
      intro x
      have hsplit : (∑ tt : Fin (r + 1) → G,
            ((productWeight (fun _ : Fin (r + 1) => probDensity X) tt : ℝ) : ℂ) *
              F (x + ∑ j, tt j)) =
          ∑ a : G, ((probDensity X a : ℝ) : ℂ) *
            (∑ tt : Fin r → G,
              ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                F ((x + a) + ∑ j, tt j)) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => G))
          (fun tt => ((productWeight (fun _ : Fin (r + 1) => probDensity X) tt : ℝ) : ℂ) *
            F (x + ∑ j, tt j))]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tt _ => ?_
        have hpw : productWeight (fun _ : Fin (r + 1) => probDensity X)
              (Fin.cons a tt) =
            probDensity X a * productWeight (fun _ : Fin r => probDensity X) tt := by
          simp [productWeight, Fin.prod_univ_succ]
        have hsum : (∑ j, Fin.cons a tt j) = a + ∑ j, tt j := by
          simp [Fin.sum_univ_succ]
        rw [show (Fin.consEquiv (fun _ : Fin (r + 1) => G)) (a, tt) =
          Fin.cons a tt from rfl, hpw, hsum]
        push_cast
        ring_nf
        congr 2
        rw [add_assoc]
      rw [hsplit]
      have hstep : convExp (iterConv (densityOfSubset X) (r + 1))
            (fun z => F (-z)) (-x) =
          ∑ a : G, ((probDensity X a : ℝ) : ℂ) *
            (∑ tt : Fin r → G,
              ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                F ((x + a) + ∑ j, tt j)) := by
        show convExp (convExp (iterConv (densityOfSubset X) r)
            (densityOfSubset X)) (fun z => F (-z)) (-x) = _
        rw [convExp_assoc]
        have hih := ih (F := fun w => convExp (densityOfSubset X)
          (fun z => F (-z)) (-w)) x
        have hfun : (fun z => (fun w => convExp (densityOfSubset X)
              (fun z => F (-z)) (-w)) (-z)) =
            convExp (densityOfSubset X) (fun z => F (-z)) := by
          funext z
          simp
        rw [hfun] at hih
        rw [← hih]
        calc (∑ tt : Fin r → G,
              ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                (fun w => convExp (densityOfSubset X) (fun z => F (-z)) (-w))
                  (x + ∑ j, tt j))
            = ∑ tt : Fin r → G, ∑ a : G,
                ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  (((probDensity X a : ℝ) : ℂ) * F (x + ∑ j, tt j + a)) := by
              refine Finset.sum_congr rfl fun tt _ => ?_
              show ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  convExp (densityOfSubset X) (fun z => F (-z))
                    (-(x + ∑ j, tt j)) = _
              rw [convExp_densityOfSubset_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              show ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  (((probDensity X a : ℝ) : ℂ) *
                    F (-(-(x + ∑ j, tt j) - a))) =
                ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  (((probDensity X a : ℝ) : ℂ) * F (x + ∑ j, tt j + a))
              rw [show -(-(x + ∑ j, tt j) - a) = x + ∑ j, tt j + a by abel]
          _ = ∑ a : G, ∑ tt : Fin r → G,
                ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  (((probDensity X a : ℝ) : ℂ) * F (x + ∑ j, tt j + a)) :=
              Finset.sum_comm
          _ = ∑ a : G, ((probDensity X a : ℝ) : ℂ) *
                (∑ tt : Fin r → G,
                  ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                    F ((x + a) + ∑ j, tt j)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun tt _ => ?_
              have e2 : x + ∑ j, tt j + a = (x + a) + ∑ j, tt j := by abel
              rw [e2]
              ring
      rw [hstep]

theorem norm_fourierCoeff_reflect {F : G → ℂ}
    (hF : ∀ z, F z = (((F z).re : ℝ) : ℂ)) (γ : AddChar G ℂ) :
    ‖fourierCoeff (fun z => F (-z)) γ‖ = ‖fourierCoeff F γ‖ := by
  have hconjγ : ∀ w : G, (starRingEnd ℂ) (γ w) = (γ w)⁻¹ := by
    intro w
    have h1 : (γ w) * (starRingEnd ℂ) (γ w) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
      simp
    rw [mul_comm] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hcoeff : fourierCoeff (fun z => F (-z)) γ =
      (starRingEnd ℂ) (fourierCoeff F γ) := by
    unfold fourierCoeff
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    calc (∑ z, F (-z) * (starRingEnd ℂ) (γ z))
        = ∑ w, F w * γ w := by
          rw [← Equiv.sum_comp (Equiv.neg G) (fun z => F (-z) * (starRingEnd ℂ) (γ z))]
          refine Finset.sum_congr rfl fun w _ => ?_
          show F (-(-w)) * (starRingEnd ℂ) (γ (-w)) = F w * γ w
          simp only [neg_neg, AddChar.map_neg_eq_inv, ← hconjγ w,
            Complex.conj_conj]
      _ = ∑ w, (starRingEnd ℂ) (F w * (starRingEnd ℂ) (γ w)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [map_mul, Complex.conj_conj, hF w, Complex.conj_ofReal]
  rw [hcoeff, Complex.norm_conj]

/-- `samplerF` as a convolution: the `D`-average of `1_Q(·+a)` is
the expectation convolution of the reflected `D`-density with the
`Q`-indicator. -/
theorem samplerF_eq_convExp {D Q : Finset G} (x : G) :
    ((samplerF D Q x : ℝ) : ℂ) =
      convExp (fun a => densityOfSubset D (-a))
        (fun z => if z ∈ Q then (1 : ℂ) else 0) x := by
  have hGne : ((Fintype.card G : ℂ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc ((samplerF D Q x : ℝ) : ℂ)
      = ∑ a, ((probDensity D a : ℝ) : ℂ) *
          (if x + a ∈ Q then (1 : ℂ) else 0) := by
        unfold samplerF
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        push_cast
        split_ifs <;> simp
    _ = convExp (fun a => densityOfSubset D (-a))
          (fun z => if z ∈ Q then (1 : ℂ) else 0) x := by
        unfold convExp
        rw [Finset.mul_sum]
        rw [← Equiv.sum_comp (Equiv.neg G)
          (fun y => ((Fintype.card G : ℂ))⁻¹ *
            (densityOfSubset D (-y) * (if x - y ∈ Q then (1 : ℂ) else 0)))]
        refine Finset.sum_congr rfl fun a _ => ?_
        show ((probDensity D a : ℝ) : ℂ) * (if x + a ∈ Q then (1 : ℂ) else 0) =
          ((Fintype.card G : ℂ))⁻¹ * (densityOfSubset D (-(-a)) *
            (if x - (-a) ∈ Q then (1 : ℂ) else 0))
        simp only [neg_neg, sub_neg_eq_add]
        rw [densityOfSubset_eq_card_mul_probDensity]
        field_simp [hGne]

/-- Spectral mass of the reflected sampler function: at most
`√(|Q| / |D|)`. -/
theorem sum_norm_fourierCoeff_samplerF_reflect_le {D Q : Finset G}
    (hD : D.Nonempty) (hQ : Q.Nonempty) :
    (∑ γ, ‖fourierCoeff (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) γ‖) ≤
      Real.sqrt ((Q.card : ℝ) / (D.card : ℝ)) := by
  classical
  have hDcardpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hD
  have hQcardpos : (0 : ℝ) < (Q.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hQ
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set F : G → ℂ := fun z => ((samplerF D Q z : ℝ) : ℂ) with hFdef
  have hFreal : ∀ z, F z = (((F z).re : ℝ) : ℂ) := fun z => by
    simp [hFdef]
  have hDreal : ∀ z, densityOfSubset D z =
      (((densityOfSubset D z).re : ℝ) : ℂ) := fun z => by
    rw [densityOfSubset_eq_card_mul_probDensity]
    simp
  have hQind : ∀ z : G, (if z ∈ Q then (1 : ℂ) else 0) =
      (((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) * densityOfSubset Q z := by
    intro z
    unfold densityOfSubset
    split_ifs with hz
    · push_cast
      field_simp [hQcardpos.ne', hGpos.ne']
      exact (div_self (show ((Q.card : ℂ)) ≠ 0 by
        exact_mod_cast hQcardpos.ne')).symm
    · simp
  have hnormγ : ∀ γ : AddChar G ℂ,
      ‖fourierCoeff (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) γ‖ =
        ((Q.card : ℝ) / (Fintype.card G : ℝ)) *
          (‖fourierCoeff (densityOfSubset D) γ‖ *
            ‖fourierCoeff (densityOfSubset Q) γ‖) := by
    intro γ
    have hfun : F = convExp (fun a => densityOfSubset D (-a))
        (fun z => if z ∈ Q then (1 : ℂ) else 0) :=
      funext fun z => samplerF_eq_convExp z
    have hQcoeff : fourierCoeff (fun z => if z ∈ Q then (1 : ℂ) else 0) γ =
        (((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
          fourierCoeff (densityOfSubset Q) γ := by
      have hfun2 : (fun z => if z ∈ Q then (1 : ℂ) else 0) =
          fun z => (((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
            densityOfSubset Q z := funext hQind
      rw [hfun2]
      calc fourierCoeff (fun z => (((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
              densityOfSubset Q z) γ
          = ∑ z, (((Fintype.card G : ℂ))⁻¹ *
              (((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ)) *
              (densityOfSubset Q z * (starRingEnd ℂ) (γ z)) := by
            unfold fourierCoeff
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
        _ = (((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) *
              fourierCoeff (densityOfSubset Q) γ := by
            unfold fourierCoeff
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
    have hnormc : ‖(((Q.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ)‖ =
        (Q.card : ℝ) / (Fintype.card G : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hGpos.le)]
    calc ‖fourierCoeff (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) γ‖
        = ‖fourierCoeff F γ‖ := norm_fourierCoeff_reflect hFreal γ
      _ = ‖fourierCoeff (fun a => densityOfSubset D (-a)) γ‖ *
            ‖fourierCoeff (fun z => if z ∈ Q then (1 : ℂ) else 0) γ‖ := by
          rw [hfun, fourierCoeff_convExp, norm_mul]
      _ = ‖fourierCoeff (densityOfSubset D) γ‖ *
            (((Q.card : ℝ) / (Fintype.card G : ℝ)) *
              ‖fourierCoeff (densityOfSubset Q) γ‖) := by
          rw [norm_fourierCoeff_reflect hDreal γ, hQcoeff, norm_mul, hnormc]
      _ = ((Q.card : ℝ) / (Fintype.card G : ℝ)) *
            (‖fourierCoeff (densityOfSubset D) γ‖ *
              ‖fourierCoeff (densityOfSubset Q) γ‖) := by ring
  calc (∑ γ, ‖fourierCoeff (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) γ‖)
      = ∑ γ, ((Q.card : ℝ) / (Fintype.card G : ℝ)) *
          (‖fourierCoeff (densityOfSubset D) γ‖ *
            ‖fourierCoeff (densityOfSubset Q) γ‖) :=
        Finset.sum_congr rfl fun γ _ => hnormγ γ
    _ = ((Q.card : ℝ) / (Fintype.card G : ℝ)) *
          (∑ γ, ‖fourierCoeff (densityOfSubset D) γ‖ *
            ‖fourierCoeff (densityOfSubset Q) γ‖) :=
        (Finset.mul_sum ..).symm
    _ ≤ ((Q.card : ℝ) / (Fintype.card G : ℝ)) *
          ((Fintype.card G : ℝ) / Real.sqrt ((D.card : ℝ) * (Q.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_norm_mul_norm_fourier_le hD hQ)
          (div_nonneg (Nat.cast_nonneg _) hGpos.le)
    _ = Real.sqrt ((Q.card : ℝ) / (D.card : ℝ)) := by
        have hsqrtpos : (0 : ℝ) < Real.sqrt ((D.card : ℝ) * (Q.card : ℝ)) :=
          Real.sqrt_pos.mpr (mul_pos hDcardpos hQcardpos)
        calc ((Q.card : ℝ) / (Fintype.card G : ℝ)) *
              ((Fintype.card G : ℝ) / Real.sqrt ((D.card : ℝ) * (Q.card : ℝ)))
            = (Q.card : ℝ) / Real.sqrt ((D.card : ℝ) * (Q.card : ℝ)) := by
              rw [div_mul_div_comm, mul_comm ((Q.card : ℝ)) ((Fintype.card G : ℝ)),
                mul_div_mul_left _ _ hGpos.ne']
          _ = Real.sqrt (Q.card : ℝ) / Real.sqrt (D.card : ℝ) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _)]
              rw [div_eq_div_iff
                (mul_pos (Real.sqrt_pos.mpr hDcardpos)
                  (Real.sqrt_pos.mpr hQcardpos)).ne'
                (Real.sqrt_pos.mpr hDcardpos).ne']
              calc (Q.card : ℝ) * Real.sqrt (D.card : ℝ)
                  = Real.sqrt (D.card : ℝ) *
                      (Real.sqrt (Q.card : ℝ) * Real.sqrt (Q.card : ℝ)) := by
                    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
                    ring
                _ = Real.sqrt (Q.card : ℝ) *
                      (Real.sqrt (D.card : ℝ) * Real.sqrt (Q.card : ℝ)) := by
                    ring
          _ = Real.sqrt ((Q.card : ℝ) / (D.card : ℝ)) :=
              (Real.sqrt_div (Nat.cast_nonneg _) _).symm

/-- Pairing identification: the tuple-averaged sampler bound is
the `A1`-average of the reflected iterated convolution. -/
theorem tuple_avg_samplerF_eq_pairing {X D Q A1 : Finset G} (hX : X.Nonempty)
    {r : ℕ} :
    ((∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)) : ℝ) : ℂ) =
      ((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
        convExp (iterConv (densityOfSubset X) r)
          (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x) := by
  classical
  calc ((∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)) : ℝ) : ℂ)
      = ∑ tt : Fin r → G,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            (((A1.card : ℂ))⁻¹ *
              ∑ x ∈ A1, ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun tt _ => by push_cast; ring
    _ = ∑ tt : Fin r → G, ∑ x ∈ A1,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            (((A1.card : ℂ))⁻¹ * ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun tt _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ x ∈ A1, ∑ tt : Fin r → G,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            (((A1.card : ℂ))⁻¹ * ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) :=
        Finset.sum_comm
    _ = ∑ x ∈ A1, ((A1.card : ℂ))⁻¹ *
          (∑ tt : Fin r → G,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc (∑ tt : Fin r → G,
              ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                (((A1.card : ℂ))⁻¹ * ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)))
            = ∑ tt : Fin r → G, ((A1.card : ℂ))⁻¹ *
                (((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                  ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) :=
              Finset.sum_congr rfl fun tt _ => by ring
          _ = ((A1.card : ℂ))⁻¹ *
                (∑ tt : Fin r → G,
                  ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
                    ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) :=
              (Finset.mul_sum ..).symm
    _ = ((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
          (∑ tt : Fin r → G,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              ((samplerF D Q (x + ∑ j, tt j) : ℝ) : ℂ)) :=
        (Finset.mul_sum ..).symm
    _ = ((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
          convExp (iterConv (densityOfSubset X) r)
            (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ =>
          tuple_avg_eq_convExp_reflect
            (F := fun z => ((samplerF D Q z : ℝ) : ℂ)) hX r x

/-- Averaged smoothing estimate (19) under direct closeness
hypotheses on the large spectrum (the form produced by
`exists_dissociated_bohr_closeness_clean`). -/
theorem norm_avg_sub_translate_conv_iter_le_of_close {μX F : G → ℂ} {r : ℕ}
    {ν : ℝ} {B' : Finset G} {Spec : Finset (AddChar G ℂ)}
    (hν : 0 ≤ ν) (hB'ne : B'.Nonempty)
    (hμX : ∀ γ, ‖fourierCoeff μX γ‖ ≤ 1)
    (hclose : ∀ γ ∈ Spec, ∀ t ∈ B', ‖γ t - 1‖ ≤ ν)
    (hoff : ∀ γ ∉ Spec, ‖fourierCoeff μX γ‖ ≤ 1 / 2) {x : G} :
    ‖((B'.card : ℂ))⁻¹ * (∑ t ∈ B', convExp (iterConv μX r) F (x + t)) -
      convExp (iterConv μX r) F x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
  classical
  set f : G → ℂ := convExp (iterConv μX r) F with hfdef
  have hcardne : ((B'.card : ℂ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB'ne).ne'
  have hcardR : (0 : ℝ) < (B'.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB'ne
  have hfx : f x = ((B'.card : ℂ))⁻¹ * (∑ t ∈ B', f x) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcardne, one_mul]
  have heq : ((B'.card : ℂ))⁻¹ * (∑ t ∈ B', f (x + t)) - f x =
      ((B'.card : ℂ))⁻¹ * (∑ t ∈ B', (f (x + t) - f x)) := by
    conv_lhs => rw [hfx]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ t ∈ B', ‖f (x + t) - f x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
    intro t ht
    exact norm_sub_translate_conv_iter_le_split hν hμX
      (fun γ hγ => hclose γ hγ t ht) hoff
  calc ‖((B'.card : ℂ))⁻¹ * (∑ t ∈ B', f (x + t)) - f x‖
      = ‖((B'.card : ℂ))⁻¹ * (∑ t ∈ B', (f (x + t) - f x))‖ := by rw [heq]
    _ ≤ ((B'.card : ℝ))⁻¹ * ((B'.card : ℝ) *
          ((ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖))) := by
        have hnorminv : ‖((B'.card : ℂ))⁻¹‖ = ((B'.card : ℝ))⁻¹ := by simp
        rw [norm_mul, hnorminv]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcardR.le)
        calc ‖∑ t ∈ B', (f (x + t) - f x)‖
            ≤ ∑ t ∈ B', ‖f (x + t) - f x‖ := norm_sum_le _ _
          _ ≤ ∑ _t ∈ B', ((ν + 2 * (1 / 2 : ℝ) ^ r) *
                (∑ γ, ‖fourierCoeff F γ‖)) :=
              Finset.sum_le_sum hterm
          _ = (B'.card : ℝ) * ((ν + 2 * (1 / 2 : ℝ) ^ r) *
                (∑ γ, ‖fourierCoeff F γ‖)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcardR.ne', one_mul]

/-- Spectral mass of the difference convolution
`μ_{A1} ∘ μ_{A2}` (as `convExp` with reflected second density):
`∑_γ |F̂(γ)| ≤ |G| / √(|A1| |A2|)`. -/
theorem sum_norm_fourierCoeff_convExp_reflect_le {A1 A2 : Finset G}
    (h1 : A1.Nonempty) (h2 : A2.Nonempty) :
    (∑ γ, ‖fourierCoeff (convExp (densityOfSubset A1)
      (fun z => densityOfSubset A2 (-z))) γ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) := by
  have hDreal : ∀ z, densityOfSubset A2 z =
      (((densityOfSubset A2 z).re : ℝ) : ℂ) := fun z => by
    rw [densityOfSubset_eq_card_mul_probDensity]
    simp
  have hnormγ : ∀ γ : AddChar G ℂ,
      ‖fourierCoeff (convExp (densityOfSubset A1)
        (fun z => densityOfSubset A2 (-z))) γ‖ =
        ‖fourierCoeff (densityOfSubset A1) γ‖ *
          ‖fourierCoeff (densityOfSubset A2) γ‖ := by
    intro γ
    rw [fourierCoeff_convExp, norm_mul, norm_fourierCoeff_reflect hDreal γ]
  rw [Finset.sum_congr rfl (fun γ _ => hnormγ γ)]
  exact sum_norm_mul_norm_fourier_le h1 h2

/-- Variation bound for the smoothed convolution
`μ_X^{*r} * (μ_{A1} ∘ μ_{A2})` averaged over the closeness Bohr
set `B' = Bohr(Γ ∪ Δ, ρ'')`, with `Δ` from the clean Chang--Sanders
theorem at threshold `1/2`. -/
theorem norm_avg_convExp_reflect_sub_le {Γ Δ : Finset (AddChar G ℂ)}
    {ρ'' ν : ℝ} {X A1 A2 : Finset G} (hν : 0 ≤ ν) (hρ''nn : 0 ≤ ρ'')
    (hclose : ∀ γ ∈ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν)
    (hXne : X.Nonempty) (hA1ne : A1.Nonempty)
    (hA2ne : A2.Nonempty) {r : ℕ} {x : G} :
    ‖(((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
        (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            (x + t)) -
      convExp (iterConv (densityOfSubset X) r)
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) *
        ((Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ))) := by
  have hoff : ∀ γ ∉ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1 / 2 := by
    intro γ hγ
    have hnot : ¬ (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖ :=
      fun h => hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, h⟩)
    exact le_of_lt (not_le.mp hnot)
  have hvar0 := norm_avg_sub_translate_conv_iter_le_of_close (G := G) (r := r)
    (μX := densityOfSubset X)
    (F := convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
    (B' := bohrSet (Γ ∪ Δ) ρ'') hν ⟨0, zero_mem_bohrSet hρ''nn⟩
    (fun γ => norm_fourierCoeff_densityOfSubset_le_one hXne γ) hclose hoff (x := x)
  convert hvar0.trans (mul_le_mul_of_nonneg_left
    (sum_norm_fourierCoeff_convExp_reflect_le hA1ne hA2ne)
    (add_nonneg hν (by positivity))) using 1

/-- Pointwise discharge of `a5_smoothed_lower_of_fourier`: given
Beker's inputs `hd` (defect mass from (10)), `hc` (pointwise
factor), `hpair` (pairing lower bound at `x`), closeness at
threshold `1/2`, and the budgets `hsum`/`hK`, the averaged
smoothed convolution at `x` is at least `1 + ε/2`. -/
theorem a5_smoothed_lower_pointwise {ε d c ν a : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 < a)
    (hd : 1 - ε / 8 ≤ d) (hc : 1 + 3 * ε / 4 ≤ c)
    {Γ Δ : Finset (AddChar G ℂ)} {ρ'' : ℝ} {X A1 A2 : Finset G}
    (hν : 0 ≤ ν) (hρ''nn : 0 ≤ ρ'')
    (hclose : ∀ γ ∈ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν)
    (hXne : X.Nonempty) (hA1ne : A1.Nonempty)
    (hA2ne : A2.Nonempty) {r : ℕ} {x : G}
    (hpair : d * c ≤ (convExp (iterConv (densityOfSubset X) r)
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re)
    (hsum : ν + 2 * (1 / 2 : ℝ) ^ r ≤ ε * a / 32)
    (hK : (Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) ≤
      1 / a) :
    1 + ε / 2 ≤ ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
      (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
        convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
          (x + t))).re := by
  classical
  have hvar : |((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
        (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            (x + t))).re -
      (convExp (iterConv (densityOfSubset X) r)
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re| ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) *
        ((Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ))) := by
    have h1 : |((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
            convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              (x + t))).re -
        (convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
          x).re| ≤
        ‖(((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t)) -
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x‖ := by
      have h2 : ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re -
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re =
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t)) -
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re := by
        rw [Complex.sub_re]
      rw [h2]
      exact Complex.abs_re_le_norm _
    exact le_trans h1
      (norm_avg_convExp_reflect_sub_le hν hρ''nn hclose hXne hA1ne hA2ne)
  refine a5_smoothed_lower_of_fourier
    (smoothed := ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
      (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
        convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
          (x + t))).re)
    (pairing := (convExp (iterConv (densityOfSubset X) r)
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re)
    (δ := 2 * (1 / 2 : ℝ) ^ r)
    (K := (Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)))
    hε0 hε1 ha ?_ hd hc hpair hvar hsum hK
  positivity

/-- For every `ν > 0` there is a depth `r` with `2 * (1/2)^r ≤ ν`
(take `r > log₂(2/ν)`). -/
theorem exists_nat_two_mul_half_pow_le {ν : ℝ} (hν : 0 < ν) :
    ∃ r : ℕ, 2 * (1 / 2 : ℝ) ^ r ≤ ν := by
  obtain ⟨r, hr⟩ := exists_nat_gt (Real.logb 2 (2 / ν))
  refine ⟨r, ?_⟩
  have h2r : (2 : ℝ) / ν < (2 : ℝ) ^ r := by
    calc (2 : ℝ) / ν = (2 : ℝ) ^ (Real.logb 2 (2 / ν)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ < (2 : ℝ) ^ (r : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr
      _ = (2 : ℝ) ^ r := by rw [Real.rpow_natCast]
  have h2 : (2 : ℝ) ≤ ν * (2 : ℝ) ^ r := by
    have h := mul_lt_mul_of_pos_left h2r hν
    rw [mul_div_cancel₀ _ hν.ne'] at h
    exact le_of_lt h
  calc 2 * (1 / 2 : ℝ) ^ r = 2 / (2 : ℝ) ^ r := by
        rw [div_pow, one_pow, mul_one_div]
    _ ≤ ν := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
        exact h2

/-- Numeric discharge of `a5_smoothed_lower_of_fourier` with
Beker's budgets: `a = √(α₁α₂)`, `K = 1/a`, pairing scaled by
`μ(B) = |B|/|G|`.  Given Beker's inputs `hd`, `hc`, `hpair`
(scaled pairing lower bound at `x`), closeness at threshold
`1/2` with `ν = ε√(α₁α₂)/64`, and depth `r` with
`2·2^{−r} ≤ ν`, the `μ(B)`-scaled averaged smoothed convolution
at `x` is at least `1 + ε/2`. -/
theorem a5_smoothed_lower_numeric {ε d c : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hd : 1 - ε / 8 ≤ d) (hc : 1 + 3 * ε / 4 ≤ c)
    {Bfin X A1 A2 : Finset G} (hBne : Bfin.Nonempty)
    (hA1B : A1 ⊆ Bfin) (hA2B : A2 ⊆ Bfin)
    (hXne : X.Nonempty) (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    {Γ Δ : Finset (AddChar G ℂ)} {ρ'' : ℝ}
    (hρ''nn : 0 ≤ ρ'')
    {ν : ℝ} {r : ℕ} {x : G}
    (hνeq : ν = ε * Real.sqrt
      (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64)
    (hclose : ∀ γ ∈ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ν)
    (hpair : d * c ≤ ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
      (convExp (iterConv (densityOfSubset X) r)
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re) :
    1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
      ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
        (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            (x + t))).re := by
  classical
  have hBcardpos : (0 : ℝ) < (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hA1cardpos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1ne
  have hA2cardpos : (0 : ℝ) < (A2.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA2ne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set a : ℝ := Real.sqrt
    (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ)))
    with hadef
  have hapos : 0 < a := by
    rw [hadef]
    refine Real.sqrt_pos.mpr ?_
    positivity
  have hνnn : 0 ≤ ν := by
    rw [hνeq]
    positivity
  have hsqrtα : a = Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) / (Bfin.card : ℝ) := by
    rw [hadef, div_mul_div_comm, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self hBcardpos.le]
  have hKeq : (Fintype.card G : ℝ) /
        Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) =
      ((Bfin.card : ℝ) / (Fintype.card G : ℝ))⁻¹ * (1 / a) := by
    rw [hsqrtα]
    field_simp [hBcardpos.ne', hGpos.ne',
      (Real.sqrt_pos.mpr (mul_pos hA1cardpos hA2cardpos)).ne']
  have hvar : |((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
        ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
            convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              (x + t))).re -
      ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
        (convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re| ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (1 / a) := by
    have h1 := norm_avg_convExp_reflect_sub_le (r := r) (x := x) hνnn hρ''nn
      hclose hXne hA1ne hA2ne
    have hscale : (0 : ℝ) ≤ (Bfin.card : ℝ) / (Fintype.card G : ℝ) :=
      div_nonneg hBcardpos.le hGpos.le
    have h2 : |((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
            convExp (iterConv (densityOfSubset X) r)
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
              (x + t))).re -
        (convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re| ≤
        (ν + 2 * (1 / 2 : ℝ) ^ r) *
          ((Fintype.card G : ℝ) / Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ))) := by
      have h3 : ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re -
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re =
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t)) -
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re := by
        rw [Complex.sub_re]
      rw [h3]
      exact le_trans (Complex.abs_re_le_norm _) h1
    have h4 : |((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re -
        ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re| =
        ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
          |((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re -
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hscale]
    rw [h4]
    calc ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
          |((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
              convExp (iterConv (densityOfSubset X) r)
                (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
                (x + t))).re -
          (convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            x).re|
        ≤ ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
            ((ν + 2 * (1 / 2 : ℝ) ^ r) *
              ((Fintype.card G : ℝ) /
                Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)))) :=
          mul_le_mul_of_nonneg_left h2 hscale
      _ = (ν + 2 * (1 / 2 : ℝ) ^ r) * (1 / a) := by
          rw [hKeq]
          field_simp [hGpos.ne']
  have hsum : ν + 2 * (1 / 2 : ℝ) ^ r ≤ ε * a / 32 := by
    have h1 : ν + 2 * (1 / 2 : ℝ) ^ r ≤ 2 * ν := by linarith [hrν]
    have h2 : (2 : ℝ) * ν = ε * a / 32 := by
      rw [hνeq, hadef]
      field_simp
      ring
    linarith [h1, h2]
  exact a5_smoothed_lower_of_fourier hε0 hε1 hapos
    (by positivity : (0 : ℝ) ≤ (1 / a)) hd hc hpair hvar hsum (le_refl _)

/-- The tuple-averaged good mass equals `1` minus the real part
of the convolution pairing. -/
theorem defect_mass_eq_pairing {X D Q A1 : Finset G} (hX : X.Nonempty)
    (hA1 : A1.Nonempty) {r : ℕ} :
    (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ *
          ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)))) =
      1 - ((((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
        convExp (iterConv (densityOfSubset X) r)
          (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x))).re := by
  classical
  have hA1cardne : ((A1.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA1).ne'
  have hsum1 : (∑ tt : Fin r → G,
      productWeight (fun _ : Fin r => probDensity X) tt) = 1 :=
    sum_productWeight_probDensity hX r
  have hterm : ∀ tt : Fin r → G,
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)) =
        1 - ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) := by
    intro tt
    rw [Finset.sum_sub_distrib]
    have hconst : (∑ _x ∈ A1, (1 : ℝ)) = (A1.card : ℝ) := by
      simp [Finset.sum_const]
    rw [hconst]
    field_simp [hA1cardne]
  have h1 : (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ *
          ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j)))) =
      1 - (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j))) := by
    rw [Finset.sum_congr rfl (fun tt _ => by rw [hterm tt]; ring :
      ∀ tt ∈ (Finset.univ : Finset (Fin r → G)),
        productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ *
            ∑ x ∈ A1, (1 - samplerF D Q (x + ∑ j, tt j))) =
          productWeight (fun _ : Fin r => probDensity X) tt -
            productWeight (fun _ : Fin r => probDensity X) tt *
              (((A1.card : ℝ))⁻¹ *
                ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j)))]
    rw [Finset.sum_sub_distrib, hsum1]
  have h2 := tuple_avg_samplerF_eq_pairing (D := D) (Q := Q) (A1 := A1) hX (r := r)
  have h3 : ((((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
        convExp (iterConv (densityOfSubset X) r)
          (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x))).re =
      (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j))) := by
    rw [← h2]
    simp
  rw [h1, h3]

/-- Instantiated numeric discharge: `hd` is now supplied by the
defect bound (10) through `defect_mass_eq_pairing`; the remaining
Beker inputs are the pointwise factor `hc` and the scaled pairing
lower bound `hpair` at `x`. -/
theorem a5_smoothed_lower_numeric_inst {ε c : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : 1 + 3 * ε / 4 ≤ c)
    {Bfin X A1 A2 : Finset G} (hBne : Bfin.Nonempty)
    (hA1B : A1 ⊆ Bfin) (hA2B : A2 ⊆ Bfin)
    (hXne : X.Nonempty) (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    {Γ Δ : Finset (AddChar G ℂ)} {ρ'' : ℝ}
    (hρ''nn : 0 ≤ ρ'')
    {ν : ℝ} {r : ℕ} {x : G}
    (hνeq : ν = ε * Real.sqrt
      (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64)
    (hclose : ∀ γ ∈ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ν)
    {D Q : Finset G}
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8)
    (hpair : (1 - ((((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
        convExp (iterConv (densityOfSubset X) r)
          (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x))).re) * c ≤
      ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
        (convExp (iterConv (densityOfSubset X) r)
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))) x).re) :
    1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
      ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
        (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'',
          convExp (iterConv (densityOfSubset X) r)
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)))
            (x + t))).re := by
  have hd : 1 - ε / 8 ≤ 1 - ((((A1.card : ℂ))⁻¹ * ∑ x ∈ A1,
        convExp (iterConv (densityOfSubset X) r)
          (fun z => ((samplerF D Q (-z) : ℝ) : ℂ)) (-x))).re := by
    have h1 := defect_mass_ge hXne hA1ne hiter
    rw [defect_mass_eq_pairing hXne hA1ne] at h1
    exact h1
  exact a5_smoothed_lower_numeric hε0 hε1 hd hc hBne hA1B hA2B hXne hA1ne
    hA2ne hρ''nn hνeq hclose hrν hpair

/-- Ratio bound: `|B#| / |A1| ≤ exp(⌈log(2/α₁)⌉₊)` when
`|B#| ≤ 2|B₁|` and `α₁ = |A1| / |B₁|`. -/
theorem card_ratio_le_exp_ceil_log {B1 Bsharp A1 : Finset G}
    (hB1 : B1.Nonempty) (hA1 : A1.Nonempty)
    (hBsharp_le : (Bsharp.card : ℝ) ≤ 2 * (B1.card : ℝ)) :
    ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤
      Real.exp (⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊) := by
  have hA1pos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1
  have hB1pos : (0 : ℝ) < (B1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB1
  have hαpos : (0 : ℝ) < (A1.card : ℝ) / (B1.card : ℝ) :=
    div_pos hA1pos hB1pos
  have h1 : ((Bsharp.card : ℝ) / (A1.card : ℝ)) ≤
      2 / ((A1.card : ℝ) / (B1.card : ℝ)) := by
    rw [div_le_iff₀ hA1pos]
    calc (Bsharp.card : ℝ) ≤ 2 * (B1.card : ℝ) := hBsharp_le
      _ = (2 / ((A1.card : ℝ) / (B1.card : ℝ))) * (A1.card : ℝ) := by
          field_simp [hB1pos.ne', hA1pos.ne']
  refine le_trans h1 ?_
  calc (2 : ℝ) / ((A1.card : ℝ) / (B1.card : ℝ))
      = Real.exp (Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊) :=
        Real.exp_le_exp.mpr (Nat.le_ceil _)

/-- Growth factor at the audit's `u = 1/(100r)`:
`((1+u)/(1-u))^r ≤ 3/2`. -/
theorem pow_one_add_div_le_three_half {r : ℕ} (hr : 1 ≤ r) :
    (((1 + 1 / (100 * (r : ℝ))) / (1 - 1 / (100 * (r : ℝ))))) ^ r ≤ 3 / 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set u : ℝ := 1 / (100 * (r : ℝ)) with hudef
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [hudef]
    have h1 : (1 : ℝ) / (100 * (r : ℝ)) ≤ 1 / 100 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith [hr1]
    linarith [h1]
  have h1u : (0 : ℝ) < 1 - u := by linarith [hu1]
  have hqeq : (1 + u) / (1 - u) = 1 + 2 * u / (1 - u) := by
    have h2 : (1 : ℝ) + u = (1 - u) + 2 * u := by ring
    rw [h2, add_div, div_self h1u.ne']
  have hqle : (1 + u) / (1 - u) ≤ Real.exp (2 * u / (1 - u)) := by
    rw [hqeq]
    have h := Real.add_one_le_exp (2 * u / (1 - u))
    linarith [h]
  have harg : (r : ℝ) * (2 * u / (1 - u)) ≤ 1 / 25 := by
    have hru : (r : ℝ) * u = 1 / 100 := by
      rw [hudef]
      field_simp [hrpos.ne']
    have heq : (r : ℝ) * (2 * u / (1 - u)) = 1 / (50 * (1 - u)) := by
      have h2 : (r : ℝ) * (2 * u / (1 - u)) = 2 * ((r : ℝ) * u) / (1 - u) := by
        ring
      rw [h2, hru]
      rw [div_eq_div_iff h1u.ne'
        (mul_pos (by norm_num : (0 : ℝ) < 50) h1u).ne']
      ring
    rw [heq]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [hu1]
  have hexp25 : Real.exp (1 / 25 : ℝ) ≤ 3 / 2 := by
    have h := Real.add_one_le_exp (-(1 / 25 : ℝ))
    rw [Real.exp_neg] at h
    have hpos : (0 : ℝ) < 1 - 1 / 25 := by norm_num
    have hle : Real.exp (1 / 25 : ℝ) ≤ (1 - 1 / 25 : ℝ)⁻¹ := by
      have h2 : (1 - 1 / 25 : ℝ) ≤ (Real.exp (1 / 25 : ℝ))⁻¹ := by
        linarith [h]
      rw [show (1 - 1 / 25 : ℝ)⁻¹ = 1 / (1 - 1 / 25) by simp only [one_div],
        le_div_iff₀ hpos]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1 / 25 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (1 / 25 : ℝ)).ne'] at h3
      linarith [h3]
    refine le_trans hle ?_
    norm_num
  calc (((1 + u) / (1 - u))) ^ r
      ≤ (Real.exp (2 * u / (1 - u))) ^ r :=
        pow_le_pow_left₀ (by positivity) hqle r
    _ = Real.exp ((r : ℝ) * (2 * u / (1 - u))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (1 / 25 : ℝ) := Real.exp_le_exp.mpr harg
    _ ≤ 3 / 2 := hexp25

/-- Per-tuple bound (9) with the audit's concrete parameters
`u = 1/(100r)`, `ζ = ε/(1000r)`, `p₀ = ⌈log(2/α₁)⌉₊`. -/
theorem avg_samplerF_sum_le_of_a5 {m : ℕ} {D Q B1 Bsharp A1 : Finset G}
    (hB1 : B1.Nonempty) (hA1B1 : A1 ⊆ B1)
    (hBsharp_le : (Bsharp.card : ℝ) ≤ 2 * (B1.card : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε)
    {r : ℕ} (hr : 1 ≤ r)
    {b : Fin m → G} {s0 : G} {T : Finset G} (hs0T : s0 ∈ T)
    (hA1 : A1.Nonempty) (hBsharp : Bsharp.Nonempty)
    (hgood : ∀ s ∈ T, ((Bsharp.card : ℝ))⁻¹ *
      ∑ x ∈ Bsharp, (samplerE m (1 / (100 * (r : ℝ))) D Q
        (fun j => b j - s) x) ^ ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊ ≤
        (ε / (1000 * (r : ℝ))) ^ ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊)
    (hsub : ∀ tt : Fin r → G, (∀ j, tt j ∈ T.image (· - s0)) →
      ∀ j ≤ r, A1.image
        (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
          Bsharp)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q x ≤ ε / 16)
    {tt : Fin r → G} (htt : ∀ j, tt j ∈ T.image (· - s0)) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF D Q (x + ∑ j, tt j) ≤ ε / 8 := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hB1pos : (0 : ℝ) < (B1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB1
  have hA1pos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1
  have hαle : (A1.card : ℝ) / (B1.card : ℝ) ≤ 1 := by
    rw [div_le_one hB1pos]
    exact_mod_cast Finset.card_le_card hA1B1
  have hp0 : ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊ ≠ 0 := by
    have hαpos : (0 : ℝ) < (A1.card : ℝ) / (B1.card : ℝ) :=
      div_pos hA1pos hB1pos
    have hlogpos : 0 < Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ))) := by
      refine Real.log_pos ?_
      rw [one_lt_div hαpos]
      linarith [hαle]
    exact (Nat.ceil_pos.mpr hlogpos).ne'
  have hu0 : (0 : ℝ) ≤ 1 / (100 * (r : ℝ)) := by positivity
  have hu1 : 1 / (100 * (r : ℝ)) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) / (100 * (r : ℝ)) ≤ 1 / 100 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith [hr1]
    linarith [h1]
  have hζnn : 0 ≤ ε / (1000 * (r : ℝ)) :=
    div_nonneg hε (by positivity)
  exact avg_samplerF_sum_le (u := 1 / (100 * (r : ℝ)))
    (ζ := ε / (1000 * (r : ℝ)))
    (p := ⌈Real.log (2 / ((A1.card : ℝ) / (B1.card : ℝ)))⌉₊)
    hu0 hu1 hp0 hr hε rfl hζnn (pow_one_add_div_le_three_half hr) hs0T hA1
    hBsharp (card_ratio_le_exp_ceil_log hB1 hA1 hBsharp_le) hgood htt
    (hsub tt htt) hF0

/-- Initial average identity (2): averaging `samplerF` with
`D = -A2` over `A1` is the `A1 × A2` average of `1_Q(x - y)`. -/
theorem avg_samplerF_eq_pairing {A1 A2 Q : Finset G} (hA1 : A1.Nonempty)
    (hA2 : A2.Nonempty) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF (A2.image Neg.neg) Q x =
      ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
        ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) := by
  classical
  have hperk : ∀ x : G, samplerF (A2.image Neg.neg) Q x =
      ((A2.card : ℝ))⁻¹ * ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) := by
    intro x
    unfold samplerF
    have hcardimg : (A2.image Neg.neg).card = A2.card :=
      Finset.card_image_of_injective _ (Equiv.neg G).injective
    calc (∑ a, probDensity (A2.image Neg.neg) a *
          (if x + a ∈ Q then (1 : ℝ) else 0))
        = ∑ a ∈ A2.image Neg.neg, ((A2.card : ℝ))⁻¹ *
            (if x + a ∈ Q then (1 : ℝ) else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ _)
            (fun a _ ha => by rw [probDensity_of_notMem ha, zero_mul])]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [probDensity_of_mem ha, hcardimg]
      _ = ∑ y ∈ A2, ((A2.card : ℝ))⁻¹ *
            (if x - y ∈ Q then (1 : ℝ) else 0) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [sub_eq_add_neg]
          · intro u _ v _ huv
            exact (Equiv.neg G).injective huv
      _ = ((A2.card : ℝ))⁻¹ *
            ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
  calc ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF (A2.image Neg.neg) Q x
      = ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          ((A2.card : ℝ))⁻¹ * ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ => hperk x
    _ = ∑ x ∈ A1, ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc]
    _ = ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum]

/-- Partial sums of elements of a Bohr set stay in the widened
Bohr set. -/
theorem partial_sum_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ0 : ℝ}
    {r : ℕ} {t : ℕ → G} (ht : ∀ j < r, t j ∈ bohrSet Γ ρ0) :
    ∀ j ≤ r, (∑ i ∈ Finset.range j, t i) ∈ bohrSet Γ ((j : ℝ) * ρ0) := by
  intro j hj
  have h := sum_mem_bohrSet (s := Finset.range j) (x := t) (ρ := ρ0)
    (fun i hi => ht i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj))
  rwa [Finset.card_range] at h

/-- Partial translates of `A1` by Bohr-set shifts stay in `B#`
when `A1` plus the widened Bohr set is contained in `B#` (audit
inclusion (3), abstract form). -/
theorem image_add_partial_subset_bohr {A1 Bsharp : Finset G}
    {Γ0 : Finset (AddChar G ℂ)} {ρ0 : ℝ} (hρ0nn : 0 ≤ ρ0)
    {r : ℕ} {t : ℕ → G}
    (ht : ∀ j < r, t j ∈ bohrSet Γ0 ρ0)
    (h3 : ∀ a ∈ A1, ∀ u ∈ bohrSet Γ0 ((2 * (r : ℝ)) * ρ0), a + u ∈ Bsharp) :
    ∀ j ≤ r, A1.image (· + ∑ i ∈ Finset.range j, t i) ⊆ Bsharp := by
  intro j hj y hy
  obtain ⟨x, hxA1, rfl⟩ := Finset.mem_image.mp hy
  refine h3 x hxA1 _ ?_
  refine bohrSet_mono ?_ (partial_sum_mem_bohrSet ht j hj)
  have hle : (j : ℝ) ≤ 2 * (r : ℝ) := by
    have h1 : j ≤ 2 * r := le_trans hj (Nat.le_mul_of_pos_left r (by norm_num))
    exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right hle hρ0nn

/-- Regularity upper dilate bound, unpacked. -/
theorem card_bohrSet_one_add_le {Γ : Finset (AddChar G ℂ)} {ρ θ : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hθ0 : 0 < θ)
    (hθle : θ ≤ 1 / (100 * (Γ.card : ℝ))) :
    ((bohrSet Γ ((1 + θ) * ρ)).card : ℝ) ≤
      (1 + 100 * θ * (Γ.card : ℝ)) * ((bohrSet Γ ρ).card : ℝ) :=
  (hreg θ hθ0 hθle).2

/-- Dilate by `1 + θ` with `θ ≤ 1/(100d)` at most doubles the
Bohr set (regularity).  The case `d = 0` is vacuous. -/
theorem card_bohrSet_one_add_le_two {Γ : Finset (AddChar G ℂ)} {ρ θ : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hθ0 : 0 < θ)
    (hθle : θ ≤ 1 / (100 * (Γ.card : ℝ))) :
    ((bohrSet Γ ((1 + θ) * ρ)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ).card : ℝ) := by
  by_cases hd0 : Γ.card = 0
  · exfalso
    simp [hd0] at hθle
    linarith [hθle, hθ0]
  · have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hd0
    have h100 : 100 * θ * (Γ.card : ℝ) ≤ 1 := by
      have h1 : θ * (100 * (Γ.card : ℝ)) ≤ 1 := by
        have h2 : θ * (100 * (Γ.card : ℝ)) ≤
            (1 / (100 * (Γ.card : ℝ))) * (100 * (Γ.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hθle (by positivity)
        rwa [one_div_mul_cancel (by positivity : (100 * (Γ.card : ℝ)) ≠ 0)] at h2
      linarith [h1]
    refine le_trans (card_bohrSet_one_add_le hreg hθ0 hθle) ?_
    have h4 : (1 + 100 * θ * (Γ.card : ℝ)) ≤ 2 := by linarith [h100]
    exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)

/-- Sumset bound from (3): if `D ⊆ Bohr(Γ,ρ₂)` and `B₀` is the
`lam`-dilate with `lam ≤ 1/(100d)` at a regular `Bohr(Γ,ρ₂)`, then
`|D + B₀| ≤ 2|Bohr(Γ,ρ₂)|`. -/
theorem card_image_add_bohr_le_two {Γ : Finset (AddChar G ℂ)} {ρ2 lam : ℝ}
    (hρ2nn : 0 ≤ ρ2) (hreg : IsRegularBohr Γ ρ2)
    (hlam0 : 0 < lam) (hlamle : lam ≤ 1 / (100 * (Γ.card : ℝ)))
    {D : Finset G} (hD : D ⊆ bohrSet Γ ρ2) :
    (((D ×ˢ bohrSet Γ (lam * ρ2)).image (fun q => q.1 + q.2)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ2).card : ℝ) := by
  classical
  have hsub : (D ×ˢ bohrSet Γ (lam * ρ2)).image (fun q => q.1 + q.2) ⊆
      bohrSet Γ ((1 + lam) * ρ2) := by
    intro y hy
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨haD, hbB⟩ := Finset.mem_product.mp hab
    have heq : (1 + lam) * ρ2 = ρ2 + lam * ρ2 := by ring
    rw [heq]
    exact add_mem_bohrSet (hD haD) hbB
  have hcardR : (((D ×ˢ bohrSet Γ (lam * ρ2)).image
      (fun q => q.1 + q.2)).card : ℝ) ≤
      ((bohrSet Γ ((1 + lam) * ρ2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hcardR (card_bohrSet_one_add_le_two hreg hlam0 hlamle)

/-- Width wrapper for `A1 + 2rB₀ ⊆ B#`: adding elements of two
Bohr sets lands in the widened Bohr set when widths add up. -/
theorem add_mem_bohrSet_of_le {Γ : Finset (AddChar G ℂ)} {ρ1 ρ2' θ : ℝ}
    {a u : G} (ha : a ∈ bohrSet Γ ρ1) (hu : u ∈ bohrSet Γ ρ2')
    (h : ρ1 + ρ2' ≤ (1 + θ) * ρ1) :
    a + u ∈ bohrSet Γ ((1 + θ) * ρ1) :=
  bohrSet_mono h (add_mem_bohrSet ha hu)

/-- Width arithmetic for inclusion (3): if `ρ₂ ≤ θρ₁` and
`lam ≤ c₂/(rd)` with `2c₂ ≤ d`, then
`ρ₁ + 2r(lam·ρ₂) ≤ (1+θ)ρ₁`, i.e. `A'_1 + 2rB₀ ⊆ B#` at the
level of widths. -/
theorem width_add_le {ρ1 ρ2 lam θ c2 d : ℝ} {r : ℕ}
    (hρ1 : 0 < ρ1) (hθ : 0 ≤ θ) (hlamnn : 0 ≤ lam)
    (hρ2 : ρ2 ≤ θ * ρ1) (hlam : lam ≤ c2 / ((r : ℝ) * d))
    (hr : 0 < (r : ℝ)) (hd : 0 < d) (hc2 : 2 * c2 ≤ d) :
    ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 := by
  have h1 : 2 * (r : ℝ) * (lam * ρ2) ≤ θ * ρ1 := by
    have h2r : 2 * (r : ℝ) * lam ≤ 1 := by
      calc 2 * (r : ℝ) * lam ≤ 2 * (r : ℝ) * (c2 / ((r : ℝ) * d)) :=
            mul_le_mul_of_nonneg_left hlam (by positivity)
        _ = 2 * c2 / d := by
            field_simp [hr.ne', hd.ne']
        _ ≤ 1 := by
            rw [div_le_one hd]
            exact hc2
    calc 2 * (r : ℝ) * (lam * ρ2) = (2 * (r : ℝ) * lam) * ρ2 := by ring
      _ ≤ (2 * (r : ℝ) * lam) * (θ * ρ1) :=
          mul_le_mul_of_nonneg_left hρ2 (by positivity)
      _ ≤ θ * ρ1 := by
          have h3 := mul_le_mul_of_nonneg_right h2r
            (mul_nonneg hθ hρ1.le)
          linarith [h3]
  linarith [h1]

/-- The exceptional set `S` from Beker A.5: points where the
original convolution `μ_{A1} ∘ μ_{A2}` is pointwise high, at
least `(1 + 3ε/4) μ(B)` in real part. -/
noncomputable def goodSet (Bfin A1 A2 : Finset G) (ε : ℝ) : Finset G :=
  Finset.univ.filter (fun x =>
    (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) ≤
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re)

/-- Pointwise factor on `S`: at `x ∈ S`, the scaled convolution
value is at least `1 + 3ε/4` (the `hc` input, in `μ(B)` units). -/
theorem one_add_three_eps_div_four_le_of_mem_goodSet {Bfin A1 A2 : Finset G}
    {ε : ℝ} (hB : (0 : ℝ) < (Bfin.card : ℝ) / (Fintype.card G : ℝ))
    {x : G} (hx : x ∈ goodSet Bfin A1 A2 ε) :
    1 + 3 * ε / 4 ≤
      ((Bfin.card : ℝ) / (Fintype.card G : ℝ))⁻¹ *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re := by
  have h1 : (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) ≤
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re :=
    (Finset.mem_filter.mp hx).2
  rw [le_inv_mul_iff₀ hB]
  linarith [h1]

/-- Weighted variation bound: averaging the pointwise translate
variation against a sub-probability weight `w` preserves the bound
(triangle inequality for finite sums). -/
theorem norm_weighted_variation_le {f : G → ℂ} {B' : Finset G} {Kbound : ℝ}
    (hK0 : 0 ≤ Kbound)
    (hvar : ∀ x : G, ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t)) - f x‖ ≤
      Kbound)
    {w : G → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) ≤ 1) :
    ‖(∑ x, (w x : ℂ) * (((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t))) -
      (∑ x, (w x : ℂ) * f x)‖ ≤ Kbound := by
  have hdiff : (∑ x, (w x : ℂ) * (((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t))) -
        (∑ x, (w x : ℂ) * f x) =
      ∑ x, (w x : ℂ) * ((((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t)) - f x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hdiff]
  refine le_trans (norm_sum_le _ _) ?_
  calc (∑ x, ‖(w x : ℂ) * ((((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t)) - f x)‖)
      = ∑ x, w x * ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B', f (x + t)) - f x‖ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hw0 x)]
    _ ≤ ∑ x, w x * Kbound :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hvar x) (hw0 x)
    _ = (∑ x, w x) * Kbound := (Finset.sum_mul ..).symm
    _ ≤ Kbound := by
        have h := mul_le_mul_of_nonneg_right hw1 hK0
        linarith [h]

/-- Unsmoothed pairing identity: the `A1`-average of
`1 - samplerF(-A2, Sᶜ)` is the double average of `1_S(x - y)`,
i.e. `⟨μ_{A1} ∘ μ_{A2}, 1_S⟩`. -/
theorem avg_one_sub_samplerF_eq_pairing {A1 A2 S : Finset G}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) x) =
      ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
        ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
  classical
  have hperk : ∀ x : G, 1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) x =
      ((A2.card : ℝ))⁻¹ * ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
    intro x
    have h1 : 1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) x =
        ∑ a, probDensity (A2.image Neg.neg) a *
          (if x + a ∈ S then (1 : ℝ) else 0) := by
      have hDne : (A2.image Neg.neg).Nonempty := hA2.image _
      have h3 := samplerF_add_avg_indicator_compl (D := A2.image Neg.neg)
        (S := S) hDne x
      linarith [h3]
    rw [h1]
    have hcardimg : (A2.image Neg.neg).card = A2.card :=
      Finset.card_image_of_injective _ (Equiv.neg G).injective
    calc (∑ a, probDensity (A2.image Neg.neg) a *
          (if x + a ∈ S then (1 : ℝ) else 0))
        = ∑ a ∈ A2.image Neg.neg, ((A2.card : ℝ))⁻¹ *
            (if x + a ∈ S then (1 : ℝ) else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ _)
            (fun a _ ha => by rw [probDensity_of_notMem ha, zero_mul])]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [probDensity_of_mem ha, hcardimg]
      _ = ∑ y ∈ A2, ((A2.card : ℝ))⁻¹ *
            (if x - y ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [sub_eq_add_neg]
          · intro u _ v _ huv
            exact (Equiv.neg G).injective huv
      _ = ((A2.card : ℝ))⁻¹ *
            ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
  calc ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) x)
      = ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          ((A2.card : ℝ))⁻¹ * ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun x _ => hperk x
    _ = ∑ x ∈ A1, ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc]
    _ = ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum]

/-- Weighted pairing bound: if `F ≥ c₀μB` on `S` (real part,
`F ≥ 0` everywhere) and the weight `w` puts mass at least `m` on
`S`, then `∑ x, w x * (F x).re ≥ c₀μB·m`. -/
theorem weighted_pairing_ge {F : G → ℂ} {S : Finset G} {μB c0 m : ℝ}
    (hμB : 0 ≤ μB) (hc0 : 0 ≤ c0)
    (hFnn : ∀ y, 0 ≤ (F y).re) (hS : ∀ y ∈ S, c0 * μB ≤ (F y).re)
    {w : G → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hwmass : m ≤ ∑ x, w x * (if x ∈ S then (1 : ℝ) else 0)) :
    c0 * μB * m ≤ ∑ x, w x * (F x).re := by
  calc c0 * μB * m
      ≤ c0 * μB * (∑ x, w x * (if x ∈ S then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left hwmass (mul_nonneg hc0 hμB)
    _ = ∑ x, w x * (if x ∈ S then c0 * μB else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ S <;> simp only [hx, if_true, if_false, mul_one,
          mul_zero] <;> ring
    _ ≤ ∑ x, w x * (F x).re := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ S
        · simp only [hx, if_true]
          exact mul_le_mul_of_nonneg_left (hS x hx) (hw0 x)
        · simp only [hx, if_false, mul_zero]
          exact mul_nonneg (hw0 x) (hFnn x)

/-- Per-point complement identity: `1 - samplerF(-A2, Sᶜ)(z)` is
the `A2`-average of `1_S(z - y)`. -/
theorem one_sub_samplerF_eq {A2 S : Finset G} (hA2 : A2.Nonempty) (z : G) :
    1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) z =
      ∑ y, probDensity A2 y * (if z - y ∈ S then (1 : ℝ) else 0) := by
  classical
  have hcardimg : (A2.image Neg.neg).card = A2.card :=
    Finset.card_image_of_injective _ (Equiv.neg G).injective
  have hDne : (A2.image Neg.neg).Nonempty := hA2.image _
  have h3 := samplerF_add_avg_indicator_compl (D := A2.image Neg.neg)
    (S := S) hDne z
  have h1 : 1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) z =
      ∑ a, probDensity (A2.image Neg.neg) a *
        (if z + a ∈ S then (1 : ℝ) else 0) := by
    linarith [h3]
  rw [h1]
  calc (∑ a, probDensity (A2.image Neg.neg) a *
        (if z + a ∈ S then (1 : ℝ) else 0))
      = ∑ a ∈ A2.image Neg.neg, ((A2.card : ℝ))⁻¹ *
          (if z + a ∈ S then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)
          (fun a _ ha => by rw [probDensity_of_notMem ha, zero_mul])]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [probDensity_of_mem ha, hcardimg]
    _ = ∑ y ∈ A2, ((A2.card : ℝ))⁻¹ *
          (if z - y ∈ S then (1 : ℝ) else 0) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [sub_eq_add_neg]
        · intro u _ v _ huv
          exact (Equiv.neg G).injective huv
    _ = ∑ y ∈ A2, probDensity A2 y * (if z - y ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [probDensity_of_mem hy]
    _ = ∑ y, probDensity A2 y * (if z - y ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_subset (Finset.subset_univ A2)
          (fun y _ hy => by rw [probDensity_of_notMem hy, zero_mul])

/-- Smoothed mass on `S`: the `μ_X^r * μ_{A1} ∘ μ_{A2}` density
puts mass at least `1 - ε/8` on `S`, from the defect bound (10). -/
theorem smoothed_mass_ge {X A1 A2 S : Finset G} (hX : X.Nonempty)
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) {r : ℕ} {ε : ℝ}
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
        ε / 8) :
    1 - ε / 8 ≤ ∑ x : G,
      (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (∑ y : G, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
        (if x ∈ S then (1 : ℝ) else 0) := by
  classical
  have hmass_eq : (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j)))) =
      ∑ x : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt *
            (∑ y : G, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
          (if x ∈ S then (1 : ℝ) else 0) := by
    calc (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j))))
        = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
            (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
              ∑ y, probDensity A2 y *
                (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun tt _ => ?_
          congr 1
          congr 1
          exact Finset.sum_congr rfl fun x _ => one_sub_samplerF_eq hA2 _
      _ = ∑ tt : Fin r → G, ∑ y : G, ∑ x : G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              (probDensity A2 y * probDensity A1 x *
                (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun tt _ => ?_
          calc productWeight (fun _ : Fin r => probDensity X) tt *
                (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
                  ∑ y, probDensity A2 y *
                    (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0))
              = ∑ x ∈ A1, ∑ y : G,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [probDensity_of_mem hx]
                ring
            _ = ∑ y : G, ∑ x ∈ A1,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
                exact Finset.sum_comm
            _ = ∑ y : G, ∑ x : G,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                exact Finset.sum_subset (Finset.subset_univ A1)
                  (fun x _ hx => by rw [probDensity_of_notMem hx]; simp)
      _ = ∑ x : G, ∑ tt : Fin r → G, ∑ y : G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              (probDensity A2 y * probDensity A1 x *
                (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
          calc (∑ tt : Fin r → G, ∑ y : G, ∑ x : G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 x *
                    (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)))
              = ∑ y : G, ∑ tt : Fin r → G, ∑ x : G,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) :=
                Finset.sum_comm
            _ = ∑ y : G, ∑ x : G, ∑ tt : Fin r → G,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
                refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
            _ = ∑ x : G, ∑ y : G, ∑ tt : Fin r → G,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) :=
                Finset.sum_comm
            _ = ∑ x : G, ∑ tt : Fin r → G, ∑ y : G,
                  productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 x *
                      (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
                exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ tt : Fin r → G, ∑ x : G, ∑ y : G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              (probDensity A2 y * probDensity A1 x *
                (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) :=
        Finset.sum_comm
      _ = ∑ tt : Fin r → G, ∑ y : G,
            (productWeight (fun _ : Fin r => probDensity X) tt *
              probDensity A2 y) *
              (∑ x : G, probDensity A1 x *
                (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun tt _ => ?_
        calc (∑ x : G, ∑ y : G,
              productWeight (fun _ : Fin r => probDensity X) tt *
                (probDensity A2 y * probDensity A1 x *
                  (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)))
            = ∑ y : G, ∑ x : G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 x *
                    (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) :=
              Finset.sum_comm
          _ = ∑ y : G,
                (productWeight (fun _ : Fin r => probDensity X) tt *
                  probDensity A2 y) *
                  (∑ x : G, probDensity A1 x *
                    (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ tt : Fin r → G, ∑ y : G,
            (productWeight (fun _ : Fin r => probDensity X) tt *
              probDensity A2 y) *
              (∑ z : G, probDensity A1 (z + y - ∑ j, tt j) *
                (if z ∈ S then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun tt _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        calc (∑ x : G, probDensity A1 x *
              (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0))
            = ∑ x : G, (fun z => probDensity A1 (z - (∑ j, tt j - y)) *
                (if z ∈ S then (1 : ℝ) else 0)) (x + (∑ j, tt j - y)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              show probDensity A1 x *
                  (if x + ∑ j, tt j - y ∈ S then (1 : ℝ) else 0) =
                probDensity A1 (x + (∑ j, tt j - y) - (∑ j, tt j - y)) *
                  (if x + (∑ j, tt j - y) ∈ S then (1 : ℝ) else 0)
              rw [add_sub_cancel_right x (∑ j, tt j - y),
                show x + ∑ j, tt j - y = x + (∑ j, tt j - y) by abel]
          _ = ∑ z : G, probDensity A1 (z - (∑ j, tt j - y)) *
                (if z ∈ S then (1 : ℝ) else 0) :=
              Equiv.sum_comp (Equiv.addRight (∑ j, tt j - y))
                (fun z => probDensity A1 (z - (∑ j, tt j - y)) *
                  (if z ∈ S then (1 : ℝ) else 0))
          _ = ∑ z : G, probDensity A1 (z + y - ∑ j, tt j) *
                (if z ∈ S then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [show z - (∑ j, tt j - y) = z + y - ∑ j, tt j by abel]
      _ = ∑ z : G, ∑ tt : Fin r → G, ∑ y : G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              (probDensity A2 y * probDensity A1 (z + y - ∑ j, tt j) *
                (if z ∈ S then (1 : ℝ) else 0)) := by
        calc (∑ tt : Fin r → G, ∑ y : G,
              (productWeight (fun _ : Fin r => probDensity X) tt *
                probDensity A2 y) *
                (∑ z : G, probDensity A1 (z + y - ∑ j, tt j) *
                  (if z ∈ S then (1 : ℝ) else 0)))
            = ∑ tt : Fin r → G, ∑ y : G, ∑ z : G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 (z + y - ∑ j, tt j) *
                    (if z ∈ S then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl fun tt _ => ?_
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ => by ring
          _ = ∑ y : G, ∑ tt : Fin r → G, ∑ z : G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 (z + y - ∑ j, tt j) *
                    (if z ∈ S then (1 : ℝ) else 0)) :=
              Finset.sum_comm
          _ = ∑ y : G, ∑ z : G, ∑ tt : Fin r → G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 (z + y - ∑ j, tt j) *
                    (if z ∈ S then (1 : ℝ) else 0)) := by
              exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ z : G, ∑ y : G, ∑ tt : Fin r → G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 (z + y - ∑ j, tt j) *
                    (if z ∈ S then (1 : ℝ) else 0)) :=
              Finset.sum_comm
          _ = ∑ z : G, ∑ tt : Fin r → G, ∑ y : G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (probDensity A2 y * probDensity A1 (z + y - ∑ j, tt j) *
                    (if z ∈ S then (1 : ℝ) else 0)) := by
              exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ x : G, (∑ tt : Fin r → G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              (∑ y : G, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
            (if x ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc (∑ tt : Fin r → G, ∑ y : G,
              productWeight (fun _ : Fin r => probDensity X) tt *
                (probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j) *
                  (if x ∈ S then (1 : ℝ) else 0)))
            = ∑ tt : Fin r → G,
                (productWeight (fun _ : Fin r => probDensity X) tt *
                  (∑ y : G, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
                  (if x ∈ S then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun tt _ => ?_
              calc (∑ y : G, productWeight (fun _ : Fin r => probDensity X) tt *
                    (probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j) *
                      (if x ∈ S then (1 : ℝ) else 0)))
                  = ∑ y : G, (productWeight (fun _ : Fin r => probDensity X) tt *
                      (probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
                      (if x ∈ S then (1 : ℝ) else 0) :=
                    Finset.sum_congr rfl fun y _ => by ring
                _ = (∑ y : G, productWeight (fun _ : Fin r => probDensity X) tt *
                      (probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
                      (if x ∈ S then (1 : ℝ) else 0) :=
                    (Finset.sum_mul ..).symm
                _ = (productWeight (fun _ : Fin r => probDensity X) tt *
                      (∑ y : G, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
                      (if x ∈ S then (1 : ℝ) else 0) := by
                    rw [Finset.mul_sum]
          _ = (∑ tt : Fin r → G,
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (∑ y : G, probDensity A2 y * probDensity A1 (x + y - ∑ j, tt j))) *
                (if x ∈ S then (1 : ℝ) else 0) :=
              (Finset.sum_mul ..).symm
  have h1 := defect_mass_ge hX hA1 hiter
  rwa [hmass_eq] at h1

/-- Iterated convolution as a tuple average (reflected form). -/
theorem convExp_iter_eq_tuple_avg {X : Finset G} (hX : X.Nonempty)
    {F : G → ℂ} (r : ℕ) (x : G) :
    convExp (iterConv (densityOfSubset X) r) F x =
      ∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (x - ∑ j, tt j) := by
  have h := tuple_avg_eq_convExp_reflect (F := fun z => F (-z)) hX r (-x)
  rw [show (fun z => (fun w => F (-w)) (-z)) = F from
    funext fun z => by show F (-(-z)) = F z; rw [neg_neg]] at h
  rw [neg_neg] at h
  rw [← h]
  refine Finset.sum_congr rfl fun tt _ => ?_
  congr 1
  congr 1
  congr 1
  abel

/-- Smoothed pairing lower bound: expanding the smoothed
convolution by tuples and applying `weighted_pairing_ge` to the
reflected-translate weight `w'`. -/
theorem smoothed_pairing_ge {X : Finset G} (hX : X.Nonempty)
    {S : Finset G} {μB c0 : ℝ} (hμB : 0 ≤ μB) (hc0 : 0 ≤ c0)
    {F : G → ℂ} (hFnn : ∀ y, 0 ≤ (F y).re)
    (hS : ∀ y ∈ S, c0 * μB ≤ (F y).re)
    {w : G → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    {r : ℕ} {m : ℝ}
    (hwmass : m ≤ ∑ y, (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt * w (y + ∑ j, tt j)) *
      (if y ∈ S then (1 : ℝ) else 0)) :
    c0 * μB * m ≤ ∑ x, w x * (convExp (iterConv (densityOfSubset X) r) F x).re := by
  classical
  have hexpand : ∀ x : G, (convExp (iterConv (densityOfSubset X) r) F x).re =
      ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (F (x - ∑ j, tt j)).re := by
    intro x
    rw [convExp_iter_eq_tuple_avg hX r x]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : (∑ x, w x * (convExp (iterConv (densityOfSubset X) r) F x).re) =
      ∑ y, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * w (y + ∑ j, tt j)) *
        (F y).re := by
    calc (∑ x, w x * (convExp (iterConv (densityOfSubset X) r) F x).re)
        = ∑ x, ∑ tt : Fin r → G,
            (w x * productWeight (fun _ : Fin r => probDensity X) tt) *
              (F (x - ∑ j, tt j)).re := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hexpand x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun tt _ => by ring
      _ = ∑ tt : Fin r → G, ∑ x : G,
            (w x * productWeight (fun _ : Fin r => probDensity X) tt) *
              (F (x - ∑ j, tt j)).re :=
          Finset.sum_comm
      _ = ∑ tt : Fin r → G, ∑ y : G,
            (productWeight (fun _ : Fin r => probDensity X) tt *
              w (y + ∑ j, tt j)) * (F y).re := by
          refine Finset.sum_congr rfl fun tt _ => ?_
          calc (∑ x : G, (w x * productWeight (fun _ : Fin r => probDensity X) tt) *
                (F (x - ∑ j, tt j)).re)
              = ∑ x : G, (fun z => (w (z + ∑ j, tt j) *
                    productWeight (fun _ : Fin r => probDensity X) tt) *
                  (F z).re) (x - ∑ j, tt j) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                show (w x * productWeight (fun _ : Fin r => probDensity X) tt) *
                    (F (x - ∑ j, tt j)).re =
                  (w (x - ∑ j, tt j + ∑ j, tt j) *
                    productWeight (fun _ : Fin r => probDensity X) tt) *
                    (F (x - ∑ j, tt j)).re
                rw [sub_add_cancel]
            _ = ∑ z : G, (w (z + ∑ j, tt j) *
                  productWeight (fun _ : Fin r => probDensity X) tt) *
                  (F z).re :=
                Equiv.sum_comp (Equiv.subRight (∑ j, tt j))
                  (fun z => (w (z + ∑ j, tt j) *
                    productWeight (fun _ : Fin r => probDensity X) tt) *
                    (F z).re)
            _ = ∑ y : G, (productWeight (fun _ : Fin r => probDensity X) tt *
                  w (y + ∑ j, tt j)) * (F y).re :=
                Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y, (∑ tt : Fin r → G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              w (y + ∑ j, tt j)) * (F y).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
  rw [h1]
  refine weighted_pairing_ge hμB hc0 hFnn hS ?_ hwmass
  intro y
  exact Finset.sum_nonneg fun tt _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => probDensity_nonneg X _)
      (hw0 _)

/-- The difference convolution `μ_{A1} ∘ μ_{A2}` is real and
nonnegative. -/
theorem re_convExp_density_nonneg {A1 A2 : Finset G} (y : G) :
    0 ≤ (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
  have hreal : ∀ (A : Finset G) (z : G),
      0 ≤ (densityOfSubset A z).re ∧ (densityOfSubset A z).im = 0 := by
    intro A z
    rw [densityOfSubset_eq_card_mul_probDensity]
    have hcast2 : ((Fintype.card G : ℂ)) * ((probDensity A z : ℝ) : ℂ) =
        (((Fintype.card G : ℝ) * probDensity A z : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hcast2]
    constructor
    · simp only [Complex.ofReal_re]
      exact mul_nonneg (Nat.cast_nonneg _) (probDensity_nonneg A z)
    · simp
  obtain ⟨h1r, h1i⟩ := hreal A1 y
  unfold convExp
  rw [Complex.mul_re]
  have hsumre : (∑ a, densityOfSubset A1 a *
        densityOfSubset A2 (-(y - a))).re =
      ∑ a, (densityOfSubset A1 a).re * (densityOfSubset A2 (-(y - a))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨h2r, h2i⟩ := hreal A2 (-(y - a))
    obtain ⟨h3r, h3i⟩ := hreal A1 a
    simp [Complex.mul_re, h3i, h2i]
  rw [hsumre]
  have hcast : (((Fintype.card G : ℂ))⁻¹).re = ((Fintype.card G : ℝ))⁻¹ ∧
      (((Fintype.card G : ℂ))⁻¹).im = 0 := by simp
  rw [hcast.1, hcast.2, zero_mul, sub_zero]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun a _ => ?_
  obtain ⟨h2r, -⟩ := hreal A2 (-(y - a))
  obtain ⟨h3r, -⟩ := hreal A1 a
  exact mul_nonneg h3r h2r

/-- Beker-form smoothed pairing bound: the `μ_{A1}∘μ_{A2}`-weighted
tuple-smoothed pairing against `1_S` is at least
`(1+3ε/4)μ(B)(1-ε/8)`, from the pointwise factor on `S` and the
defect bound (10). -/
theorem pairing_Beker_ge {X A1 A2 S Bfin : Finset G}
    (hX : X.Nonempty) (hA1 : A1.Nonempty) (hA2 : A2.Nonempty)
    {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
        ε / 8)
    (hS : ∀ y ∈ S, (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) ≤
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) :
    (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) * (1 - ε / 8) ≤
      ∑ x : G, (∑ y : G, probDensity A2 y * probDensity A1 (x + y)) *
        (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
            (x + ∑ j, tt j)).re) := by
  classical
  have hμB : (0 : ℝ) ≤ (Bfin.card : ℝ) / (Fintype.card G : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc0 : (0 : ℝ) ≤ 1 + 3 * ε / 4 := by linarith [hε]
  set wμ : G → ℝ := fun z => ∑ y' : G, probDensity A2 y' * probDensity A1 (z + y')
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y' _ =>
      mul_nonneg (probDensity_nonneg A2 y') (probDensity_nonneg A1 _)
  have hmass : 1 - ε / 8 ≤ ∑ y : G,
      (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        wμ (y - ∑ j, tt j)) * (if y ∈ S then (1 : ℝ) else 0) := by
    have hmass_eq : (∑ y : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
          (if y ∈ S then (1 : ℝ) else 0)) =
        ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j))) := by
      calc (∑ y : G, (∑ tt : Fin r → G,
              productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
              (if y ∈ S then (1 : ℝ) else 0))
          = ∑ tt : Fin r → G, ∑ y : G,
              (productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
                (if y ∈ S then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun tt _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ tt : Fin r → G, ∑ x : G,
              productWeight (fun _ : Fin r => probDensity X) tt *
                (wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            have hcomp := Equiv.sum_comp (Equiv.subRight (∑ j, tt j))
              (fun z => productWeight (fun _ : Fin r => probDensity X) tt *
                (wμ z * (if z + ∑ j, tt j ∈ S then (1 : ℝ) else 0)))
            rw [← hcomp]
            refine Finset.sum_congr rfl fun y _ => ?_
            show (productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
                  (if y ∈ S then (1 : ℝ) else 0) =
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (wμ (y - ∑ j, tt j) *
                    (if (y - ∑ j, tt j) + ∑ j, tt j ∈ S then (1 : ℝ) else 0))
            rw [sub_add_cancel]
            ring
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (∑ x : G, wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (∑ y' : G, ∑ u : G, probDensity A2 y' * probDensity A1 u *
                (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            congr 1
            calc (∑ x : G, wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0))
                = ∑ x : G, ∑ y' : G, probDensity A2 y' *
                    (probDensity A1 (x + y') *
                      (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  show wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0) =
                    ∑ y' : G, probDensity A2 y' * (probDensity A1 (x + y') *
                      (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0))
                  rw [hwμdef]
                  simp only [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun y' _ => by ring
              _ = ∑ y' : G, ∑ x : G, probDensity A2 y' *
                    (probDensity A1 (x + y') *
                      (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) :=
                  Finset.sum_comm
              _ = ∑ y' : G, ∑ u : G, probDensity A2 y' *
                    (probDensity A1 u *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl fun y' _ => ?_
                  have hcomp := Equiv.sum_comp (Equiv.addRight y')
                    (fun u => probDensity A2 y' * (probDensity A1 u *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)))
                  rw [← hcomp]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  show probDensity A2 y' * (probDensity A1 (x + y') *
                        (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) =
                      probDensity A2 y' * (probDensity A1 (x + y') *
                        (if x + y' + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0))
                  congr 2
                  congr 1
                  congr 1
                  abel
              _ = ∑ y' : G, ∑ u : G, probDensity A2 y' * probDensity A1 u *
                    (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0) :=
                  Finset.sum_congr rfl fun y' _ =>
                    Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
                ∑ y' : G, probDensity A2 y' *
                  (if x + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            congr 1
            calc (∑ y' : G, ∑ u : G, probDensity A2 y' * probDensity A1 u *
                  (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0))
                = ∑ u : G, probDensity A1 u *
                    (∑ y' : G, probDensity A2 y' *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun y' _ => by ring
              _ = ∑ u ∈ A1, ((A1.card : ℝ))⁻¹ *
                    (∑ y' : G, probDensity A2 y' *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  rw [← Finset.sum_subset (Finset.subset_univ A1)
                    (fun u _ hu => by rw [probDensity_of_notMem hu]; simp)]
                  refine Finset.sum_congr rfl fun u hu => ?_
                  rw [probDensity_of_mem hu]
              _ = ((A1.card : ℝ))⁻¹ * ∑ u ∈ A1,
                    (∑ y' : G, probDensity A2 y' *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  rw [Finset.mul_sum]
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
                (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j))) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            congr 1
            congr 1
            exact Finset.sum_congr rfl fun x _ => (one_sub_samplerF_eq hA2 _).symm
    rw [hmass_eq]
    exact defect_mass_ge hX hA1 hiter
  have hexpand : (∑ x : G, wμ x *
        (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
            (x + ∑ j, tt j)).re)) =
      ∑ y : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
    calc (∑ x : G, wμ x *
          (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
              (x + ∑ j, tt j)).re))
        = ∑ tt : Fin r → G, ∑ x : G,
            (wμ x * productWeight (fun _ : Fin r => probDensity X) tt) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun tt _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ tt : Fin r → G, ∑ y : G,
            (productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
          refine Finset.sum_congr rfl fun tt _ => ?_
          have hcomp := Equiv.sum_comp (Equiv.addRight (∑ j, tt j))
            (fun z => (productWeight (fun _ : Fin r => probDensity X) tt *
              wμ (z - ∑ j, tt j)) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) z).re)
          rw [← hcomp]
          refine Finset.sum_congr rfl fun x _ => ?_
          show (wμ x * productWeight (fun _ : Fin r => probDensity X) tt) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re =
            (productWeight (fun _ : Fin r => probDensity X) tt *
              wμ (x + ∑ j, tt j - ∑ j, tt j)) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re
          rw [add_sub_cancel_right]
          ring
      _ = ∑ y : G, (∑ tt : Fin r → G,
            productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
  have hgoal : (∑ x : G, wμ x *
        (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
            (x + ∑ j, tt j)).re)) =
      ∑ y : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re :=
    hexpand
  show (1 + 3 * ε / 4) * ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) * (1 - ε / 8) ≤
    ∑ x : G, wμ x * (∑ tt : Fin r → G,
      productWeight (fun _ : Fin r => probDensity X) tt *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
          (x + ∑ j, tt j)).re)
  rw [hgoal]
  refine weighted_pairing_ge hμB hc0 (fun y => re_convExp_density_nonneg y) hS ?_ hmass
  intro y
  exact Finset.sum_nonneg fun tt _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => probDensity_nonneg X _) (hwμnn _)

/-- The tuple-smoothed pairing function in convolution form:
`∑_{tt} pw_X(tt) F∘(x + ∑tt) = convExp (iterConv μ_X r) (F∘∘neg) (-x)`. -/
theorem tuple_avg_eq_convExp_reflect_neg {X : Finset G} (hX : X.Nonempty)
    {F : G → ℂ} (r : ℕ) (x : G) :
    (∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (x + ∑ j, tt j)) =
      convExp (iterConv (densityOfSubset X) r) (fun z => F (-z)) (-x) :=
  tuple_avg_eq_convExp_reflect hX r x

/-- Averaged variation bound for the tuple-smoothed pairing
function: averaging over translates by `t ∈ B'` changes it by at
most `(ν + 2·2^{−r})∑‖F̂‖`, where `F` is the unsmoothed function
and closeness holds on the `1/2`-spectrum of `μ_X`. -/
theorem norm_avg_tuple_variation_le {X : Finset G} (hX : X.Nonempty)
    {ν : ℝ} {B' : Finset G} {Spec : Finset (AddChar G ℂ)}
    (hν : 0 ≤ ν) (hB'ne : B'.Nonempty) (hB'neg : ∀ t ∈ B', -t ∈ B')
    (hμX : ∀ γ, ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1)
    (hclose : ∀ γ ∈ Spec, ∀ t ∈ B', ‖γ t - 1‖ ≤ ν)
    (hoff : ∀ γ ∉ Spec, ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1 / 2)
    {F : G → ℂ} (hFreal : ∀ z, F z = (((F z).re : ℝ) : ℂ))
    {r : ℕ} {x : G} :
    ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B',
        (∑ tt : Fin r → G,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            F (x + t + ∑ j, tt j))) -
      (∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (x + ∑ j, tt j))‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
  classical
  have hB'neg_eq : B'.image Neg.neg = B' := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hB'neg t ht
    · intro hy
      exact Finset.mem_image.mpr ⟨-y, hB'neg y hy, neg_neg y⟩
  have hG : ∀ z : G, (∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (z + ∑ j, tt j)) =
      convExp (iterConv (densityOfSubset X) r) (fun w => F (-w)) (-z) :=
    fun z => tuple_avg_eq_convExp_reflect hX r z
  have hsumneg : ∀ φ : G → ℂ, (∑ t ∈ B', φ (-t)) = ∑ t ∈ B', φ t := by
    intro φ
    calc (∑ t ∈ B', φ (-t))
        = ∑ t ∈ B'.image Neg.neg, φ t :=
          (Finset.sum_image (fun u _ v _ huv => (Equiv.neg G).injective huv)).symm
      _ = ∑ t ∈ B', φ t := by rw [hB'neg_eq]
  have hvar := norm_avg_sub_translate_conv_iter_le_of_close
    (μX := densityOfSubset X) (F := fun w => F (-w)) (B' := B') (Spec := Spec) (r := r)
    hν hB'ne hμX hclose hoff (x := -x)
  have hspec : (∑ γ, ‖fourierCoeff (fun w => F (-w)) γ‖) =
      ∑ γ, ‖fourierCoeff F γ‖ :=
    Finset.sum_congr rfl fun γ _ => norm_fourierCoeff_reflect hFreal γ
  rw [hspec] at hvar
  have hsumtuple : (∑ t ∈ B', (∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (x + t + ∑ j, tt j))) =
      ∑ t ∈ B', convExp (iterConv (densityOfSubset X) r)
        (fun w => F (-w)) (-x + t) := by
    calc (∑ t ∈ B', (∑ tt : Fin r → G,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            F (x + t + ∑ j, tt j)))
        = ∑ t ∈ B', convExp (iterConv (densityOfSubset X) r)
            (fun w => F (-w)) (-x + -t) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hG (x + t)]
          congr 1
          abel
      _ = ∑ t ∈ B', convExp (iterConv (densityOfSubset X) r)
            (fun w => F (-w)) (-x + t) :=
          hsumneg (fun z => convExp (iterConv (densityOfSubset X) r)
            (fun w => F (-w)) (-x + z))
  calc ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B',
        (∑ tt : Fin r → G,
          ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
            F (x + t + ∑ j, tt j))) -
      (∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (x + ∑ j, tt j))‖
      = ‖(((B'.card : ℂ))⁻¹ * ∑ t ∈ B',
          convExp (iterConv (densityOfSubset X) r) (fun w => F (-w)) (-x + t)) -
        convExp (iterConv (densityOfSubset X) r) (fun w => F (-w)) (-x)‖ := by
        rw [hsumtuple, hG x]
    _ ≤ (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := hvar

/-- Beker-form smoothed pairing bound: the `μ_{A1}∘μ_{A2}`-weighted
tuple-smoothed pairing against `1_S` is at least
`(1+3ε/4)μ(B)(1-ε/8)`, from the pointwise factor on `S` and the
defect bound (10). -/
theorem pairing_Beker_ge_gen {X A1 A2 S : Finset G} {μB : ℝ} (hμB : 0 ≤ μB)
    (hX : X.Nonempty) (hA1 : A1.Nonempty) (hA2 : A2.Nonempty)
    {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
        ε / 8)
    (hS : ∀ y ∈ S, (1 + 3 * ε / 4) * μB ≤
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) :
    (1 + 3 * ε / 4) * μB * (1 - ε / 8) ≤
      ∑ x : G, (∑ y : G, probDensity A2 y * probDensity A1 (x + y)) *
        (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
            (x + ∑ j, tt j)).re) := by
  classical
  have hc0 : (0 : ℝ) ≤ 1 + 3 * ε / 4 := by linarith [hε]
  set wμ : G → ℝ := fun z => ∑ y' : G, probDensity A2 y' * probDensity A1 (z + y')
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y' _ =>
      mul_nonneg (probDensity_nonneg A2 y') (probDensity_nonneg A1 _)
  have hmass : 1 - ε / 8 ≤ ∑ y : G,
      (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        wμ (y - ∑ j, tt j)) * (if y ∈ S then (1 : ℝ) else 0) := by
    have hmass_eq : (∑ y : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
          (if y ∈ S then (1 : ℝ) else 0)) =
        ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
            (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j))) := by
      calc (∑ y : G, (∑ tt : Fin r → G,
              productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
              (if y ∈ S then (1 : ℝ) else 0))
          = ∑ tt : Fin r → G, ∑ y : G,
              (productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
                (if y ∈ S then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun tt _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ tt : Fin r → G, ∑ x : G,
              productWeight (fun _ : Fin r => probDensity X) tt *
                (wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            have hcomp := Equiv.sum_comp (Equiv.subRight (∑ j, tt j))
              (fun z => productWeight (fun _ : Fin r => probDensity X) tt *
                (wμ z * (if z + ∑ j, tt j ∈ S then (1 : ℝ) else 0)))
            rw [← hcomp]
            refine Finset.sum_congr rfl fun y _ => ?_
            show (productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
                  (if y ∈ S then (1 : ℝ) else 0) =
                productWeight (fun _ : Fin r => probDensity X) tt *
                  (wμ (y - ∑ j, tt j) *
                    (if (y - ∑ j, tt j) + ∑ j, tt j ∈ S then (1 : ℝ) else 0))
            rw [sub_add_cancel]
            ring
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (∑ x : G, wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (∑ y' : G, ∑ u : G, probDensity A2 y' * probDensity A1 u *
                (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            congr 1
            calc (∑ x : G, wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0))
                = ∑ x : G, ∑ y' : G, probDensity A2 y' *
                    (probDensity A1 (x + y') *
                      (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  show wμ x * (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0) =
                    ∑ y' : G, probDensity A2 y' * (probDensity A1 (x + y') *
                      (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0))
                  rw [hwμdef]
                  simp only [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun y' _ => by ring
              _ = ∑ y' : G, ∑ x : G, probDensity A2 y' *
                    (probDensity A1 (x + y') *
                      (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) :=
                  Finset.sum_comm
              _ = ∑ y' : G, ∑ u : G, probDensity A2 y' *
                    (probDensity A1 u *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  refine Finset.sum_congr rfl fun y' _ => ?_
                  have hcomp := Equiv.sum_comp (Equiv.addRight y')
                    (fun u => probDensity A2 y' * (probDensity A1 u *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)))
                  rw [← hcomp]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  show probDensity A2 y' * (probDensity A1 (x + y') *
                        (if x + ∑ j, tt j ∈ S then (1 : ℝ) else 0)) =
                      probDensity A2 y' * (probDensity A1 (x + y') *
                        (if x + y' + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0))
                  congr 2
                  congr 1
                  congr 1
                  abel
              _ = ∑ y' : G, ∑ u : G, probDensity A2 y' * probDensity A1 u *
                    (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0) :=
                  Finset.sum_congr rfl fun y' _ =>
                    Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
                ∑ y' : G, probDensity A2 y' *
                  (if x + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            congr 1
            calc (∑ y' : G, ∑ u : G, probDensity A2 y' * probDensity A1 u *
                  (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0))
                = ∑ u : G, probDensity A1 u *
                    (∑ y' : G, probDensity A2 y' *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun y' _ => by ring
              _ = ∑ u ∈ A1, ((A1.card : ℝ))⁻¹ *
                    (∑ y' : G, probDensity A2 y' *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  rw [← Finset.sum_subset (Finset.subset_univ A1)
                    (fun u _ hu => by rw [probDensity_of_notMem hu]; simp)]
                  refine Finset.sum_congr rfl fun u hu => ?_
                  rw [probDensity_of_mem hu]
              _ = ((A1.card : ℝ))⁻¹ * ∑ u ∈ A1,
                    (∑ y' : G, probDensity A2 y' *
                      (if u + ∑ j, tt j - y' ∈ S then (1 : ℝ) else 0)) := by
                  rw [Finset.mul_sum]
        _ = ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
              (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
                (1 - samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j))) := by
            refine Finset.sum_congr rfl fun tt _ => ?_
            congr 1
            congr 1
            exact Finset.sum_congr rfl fun x _ => (one_sub_samplerF_eq hA2 _).symm
    rw [hmass_eq]
    exact defect_mass_ge hX hA1 hiter
  have hexpand : (∑ x : G, wμ x *
        (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
            (x + ∑ j, tt j)).re)) =
      ∑ y : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
    calc (∑ x : G, wμ x *
          (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
              (x + ∑ j, tt j)).re))
        = ∑ tt : Fin r → G, ∑ x : G,
            (wμ x * productWeight (fun _ : Fin r => probDensity X) tt) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun tt _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ tt : Fin r → G, ∑ y : G,
            (productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
          refine Finset.sum_congr rfl fun tt _ => ?_
          have hcomp := Equiv.sum_comp (Equiv.addRight (∑ j, tt j))
            (fun z => (productWeight (fun _ : Fin r => probDensity X) tt *
              wμ (z - ∑ j, tt j)) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) z).re)
          rw [← hcomp]
          refine Finset.sum_congr rfl fun x _ => ?_
          show (wμ x * productWeight (fun _ : Fin r => probDensity X) tt) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re =
            (productWeight (fun _ : Fin r => probDensity X) tt *
              wμ (x + ∑ j, tt j - ∑ j, tt j)) *
              (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + ∑ j, tt j)).re
          rw [add_sub_cancel_right]
          ring
      _ = ∑ y : G, (∑ tt : Fin r → G,
            productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
            (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
  have hgoal : (∑ x : G, wμ x *
        (∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
          (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
            (x + ∑ j, tt j)).re)) =
      ∑ y : G, (∑ tt : Fin r → G,
          productWeight (fun _ : Fin r => probDensity X) tt * wμ (y - ∑ j, tt j)) *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re :=
    hexpand
  show (1 + 3 * ε / 4) * μB * (1 - ε / 8) ≤
    ∑ x : G, wμ x * (∑ tt : Fin r → G,
      productWeight (fun _ : Fin r => probDensity X) tt *
        (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
          (x + ∑ j, tt j)).re)
  rw [hgoal]
  refine weighted_pairing_ge hμB hc0 (fun y => re_convExp_density_nonneg y) hS ?_ hmass
  intro y
  exact Finset.sum_nonneg fun tt _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => probDensity_nonneg X _) (hwμnn _)

/-- The difference convolution `μ_{A1} ∘ μ_{A2}` is real-valued. -/
theorem convExp_density_reflect_isReal {A1 A2 : Finset G} (z : G) :
    convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z =
      (((convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z).re : ℝ) : ℂ) := by
  have him : ∀ (A : Finset G) (w : G), (densityOfSubset A w).im = 0 := fun A w => by
    rw [densityOfSubset_eq_card_mul_probDensity]
    simp
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    unfold convExp
    simp [Complex.mul_im, him]

/-- Averaged discharge of the A.5 interface: with the pointwise
factor at the `μ(B)⁻¹` scale, the `μ_{A1}∘μ_{A2}`-weighted,
tuple-smoothed pairing, averaged over translates by the closeness
Bohr set, is at least `1 + ε/2` after the `μ(B)` scaling. -/
theorem a5_smoothed_lower_averaged {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {Bfin X A1 A2 S : Finset G} (hBne : Bfin.Nonempty)
    (hXne : X.Nonempty) (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    {Γ Δ : Finset (AddChar G ℂ)} {ρ'' : ℝ} (hρ''nn : 0 ≤ ρ'')
    {ν : ℝ} {r : ℕ}
    (hνeq : ν = ε * Real.sqrt
      (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) / 64)
    (hclose : ∀ γ ∈ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ν)
    (hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ X) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤ ε / 8)
    (hS : ∀ y ∈ S, (1 + 3 * ε / 4) *
        (((Bfin.card : ℝ) / (Fintype.card G : ℝ)))⁻¹ ≤
      (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) y).re) :
    1 + ε / 2 ≤ ((Bfin.card : ℝ) / (Fintype.card G : ℝ)) *
      (∑ x : G, (((∑ y : G, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
        ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → G,
            ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
              convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + t + ∑ j, tt j))))).re := by
  classical
  set F : G → ℂ := convExp (densityOfSubset A1)
    (fun z => densityOfSubset A2 (-z)) with hFdef
  set f : G → ℂ := fun x => ∑ tt : Fin r → G,
    ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
      F (x + ∑ j, tt j) with hfdef
  set wμ : G → ℝ := fun x => ∑ y : G, probDensity A2 y * probDensity A1 (x + y)
    with hwμdef
  set μB : ℝ := (Bfin.card : ℝ) / (Fintype.card G : ℝ) with hμBdef
  set a : ℝ := Real.sqrt
    (((A1.card : ℝ) / (Bfin.card : ℝ)) * ((A2.card : ℝ) / (Bfin.card : ℝ))) with hadef
  have hBcardpos : (0 : ℝ) < (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hA1cardpos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1ne
  have hA2cardpos : (0 : ℝ) < (A2.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA2ne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hμBpos : 0 < μB := div_pos hBcardpos hGpos
  have hapos : 0 < a := by
    rw [hadef]
    exact Real.sqrt_pos.mpr (by positivity)
  have hνnn : 0 ≤ ν := by
    rw [hνeq]
    exact div_nonneg (mul_nonneg hε0 hapos.le) (by norm_num)
  have hδnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ r := by positivity
  have hνδnn : (0 : ℝ) ≤ ν + 2 * (1 / 2 : ℝ) ^ r := add_nonneg hνnn hδnn
  have hwμnn : ∀ x, 0 ≤ wμ x := fun x =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : (∑ x, wμ x) = 1 := by
    calc (∑ x, wμ x)
        = ∑ y, ∑ x, probDensity A2 y * probDensity A1 (x + y) := Finset.sum_comm
      _ = ∑ y, probDensity A2 y * (∑ x, probDensity A1 (x + y)) := by
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
      _ = ∑ y, probDensity A2 y * 1 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hinner : (∑ x, probDensity A1 (x + y)) = 1 :=
            (Equiv.sum_comp (Equiv.addRight y) (probDensity A1)).trans
              (sum_probDensity hA1ne)
          rw [hinner]
      _ = 1 := by simp [sum_probDensity hA2ne]
  have hfre : ∀ x, (f x).re =
      ∑ tt : Fin r → G, productWeight (fun _ : Fin r => probDensity X) tt *
        (F (x + ∑ j, tt j)).re := by
    intro x
    show (∑ tt : Fin r → G,
        ((productWeight (fun _ : Fin r => probDensity X) tt : ℝ) : ℂ) *
          F (x + ∑ j, tt j)).re = _
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hpairC : (∑ x, ((wμ x : ℝ) : ℂ) * f x).re =
      ∑ x, wμ x * (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt *
          (F (x + ∑ j, tt j)).re) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcast : (((wμ x : ℝ) : ℂ) * f x).re = wμ x * (f x).re := by simp
    rw [hcast, hfre x]
  have hBeker : (1 + 3 * ε / 4) * μB⁻¹ * (1 - ε / 8) ≤
      ∑ x, wμ x * (∑ tt : Fin r → G,
        productWeight (fun _ : Fin r => probDensity X) tt *
          (F (x + ∑ j, tt j)).re) :=
    pairing_Beker_ge_gen (inv_nonneg.mpr hμBpos.le) hXne hA1ne hA2ne hε0 hiter hS
  have hpair_lb : (1 - ε / 8) * (1 + 3 * ε / 4) ≤
      μB * (∑ x, ((wμ x : ℝ) : ℂ) * f x).re := by
    rw [hpairC]
    calc (1 - ε / 8) * (1 + 3 * ε / 4)
        = μB * ((1 + 3 * ε / 4) * μB⁻¹ * (1 - ε / 8)) := by
          field_simp [hμBpos.ne']
      _ ≤ μB * (∑ x, wμ x * (∑ tt : Fin r → G,
            productWeight (fun _ : Fin r => probDensity X) tt *
              (F (x + ∑ j, tt j)).re)) :=
          mul_le_mul_of_nonneg_left hBeker hμBpos.le
  have hoff : ∀ γ ∉ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖),
      ‖fourierCoeff (densityOfSubset X) γ‖ ≤ 1 / 2 := by
    intro γ hγ
    have hnot : ¬ (1 / 2 : ℝ) ≤ ‖fourierCoeff (densityOfSubset X) γ‖ :=
      fun h => hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, h⟩)
    exact le_of_lt (not_le.mp hnot)
  have hvar_pt : ∀ x : G,
      ‖(((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)) - f x‖ ≤
        (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) := by
    intro x
    exact norm_avg_tuple_variation_le hXne hνnn ⟨0, zero_mem_bohrSet hρ''nn⟩
      (fun t ht => neg_mem_bohrSet ht)
      (fun γ => norm_fourierCoeff_densityOfSubset_le_one hXne γ) hclose hoff
      (fun z => convExp_density_reflect_isReal z)
  have hsqrtα : a = Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) / (Bfin.card : ℝ) := by
    rw [hadef, div_mul_div_comm, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self hBcardpos.le]
  have hKeq : (Fintype.card G : ℝ) /
        Real.sqrt ((A1.card : ℝ) * (A2.card : ℝ)) =
      μB⁻¹ * (1 / a) := by
    rw [hsqrtα, hμBdef]
    field_simp [hBcardpos.ne', hGpos.ne',
      (Real.sqrt_pos.mpr (mul_pos hA1cardpos hA2cardpos)).ne']
  have hKsum_le : (∑ γ, ‖fourierCoeff F γ‖) ≤ μB⁻¹ * (1 / a) := by
    rw [← hKeq]
    exact sum_norm_fourierCoeff_convExp_reflect_le hA1ne hA2ne
  have hvarC : ‖(∑ x, ((wμ x : ℝ) : ℂ) *
        ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))) -
      (∑ x, ((wμ x : ℝ) : ℂ) * f x)‖ ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖) :=
    norm_weighted_variation_le
      (mul_nonneg hνδnn (Finset.sum_nonneg fun γ _ => norm_nonneg _))
      hvar_pt hwμnn (le_of_eq hwμsum)
  have hvar_scaled : |μB * (∑ x, ((wμ x : ℝ) : ℂ) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))).re -
        μB * (∑ x, ((wμ x : ℝ) : ℂ) * f x).re| ≤
      (ν + 2 * (1 / 2 : ℝ) ^ r) * (1 / a) := by
    calc |μB * (∑ x, ((wμ x : ℝ) : ℂ) *
            ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))).re -
          μB * (∑ x, ((wμ x : ℝ) : ℂ) * f x).re|
        = μB * |(∑ x, ((wμ x : ℝ) : ℂ) *
            ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))).re -
          (∑ x, ((wμ x : ℝ) : ℂ) * f x).re| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hμBpos.le]
      _ ≤ μB * ‖(∑ x, ((wμ x : ℝ) : ℂ) *
            ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))) -
          (∑ x, ((wμ x : ℝ) : ℂ) * f x)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hμBpos.le
          have h2 : ((∑ x, ((wμ x : ℝ) : ℂ) *
                ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                  (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))).re -
              (∑ x, ((wμ x : ℝ) : ℂ) * f x).re) =
            ((∑ x, ((wμ x : ℝ) : ℂ) *
                ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
                  (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))) -
              (∑ x, ((wμ x : ℝ) : ℂ) * f x)).re := by
            rw [Complex.sub_re]
          rw [h2]
          exact Complex.abs_re_le_norm _
      _ ≤ μB * ((ν + 2 * (1 / 2 : ℝ) ^ r) * (∑ γ, ‖fourierCoeff F γ‖)) :=
          mul_le_mul_of_nonneg_left hvarC hμBpos.le
      _ ≤ μB * ((ν + 2 * (1 / 2 : ℝ) ^ r) * (μB⁻¹ * (1 / a))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hKsum_le hνδnn) hμBpos.le
      _ = (ν + 2 * (1 / 2 : ℝ) ^ r) * (1 / a) := by
          field_simp [hμBpos.ne']
  have hsum : ν + 2 * (1 / 2 : ℝ) ^ r ≤ ε * a / 32 := by
    have h2 : (2 : ℝ) * ν = ε * a / 32 := by
      rw [hνeq]
      field_simp
      ring
    linarith [hrν, h2]
  have hresult := a5_smoothed_lower_of_fourier
    (smoothed := μB * (∑ x, ((wμ x : ℝ) : ℂ) *
      ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
        (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', f (x + t)))).re)
    (pairing := μB * (∑ x, ((wμ x : ℝ) : ℂ) * f x).re)
    (d := 1 - ε / 8) (c := 1 + 3 * ε / 4)
    (ν := ν) (δ := 2 * (1 / 2 : ℝ) ^ r) (a := a) (K := 1 / a)
    hε0 hε1 hapos (one_div_nonneg.mpr hapos.le) (le_refl _) (le_refl _)
    hpair_lb hvar_scaled hsum (le_refl _)
  exact hresult

/-- The high-convolution set at scale `c`: points where
`μ_{A1} ∘ μ_{A2}` is at least `c` in real part.  With
`c = (1+3ε/4)μ(B)⁻¹` this is the `S` of the averaged A.5 discharge. -/
noncomputable def highSet (A1 A2 : Finset G) (c : ℝ) : Finset G :=
  Finset.univ.filter (fun x =>
    c ≤ (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re)

/-- Pointwise factor on `highSet`, by definition. -/
theorem le_re_of_mem_highSet {A1 A2 : Finset G} {c : ℝ} {x : G}
    (hx : x ∈ highSet A1 A2 c) :
    c ≤ (convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z)) x).re :=
  (Finset.mem_filter.mp hx).2

/-- Differences `T - s₀` of elements of a Bohr-contained set stay
in the doubled Bohr set. -/
theorem mem_bohrSet_two_mul_of_mem_image_sub {Γ : Finset (AddChar G ℂ)}
    {w : ℝ} {T : Finset G} (hT : T ⊆ bohrSet Γ w) {s0 : G} (hs0 : s0 ∈ T)
    {y : G} (hy : y ∈ T.image (· - s0)) : y ∈ bohrSet Γ (2 * w) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  have h1 : t ∈ bohrSet Γ w := hT ht
  have h2 : (-s0) ∈ bohrSet Γ w := neg_mem_bohrSet (hT hs0)
  have h3 : t + (-s0) ∈ bohrSet Γ (w + w) := add_mem_bohrSet h1 h2
  rw [sub_eq_add_neg]
  exact bohrSet_mono (le_of_eq (two_mul w).symm) h3

/-- The initial-average input `hF0` from the pairing identity (2):
the double average of `1_Q` bounds the `A1`-average of `samplerF`. -/
theorem hF0_of_pairing_le {A1 A2 Q : Finset G} {ε : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty)
    (hpair : ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
        ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ Q then (1 : ℝ) else 0) ≤ ε / 16) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1, samplerF (A2.image Neg.neg) Q x ≤
      ε / 16 := by
  rw [avg_samplerF_eq_pairing hA1 hA2]
  exact hpair

/-- Inclusion (3) at the level of partial translates: partial sums
of `T - s₀` shifts, added to `A1 ⊆ Bohr(Γ,ρ₁)`, stay in
`B# = Bohr(Γ,(1+θ)ρ₁)` under the width budget
`ρ₁ + 2r(λρ₂) ≤ (1+θ)ρ₁`. -/
theorem sampler_setup_hsub {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ : ℝ} (hρ2nn : 0 ≤ ρ2) (hlamnn : 0 ≤ lam)
    {A1 T : Finset G} (hA1B1 : A1 ⊆ bohrSet Γ ρ1)
    (hTB : T ⊆ bohrSet Γ (lam * ρ2)) {s0 : G} (hs0T : s0 ∈ T)
    {r : ℕ} (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    {tt : Fin r → G} (htt : ∀ j, tt j ∈ T.image (· - s0)) :
    ∀ j ≤ r, A1.image
        (· + ∑ i ∈ Finset.range j, (if h : i < r then tt ⟨i, h⟩ else 0)) ⊆
      bohrSet Γ ((1 + θ) * ρ1) := by
  classical
  intro j hj y hy
  obtain ⟨a, haA1, rfl⟩ := Finset.mem_image.mp hy
  have hw0 : (0 : ℝ) ≤ 2 * lam * ρ2 := by positivity
  have ht : ∀ i < r,
      (fun i => if h : i < r then tt ⟨i, h⟩ else (0 : G)) i ∈
        bohrSet Γ (2 * lam * ρ2) := by
    intro i hi
    simp only [dif_pos hi]
    have hmem := mem_bohrSet_two_mul_of_mem_image_sub hTB hs0T (htt ⟨i, hi⟩)
    have heq : (2 : ℝ) * (lam * ρ2) = 2 * lam * ρ2 := by ring
    rwa [heq] at hmem
  have hP := partial_sum_mem_bohrSet ht j hj
  have hP2 : (∑ i ∈ Finset.range j,
        (fun i => if h : i < r then tt ⟨i, h⟩ else (0 : G)) i) ∈
      bohrSet Γ (2 * (r : ℝ) * (lam * ρ2)) := by
    refine bohrSet_mono ?_ hP
    have hjle : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj
    have hle := mul_le_mul_of_nonneg_right hjle hw0
    have heq : (r : ℝ) * (2 * lam * ρ2) = 2 * (r : ℝ) * (lam * ρ2) := by ring
    rw [heq] at hle
    exact hle
  have ha : a ∈ bohrSet Γ ρ1 := hA1B1 haA1
  have hsum : a + (∑ i ∈ Finset.range j,
        (fun i => if h : i < r then tt ⟨i, h⟩ else (0 : G)) i) ∈
      bohrSet Γ (ρ1 + 2 * (r : ℝ) * (lam * ρ2)) :=
    add_mem_bohrSet ha hP2
  exact bohrSet_mono hwidth hsum

/-- Trichotomy-setup package: from the width budget, the card
budget for `B#`, the good-tuple moment bound at the chosen shift,
and the initial average `hF0`, the per-tuple bound (9) holds for
`Q = Sᶜ`, `D = -A2` — the `hiter` input of the sampler/A.5 chain. -/
theorem sampler_setup_hiter {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
    (hρ1nn : 0 ≤ ρ1) (hθnn : 0 ≤ θ) (hρ2nn : 0 ≤ ρ2) (hlamnn : 0 ≤ lam)
    {A1 A2 T S : Finset G} (hA1ne : A1.Nonempty)
    (hA1B1 : A1 ⊆ bohrSet Γ ρ1)
    (hTB : T ⊆ bohrSet Γ (lam * ρ2)) {s0 : G} (hs0T : s0 ∈ T)
    (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    (hBsharp_le : ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ1).card : ℝ))
    (hε : 0 ≤ ε) (hr : 1 ≤ r) {b : Fin m → G}
    (hgood : ∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
      ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
        (A2.image Neg.neg) (Finset.univ \ S)
        (fun j => b j - s) x) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
        (ε / (1000 * (r : ℝ))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16)
    {tt : Fin r → G} (htt : ∀ j, tt j ∈ T.image (· - s0)) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
        ε / 8 := by
  classical
  have hBsharpnn : (0 : ℝ) ≤ (1 + θ) * ρ1 :=
    mul_nonneg (by linarith [hθnn]) hρ1nn
  exact avg_samplerF_sum_le_of_a5
    (D := A2.image Neg.neg) (Q := Finset.univ \ S)
    (B1 := bohrSet Γ ρ1) (Bsharp := bohrSet Γ ((1 + θ) * ρ1))
    (A1 := A1) (m := m) (b := b)
    ⟨0, zero_mem_bohrSet hρ1nn⟩ hA1B1 hBsharp_le hε hr hs0T hA1ne
    ⟨0, zero_mem_bohrSet hBsharpnn⟩ hgood
    (fun tt htt => sampler_setup_hsub hρ2nn hlamnn hA1B1 hTB hs0T hwidth htt) hF0 htt
/-- Instantiation of the trichotomy-setup hypotheses: at the
concrete parameters `u = 1/(100r)`, `ζ = ε/(1000r)`,
`p₀ = ⌈log(2/α₁)⌉₊`, the good-shift lemma supplies `b`, `s₀` and
`T ⊆ Bohr(Γ,λρ₂)` with the ratio bound and the good-tuple moment
bound, and `sampler_setup_hiter` then gives the per-tuple bound
(9) for shifts in `T - s₀`. -/
theorem sampler_hiter_of_good_shift {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
    (hρ1nn : 0 ≤ ρ1) (hθnn : 0 ≤ θ) (hρ2nn : 0 ≤ ρ2) (hlamnn : 0 ≤ lam)
    {A1 A2 S : Finset G} (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    (hA1B1 : A1 ⊆ bohrSet Γ ρ1)
    (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    (hBsharp_le : ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ1).card : ℝ))
    (hεpos : 0 < ε) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hKζ : 2 * (120 * (⌈Real.log
        (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
        ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
      (ε / (1000 * (r : ℝ))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16) :
    ∃ (b : Fin m → G) (s0 : G) (T : Finset G), s0 ∈ T ∧
      T ⊆ bohrSet Γ (lam * ρ2) ∧
      (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
        ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
          (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
      ∀ tt : Fin r → G, (∀ j, tt j ∈ T.image (· - s0)) →
        ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
          samplerF (A2.image Neg.neg) (Finset.univ \ S) (x + ∑ j, tt j) ≤
            ε / 8 := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hB0nn : (0 : ℝ) ≤ lam * ρ2 := mul_nonneg hlamnn hρ2nn
  have hBsharpnn : (0 : ℝ) ≤ (1 + θ) * ρ1 :=
    mul_nonneg (by linarith [hθnn]) hρ1nn
  have hDne : (A2.image Neg.neg).Nonempty := hA2ne.image _
  have hp0 : 1 ≤ ⌈Real.log
      (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ := by
    have hB1pos : (0 : ℝ) < ((bohrSet Γ ρ1).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ1nn⟩
    have hA1pos : (0 : ℝ) < (A1.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hA1ne
    have hαpos : (0 : ℝ) < (A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ) :=
      div_pos hA1pos hB1pos
    have hαle : (A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ) ≤ 1 := by
      rw [div_le_one hB1pos]
      exact_mod_cast Finset.card_le_card hA1B1
    have hlogpos : 0 < Real.log
        (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) := by
      refine Real.log_pos ?_
      rw [one_lt_div hαpos]
      linarith [hαle]
    exact Nat.ceil_pos.mpr hlogpos
  obtain ⟨b, T, hTsub, hratio, hgoodfull⟩ := exists_good_shift_set
    (D := A2.image Neg.neg) (Q := Finset.univ \ S)
    (B0 := bohrSet Γ (lam * ρ2)) (Bsharp := bohrSet Γ ((1 + θ) * ρ1))
    (m := m) (u := 1 / (100 * (r : ℝ)))
    (p := ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (ζ := ε / (1000 * (r : ℝ)))
    hDne ⟨0, zero_mem_bohrSet hB0nn⟩ ⟨0, zero_mem_bohrSet hBsharpnn⟩ hm
    (by positivity)
    (by
      have h1 : (1 : ℝ) / (100 * (r : ℝ)) ≤ 1 / 100 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith [hr1]
      linarith [h1])
    hp0 (by positivity) hKζ
  have hTne : T.Nonempty := by
    have hDB0ne : (((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
        (fun q => q.1 + q.2)).Nonempty :=
      (hDne.product ⟨0, zero_mem_bohrSet hB0nn⟩).image _
    have hpos : (0 : ℝ) < (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
        ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
          (fun q => q.1 + q.2)).card : ℝ)) ^ m := by
      have hDpos : (0 : ℝ) < ((A2.image Neg.neg).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hDne
      have hDB0pos : (0 : ℝ) < ((((A2.image Neg.neg) ×ˢ
          bohrSet Γ (lam * ρ2)).image (fun q => q.1 + q.2)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hDB0ne
      positivity
    have hB0pos : (0 : ℝ) < ((bohrSet Γ (lam * ρ2)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hB0nn⟩
    have h1 : (0 : ℝ) < (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) :=
      lt_of_lt_of_le hpos hratio
    have h2 := mul_pos h1 hB0pos
    rw [div_mul_cancel₀ _ hB0pos.ne'] at h2
    exact Finset.card_pos.mp (by exact_mod_cast h2)
  obtain ⟨s0, hs0T⟩ := hTne
  refine ⟨b, s0, T, hs0T, hTsub, hratio, fun tt htt => ?_⟩
  exact sampler_setup_hiter hρ1nn hθnn hρ2nn hlamnn hA1ne hA1B1 hTsub hs0T
    hwidth hBsharp_le hεpos.le hr
    (fun s hs => (hgoodfull s hs).1) hF0 htt

/-- Full trichotomy-setup instantiation of A.5: with
`S = highSet A1 A2 ((1+3ε/4)μ(B₁)⁻¹)`, `B₁ = Bohr(Γ,ρ₁)`,
`X = T - s₀`, the width/card budgets and good-tuple moment bound
give the defect iteration bound via `sampler_setup_hiter`, and
`a5_smoothed_lower_averaged` gives the `μ(B₁)`-scaled smoothed
pairing lower bound `1 + ε/2`. -/
theorem a5_smoothed_lower_of_setup {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
    (hρ1nn : 0 ≤ ρ1) (hθnn : 0 ≤ θ) (hρ2nn : 0 ≤ ρ2) (hlamnn : 0 ≤ lam)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 1 ≤ r)
    {A1 A2 T : Finset G} {s0 : G} {b : Fin m → G}
    (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty) (hs0T : s0 ∈ T)
    (hA1B1 : A1 ⊆ bohrSet Γ ρ1)
    (hTB : T ⊆ bohrSet Γ (lam * ρ2))
    (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    (hBsharp_le : ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ1).card : ℝ))
    (hgood : ∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
      ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
        (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹))
        (fun j => b j - s) x) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
        (ε / (1000 * (r : ℝ))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹)) x ≤
        ε / 16)
    {Γ₁ Δ : Finset (AddChar G ℂ)} {ρ'' ν : ℝ}
    (hρ''nn : 0 ≤ ρ'')
    (hνeq : ν = ε * Real.sqrt
      (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
        ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64)
    (hclose : ∀ γ ∈ Finset.univ.filter
        (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
          (densityOfSubset (T.image (· - s0))) γ‖),
      ∀ t ∈ bohrSet (Γ₁ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ν)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ν) :
    1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ) *
      (∑ x : G, (((∑ y : G, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
        ((((bohrSet (Γ₁ ∪ Δ) ρ'').card : ℂ))⁻¹ *
          (∑ t ∈ bohrSet (Γ₁ ∪ Δ) ρ'', (∑ tt : Fin r → G,
            ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
              convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                (x + t + ∑ j, tt j))))).re := by
  classical
  have hTne : T.Nonempty := ⟨s0, hs0T⟩
  have hXne : (T.image (· - s0)).Nonempty := hTne.image (· - s0)
  have hiter : ∀ tt : Fin r → G, (∀ j, tt j ∈ T.image (· - s0)) →
      ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
        samplerF (A2.image Neg.neg)
          (Finset.univ \ highSet A1 A2
            ((1 + 3 * ε / 4) *
              (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹))
          (x + ∑ j, tt j) ≤ ε / 8 :=
    fun tt htt => sampler_setup_hiter hρ1nn hθnn hρ2nn hlamnn hA1ne hA1B1 hTB
      hs0T hwidth hBsharp_le hε0 hr hgood hF0 htt
  exact a5_smoothed_lower_averaged hε0 hε1
    ⟨0, zero_mem_bohrSet hρ1nn⟩ hXne hA1ne hA2ne hρ''nn hνeq hclose hrν
    hiter (fun y hy => le_re_of_mem_highSet hy)
/-- Moment-parameter choice: for any `p ≥ 1`, `u, ζ > 0`, some
`m ≥ 1` makes the Chernoff budget `2(120p/(mu))^p ≤ ζ^p` hold
(take `120p/(mu) ≤ ζ/2`). -/
theorem exists_moment_param {p : ℕ} (hp : 1 ≤ p) {u ζ : ℝ}
    (hu : 0 < u) (hζ : 0 < ζ) :
    ∃ m : ℕ, 1 ≤ m ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p := by
  classical
  set K : ℝ := 120 * (p : ℝ) / u with hKdef
  have hKnn : (0 : ℝ) ≤ K := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * K / ζ)
  have hmpos : (0 : ℝ) < (m : ℝ) :=
    lt_of_le_of_lt (div_nonneg (by linarith [hKnn]) hζ.le) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  have hmK : K / (m : ℝ) ≤ ζ / 2 := by
    have h1 : K < (m : ℝ) * (ζ / 2) := by
      have h2 := mul_lt_mul_of_pos_right hm (show (0 : ℝ) < ζ / 2 by linarith [hζ])
      have heq : (2 * K / ζ) * (ζ / 2) = K := by field_simp [hζ.ne']
      rwa [heq] at h2
    rw [div_le_iff₀ hmpos]
    calc K ≤ (m : ℝ) * (ζ / 2) := le_of_lt h1
      _ = ζ / 2 * (m : ℝ) := by ring
  have heq1 : 120 * (p : ℝ) / ((m : ℝ) * u) = K / (m : ℝ) := by
    rw [hKdef]
    field_simp [hu.ne', hmpos.ne']
  refine ⟨m, hm1, ?_⟩
  rw [heq1]
  have hple : (K / (m : ℝ)) ^ p ≤ (ζ / 2) ^ p :=
    pow_le_pow_left₀ (div_nonneg hKnn hmpos.le) hmK p
  have h2p : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hζp : (0 : ℝ) ≤ ζ ^ p := by positivity
  calc 2 * (K / (m : ℝ)) ^ p ≤ 2 * (ζ / 2) ^ p :=
        mul_le_mul_of_nonneg_left hple (by norm_num)
    _ = (2 / 2 ^ p) * ζ ^ p := by
        rw [div_pow]
        field_simp
    _ ≤ 1 * ζ ^ p :=
        mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity : (0 : ℝ) < 2 ^ p)).mpr h2p) hζp
    _ = ζ ^ p := one_mul _

/-- A.5-specialized `hKζ` choice: at `u = 1/(100r)`,
`ζ = ε/(1000r)`, some `m ≥ 1` satisfies the budget at any
exponent `p ≥ 1`. -/
theorem exists_moment_param_a5 {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  exists_moment_param hp (by positivity) (by positivity)

/-- Width and card budgets for `B#` from regularity at
`Bohr(Γ,ρ₁)` plus the width arithmetic of `width_add_le`. -/
theorem setup_budgets_of_regular {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ c2 d : ℝ} {r : ℕ}
    (hρ1 : 0 < ρ1) (hreg : IsRegularBohr Γ ρ1)
    (hθ0 : 0 < θ) (hθle : θ ≤ 1 / (100 * (Γ.card : ℝ)))
    (hlamnn : 0 ≤ lam) (hρ2 : ρ2 ≤ θ * ρ1)
    (hlam : lam ≤ c2 / ((r : ℝ) * d)) (hr : 0 < (r : ℝ)) (hd : 0 < d)
    (hc2 : 2 * c2 ≤ d) :
    ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1 ∧
      ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
        2 * ((bohrSet Γ ρ1).card : ℝ) :=
  ⟨width_add_le hρ1 hθ0.le hlamnn hρ2 hlam hr hd hc2,
    card_bohrSet_one_add_le_two hreg hθ0 hθle⟩

/-- `T - s₀ ⊆ Bohr(Γ, 2w)` as a subset inclusion. -/
theorem image_sub_subset_bohr_two_mul {Γ : Finset (AddChar G ℂ)} {w : ℝ}
    {T : Finset G} (hT : T ⊆ bohrSet Γ w) {s0 : G} (hs0 : s0 ∈ T) :
    T.image (· - s0) ⊆ bohrSet Γ (2 * w) :=
  fun y hy => mem_bohrSet_two_mul_of_mem_image_sub hT hs0 hy

/-- `hF0` from a lower bound on the `S`-mass of the
`A1 × A2` difference average: the `Sᶜ`-average is the complement. -/
theorem hF0_of_mass_ge {A1 A2 S : Finset G} {ε : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty)
    (hmass : 1 - ε / 16 ≤ ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
      ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0)) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg) (Finset.univ \ S) x ≤ ε / 16 := by
  classical
  have hA1cardne : ((A1.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA1).ne'
  have hA2cardne : ((A2.card : ℝ)) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA2).ne'
  have hterm : ∀ x y : G,
      (if x - y ∈ Finset.univ \ S then (1 : ℝ) else 0) =
        1 - (if x - y ∈ S then (1 : ℝ) else 0) := by
    intro x y
    by_cases h : x - y ∈ S <;> simp [h]
  have hrow : ∀ x ∈ A1, (∑ y ∈ A2,
        (1 - (if x - y ∈ S then (1 : ℝ) else 0))) =
      (A2.card : ℝ) - ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
    intro x _
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const]
  have hsum : (∑ x ∈ A1, ∑ y ∈ A2,
        (if x - y ∈ Finset.univ \ S then (1 : ℝ) else 0)) =
      (A1.card : ℝ) * (A2.card : ℝ) -
        ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
    calc (∑ x ∈ A1, ∑ y ∈ A2,
          (if x - y ∈ Finset.univ \ S then (1 : ℝ) else 0))
        = ∑ x ∈ A1, ∑ y ∈ A2,
            (1 - (if x - y ∈ S then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => hterm x y
      _ = ∑ x ∈ A1, ((A2.card : ℝ) -
            ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl hrow
      _ = (A1.card : ℝ) * (A2.card : ℝ) -
            ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.sum_sub_distrib]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine hF0_of_pairing_le hA1 hA2 ?_
  rw [hsum]
  have heq : ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
        ((A1.card : ℝ) * (A2.card : ℝ) -
          ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0)) =
      1 - ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
        ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
    field_simp [hA1cardne, hA2cardne]
  rw [heq]
  linarith [hmass]
/-- Total mass of the difference-convolution probability weight
`wμ(z) = ∑_y μ_{A2}(y) μ_{A1}(z+y)`. -/
theorem sum_probDensity_conv_eq_one {A1 A2 : Finset G}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) :
    (∑ x : G, ∑ y : G, probDensity A2 y * probDensity A1 (x + y)) = 1 := by
  calc (∑ x : G, ∑ y : G, probDensity A2 y * probDensity A1 (x + y))
      = ∑ y : G, ∑ x : G, probDensity A2 y * probDensity A1 (x + y) :=
        Finset.sum_comm
    _ = ∑ y : G, probDensity A2 y * (∑ x : G, probDensity A1 (x + y)) := by
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
    _ = ∑ y : G, probDensity A2 y * 1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hinner : (∑ x : G, probDensity A1 (x + y)) = 1 :=
          (Equiv.sum_comp (Equiv.addRight y) (probDensity A1)).trans
            (sum_probDensity hA1)
        rw [hinner]
    _ = 1 := by simp [sum_probDensity hA2]

/-- Real part of the density difference convolution: it is
`|G|` times the probability difference convolution `wμ`. -/
theorem convExp_density_reflect_re {A1 A2 : Finset G} (z : G) :
    (convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z).re =
      (Fintype.card G : ℝ) *
        ∑ y : G, probDensity A2 y * probDensity A1 (z + y) := by
  classical
  have hGne : ((Fintype.card G : ℂ)) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hre : (∑ a : G, probDensity A1 a * probDensity A2 (-(z - a))) =
      ∑ y : G, probDensity A2 y * probDensity A1 (z + y) := by
    calc (∑ a : G, probDensity A1 a * probDensity A2 (-(z - a)))
        = ∑ y : G, probDensity A1 (z + y) * probDensity A2 (-(z - (z + y))) :=
          (Equiv.sum_comp (Equiv.addLeft z)
            (fun a => probDensity A1 a * probDensity A2 (-(z - a)))).symm
      _ = ∑ y : G, probDensity A2 y * probDensity A1 (z + y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hy : -(z - (z + y)) = y := by abel
          rw [hy]
          ring
  have hterm : ∀ a : G, densityOfSubset A1 a *
        densityOfSubset A2 (-(z - a)) =
      (((Fintype.card G : ℝ) ^ 2 *
        (probDensity A1 a * probDensity A2 (-(z - a))) : ℝ) : ℂ) := by
    intro a
    rw [densityOfSubset_eq_card_mul_probDensity,
      densityOfSubset_eq_card_mul_probDensity]
    push_cast
    ring
  have heq : convExp (densityOfSubset A1) (fun w => densityOfSubset A2 (-w)) z =
      (((Fintype.card G : ℝ) *
        ∑ y : G, probDensity A2 y * probDensity A1 (z + y) : ℝ) : ℂ) := by
    unfold convExp
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    have hcastsum : (∑ a : G,
          (((Fintype.card G : ℝ) ^ 2 *
            (probDensity A1 a * probDensity A2 (-(z - a))) : ℝ) : ℂ)) =
        (((Fintype.card G : ℝ) ^ 2 *
          ∑ a : G, probDensity A1 a * probDensity A2 (-(z - a)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      rw [Finset.mul_sum]
    rw [hcastsum, hre]
    push_cast
    field_simp [hGne]
  rw [heq]
  simp

/-- Finite Paley–Zygmund: for a probability weight `p` on `G`
with second moment `e1 = ∑p²` and third moment `∑p³ ≤ e2`,
the superlevel set `{p ≥ θe1}` has `p`-mass at least
`(1-θ)²e1²/e2`. -/
theorem mass_superlevel_ge {p : G → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    {θ e1 e2 : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (he1nn : 0 ≤ e1)
    (he1 : ∑ z, p z ^ 2 = e1) (he2 : ∑ z, p z ^ 3 ≤ e2) (he2pos : 0 < e2) :
    (1 - θ) ^ 2 * e1 ^ 2 / e2 ≤
      ∑ z ∈ Finset.univ.filter (fun z => θ * e1 ≤ p z), p z := by
  classical
  set S : Finset G := Finset.univ.filter (fun z => θ * e1 ≤ p z) with hSdef
  have hcompl : (∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z ^ 2) ≤
      θ * e1 := by
    calc (∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z ^ 2)
        ≤ ∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z * (θ * e1) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hz2 := (Finset.mem_filter.mp hz).2
          have hlt : p z ≤ θ * e1 := le_of_lt (not_le.mp hz2)
          calc p z ^ 2 = p z * p z := by ring
            _ ≤ p z * (θ * e1) := mul_le_mul_of_nonneg_left hlt (hp0 z)
      _ = (∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z) * (θ * e1) :=
          (Finset.sum_mul ..).symm
      _ ≤ 1 * (θ * e1) := by
          have hle : (∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z) ≤ 1 := by
            calc (∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z)
                ≤ ∑ z : G, p z :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun z _ _ => hp0 z)
              _ = 1 := hp1
          exact mul_le_mul_of_nonneg_right hle (mul_nonneg hθ0 he1nn)
      _ = θ * e1 := one_mul _
  have hsplit : e1 =
      (∑ z ∈ Finset.univ.filter (fun z => ¬θ * e1 ≤ p z), p z ^ 2) +
        ∑ z ∈ S, p z ^ 2 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z => θ * e1 ≤ p z) (fun z => p z ^ 2)
    rw [he1, ← hSdef] at h
    linarith [h]
  have hge : (1 - θ) * e1 ≤ ∑ z ∈ S, p z ^ 2 := by linarith [hcompl, hsplit]
  have hCS : (∑ z ∈ S, p z ^ 2) ^ 2 ≤
      (∑ z ∈ S, p z) * (∑ z ∈ S, p z ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun z => Real.sqrt (p z)) (fun z => p z * Real.sqrt (p z))
    have e1' : ∀ z : G, Real.sqrt (p z) * (p z * Real.sqrt (p z)) = p z ^ 2 := by
      intro z
      calc Real.sqrt (p z) * (p z * Real.sqrt (p z))
          = p z * (Real.sqrt (p z) * Real.sqrt (p z)) := by ring
        _ = p z * p z := by rw [Real.mul_self_sqrt (hp0 z)]
        _ = p z ^ 2 := by ring
    have e2' : ∀ z : G, (Real.sqrt (p z)) ^ 2 = p z :=
      fun z => Real.sq_sqrt (hp0 z)
    have e3' : ∀ z : G, (p z * Real.sqrt (p z)) ^ 2 = p z ^ 3 := by
      intro z
      rw [mul_pow, Real.sq_sqrt (hp0 z)]
      ring
    rw [Finset.sum_congr rfl (fun z _ => e1' z),
      Finset.sum_congr rfl (fun z _ => e2' z),
      Finset.sum_congr rfl (fun z _ => e3' z)] at h
    exact h
  have hS3 : (∑ z ∈ S, p z ^ 3) ≤ e2 := by
    refine le_trans ?_ he2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z _ _ => pow_nonneg (hp0 z) 3)
  have hPnn : (0 : ℝ) ≤ ∑ z ∈ S, p z :=
    Finset.sum_nonneg fun z _ => hp0 z
  have hsq : ((1 - θ) * e1) ^ 2 ≤ (∑ z ∈ S, p z) * e2 := by
    calc ((1 - θ) * e1) ^ 2 ≤ (∑ z ∈ S, p z ^ 2) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ1) he1nn) hge 2
      _ ≤ (∑ z ∈ S, p z) * (∑ z ∈ S, p z ^ 3) := hCS
      _ ≤ (∑ z ∈ S, p z) * e2 := mul_le_mul_of_nonneg_left hS3 hPnn
  rw [div_le_iff₀ he2pos]
  have heq : (1 - θ) ^ 2 * e1 ^ 2 = ((1 - θ) * e1) ^ 2 := by ring
  rw [heq]
  exact hsq
/-- Double-average identity: the `A1 × A2` average of `1_S(x-y)`
is the mass of `S` under the probability difference convolution
`wμ`. -/
theorem double_avg_eq_wmu_mass {A1 A2 S : Finset G} :
    ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
        ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) =
      ∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) *
        (if z ∈ S then (1 : ℝ) else 0) := by
  classical
  symm
  calc (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) *
        (if z ∈ S then (1 : ℝ) else 0))
      = ∑ z : G, ∑ y : G, probDensity A2 y *
          (probDensity A1 (z + y) * (if z ∈ S then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y : G, ∑ z : G, probDensity A2 y *
          (probDensity A1 (z + y) * (if z ∈ S then (1 : ℝ) else 0)) :=
        Finset.sum_comm
    _ = ∑ y : G, ∑ x : G, probDensity A2 y *
          (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hcomp := Equiv.sum_comp (Equiv.addRight y)
          (fun x => probDensity A2 y *
            (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)))
        rw [← hcomp]
        refine Finset.sum_congr rfl fun z _ => ?_
        show probDensity A2 y *
              (probDensity A1 (z + y) * (if z ∈ S then (1 : ℝ) else 0)) =
            probDensity A2 y *
              (probDensity A1 (z + y) * (if z + y - y ∈ S then (1 : ℝ) else 0))
        rw [add_sub_cancel_right]
    _ = ∑ x : G, ∑ y : G, probDensity A2 y *
          (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)) :=
        Finset.sum_comm
    _ = ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
          ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
        have hrestrict : ∀ x : G, probDensity A1 x ≠ 0 →
            (∑ y : G, probDensity A2 y *
              (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0))) =
            ∑ y ∈ A2, probDensity A2 y *
              (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)) := by
          intro x _
          exact (Finset.sum_subset (Finset.subset_univ A2)
            (fun y _ hy => by rw [probDensity_of_notMem hy]; simp)).symm
        calc (∑ x : G, ∑ y : G, probDensity A2 y *
              (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)))
            = ∑ x : G, ∑ y ∈ A2, probDensity A2 y *
                (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ A1
              · exact hrestrict x (by
                  rw [probDensity_of_mem hx]
                  exact inv_ne_zero (by exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'))
              · rw [probDensity_of_notMem hx]
                simp
          _ = ∑ x ∈ A1, ∑ y ∈ A2, probDensity A2 y *
                (probDensity A1 x * (if x - y ∈ S then (1 : ℝ) else 0)) := by
              exact (Finset.sum_subset (Finset.subset_univ A1)
                (fun x _ hx => by
                  rw [probDensity_of_notMem hx]
                  simp)).symm
          _ = ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
                ∑ x ∈ A1, ∑ y ∈ A2, (if x - y ∈ S then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Finset.mul_sum, probDensity_of_mem hx]
              refine Finset.sum_congr rfl fun y hy => ?_
              rw [probDensity_of_mem hy]
              ring

/-- `hF0` from second/third moment hypotheses on `wμ`: if the
superlevel threshold equals `θe1` at the `μ(B)⁻¹` scale and
Paley–Zygmund gives mass `≥ 1-ε/16`, then the initial average
bound holds for `S = highSet ... ((1+3ε/4)μ(B)⁻¹)`. -/
theorem hF0_of_moments {A1 A2 Bfin : Finset G} {ε θ e1 e2 : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (hBne : Bfin.Nonempty)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (he1nn : 0 ≤ e1) (he2pos : 0 < e2)
    (he1 : ∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2 = e1)
    (he2 : ∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 3 ≤ e2)
    (hthresh : θ * e1 = (1 + 3 * ε / 4) / (Bfin.card : ℝ))
    (hmassPZ : 1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 ^ 2 / e2) :
    ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((Bfin.card : ℝ) / (Fintype.card G : ℝ)))⁻¹)) x ≤ ε / 16 := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  set c : ℝ := (1 + 3 * ε / 4) *
    (((Bfin.card : ℝ) / (Fintype.card G : ℝ)))⁻¹ with hcdef
  have hBcardpos : (0 : ℝ) < (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : ∑ z, wμ z = 1 := sum_probDensity_conv_eq_one hA1 hA2
  have hc_eq : c = (Fintype.card G : ℝ) * ((1 + 3 * ε / 4) / (Bfin.card : ℝ)) := by
    rw [hcdef, inv_div]
    ring
  have hSeq : highSet A1 A2 c =
      Finset.univ.filter (fun z => θ * e1 ≤ wμ z) := by
    ext z
    simp only [highSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [convExp_density_reflect_re]
    have hiff : (c ≤ (Fintype.card G : ℝ) * wμ z) ↔
        (1 + 3 * ε / 4) / (Bfin.card : ℝ) ≤ wμ z := by
      rw [hc_eq]
      constructor
      · intro h
        exact le_of_mul_le_mul_left h hGpos
      · intro h
        exact mul_le_mul_of_nonneg_left h hGpos.le
    rw [← hthresh] at hiff
    exact hiff
  have hmassS : ∑ z ∈ highSet A1 A2 c, wμ z =
      ∑ z ∈ Finset.univ.filter (fun z => θ * e1 ≤ wμ z), wμ z := by
    rw [hSeq]
  have hmassge : 1 - ε / 16 ≤ ∑ z ∈ highSet A1 A2 c, wμ z := by
    rw [hmassS]
    refine le_trans hmassPZ ?_
    exact mass_superlevel_ge hwμnn hwμsum hθ0 hθ1 he1nn he1 he2 he2pos
  have havg : 1 - ε / 16 ≤ ((A1.card : ℝ))⁻¹ * ((A2.card : ℝ))⁻¹ *
      ∑ x ∈ A1, ∑ y ∈ A2,
        (if x - y ∈ highSet A1 A2 c then (1 : ℝ) else 0) := by
    rw [double_avg_eq_wmu_mass]
    show 1 - ε / 16 ≤ ∑ z : G, wμ z *
      (if z ∈ highSet A1 A2 c then (1 : ℝ) else 0)
    have hterm : ∀ z : G, wμ z * (if z ∈ highSet A1 A2 c then (1 : ℝ) else 0) =
        if z ∈ highSet A1 A2 c then wμ z else 0 := by
      intro z
      by_cases hz : z ∈ highSet A1 A2 c <;> simp [hz]
    rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.sum_filter]
    have hfilter : Finset.univ.filter (· ∈ highSet A1 A2 c) =
        highSet A1 A2 c := by
      ext z
      simp
    rw [hfilter]
    exact hmassge
  exact hF0_of_mass_ge hA1 hA2 havg
/-- End-to-end instantiation of the A.5 setup: the regular
dilate at width in `[2λρ₂, 4λρ₂]` supplies regularity for
`X = T - s₀`, `ν = ε√(α₁α₂)/64` satisfies `0 < ν ≤ 1`, clean
Chang–Sanders gives closeness, and `a5_smoothed_lower_of_setup`
concludes the `1 + ε/2` smoothed pairing bound. -/
theorem a5_smoothed_lower_endtoend {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
    (hρ1nn : 0 ≤ ρ1) (hθnn : 0 ≤ θ) (hρ2pos : 0 < ρ2) (hlampos : 0 < lam)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε) (hr : 1 ≤ r)
    (hΓ : Γ.Nonempty) (hρbig : 4 * lam * ρ2 ≤ 2)
    {A1 A2 T : Finset G} {s0 : G} {b : Fin m → G}
    (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty) (hs0T : s0 ∈ T)
    (hA1B1 : A1 ⊆ bohrSet Γ ρ1) (hA2B1 : A2 ⊆ bohrSet Γ ρ1)
    (hTB : T ⊆ bohrSet Γ (lam * ρ2))
    (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    (hBsharp_le : ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ1).card : ℝ))
    (hgood : ∀ s ∈ T, ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ)⁻¹ *
      ∑ x ∈ bohrSet Γ ((1 + θ) * ρ1), (samplerE m (1 / (100 * (r : ℝ)))
        (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹))
        (fun j => b j - s) x) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
        (ε / (1000 * (r : ℝ))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹)) x ≤
        ε / 16)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
      (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
        ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) :
    ∃ (Δ : Finset (AddChar G ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
      (∀ γ ∈ Finset.univ.filter
          (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
            (densityOfSubset (T.image (· - s0))) γ‖),
        ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
          (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
            ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
      1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ) *
        (∑ x : G, (((∑ y : G, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
          ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
            (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → G,
              ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                  (x + t + ∑ j, tt j))))).re := by
  classical
  set ν : ℝ := ε * Real.sqrt
    (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
      ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64 with hνdef
  have hB1pos : (0 : ℝ) < ((bohrSet Γ ρ1).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ1nn⟩
  have hA1pos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1ne
  have hA2pos : (0 : ℝ) < (A2.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA2ne
  have hνpos : 0 < ν := by
    rw [hνdef]
    exact div_pos (mul_pos hεpos (Real.sqrt_pos.mpr
      (mul_pos (div_pos hA1pos hB1pos) (div_pos hA2pos hB1pos)))) (by norm_num)
  have hνle1 : ν ≤ 1 := by
    have hα1 : (A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ) ≤ 1 := by
      rw [div_le_one hB1pos]
      exact_mod_cast Finset.card_le_card hA1B1
    have hα2 : (A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ) ≤ 1 := by
      rw [div_le_one hB1pos]
      exact_mod_cast Finset.card_le_card hA2B1
    have hsqrtle : Real.sqrt
        (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
          ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) ≤ 1 := by
      calc Real.sqrt
            (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
              ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))
          ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by
              calc ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
                    ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))
                  ≤ 1 * 1 :=
                    mul_le_mul hα1 hα2 (div_nonneg hA2pos.le hB1pos.le)
                      (by norm_num)
                _ = 1 := mul_one 1)
        _ = 1 := Real.sqrt_one
    have hεsqrt : ε * Real.sqrt
        (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
          ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) ≤ 1 := by
      calc ε * Real.sqrt
            (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
              ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))
          ≤ 1 * 1 := mul_le_mul hε1 hsqrtle (Real.sqrt_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    rw [hνdef, div_le_one (by norm_num : (0 : ℝ) < 64)]
    linarith [hεsqrt]
  have hρbigpos : (0 : ℝ) < 4 * lam * ρ2 := by positivity
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg⟩ :=
    exists_isRegularBohr_dilate (Γ := Γ) (ρ := 4 * lam * ρ2) hρbigpos hρbig
  have hXsub : T.image (· - s0) ⊆ bohrSet Γ ρ' := by
    have h1 := image_sub_subset_bohr_two_mul hTB hs0T
    refine fun y hy => bohrSet_mono ?_ (h1 hy)
    have heq : (4 * lam * ρ2) / 2 = 2 * (lam * ρ2) := by ring
    have h2 : 2 * (lam * ρ2) ≤ ρ' := by
      have := hρ'lo
      rw [heq] at this
      exact this
    exact h2
  have hTne : T.Nonempty := ⟨s0, hs0T⟩
  have hXne : (T.image (· - s0)).Nonempty := hTne.image (· - s0)
  have hdpos : (0 : ℝ) < (Γ.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hΓ
  obtain ⟨Δ, ρ'', hclose, hρ''pos, _hρ''le, _hρ''ν, _hcard, _hlb⟩ :=
    exists_closeness_of_setup (by linarith [hρ'lo, hρbigpos] : (0 : ℝ) < ρ')
      (le_trans hρ'hi hρbig) hreg hdpos hXsub hXne hνpos hνle1
  refine ⟨Δ, ρ'', hρ''pos, hclose, ?_⟩
  exact a5_smoothed_lower_of_setup hρ1nn hθnn hρ2pos.le hlampos.le hε0 hε1 hr
    hA1ne hA2ne hs0T hA1B1 hTB hwidth hBsharp_le hgood hF0 hρ''pos.le hνdef
    hclose hrν
/-- Pointwise bound on the difference-convolution probability
weight: `wμ(z) ≤ |A1|⁻¹`. -/
theorem wmu_le_inv_card {A1 A2 : Finset G} (hA2 : A2.Nonempty) (z : G) :
    (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ≤
      ((A1.card : ℝ))⁻¹ := by
  classical
  by_cases hA1 : A1.Nonempty
  · have hple : ∀ x : G, probDensity A1 x ≤ ((A1.card : ℝ))⁻¹ := by
      intro x
      by_cases hx : x ∈ A1
      · rw [probDensity_of_mem hx]
      · rw [probDensity_of_notMem hx]
        exact inv_nonneg.mpr (Nat.cast_nonneg _)
    calc (∑ y : G, probDensity A2 y * probDensity A1 (z + y))
        ≤ ∑ y : G, probDensity A2 y * ((A1.card : ℝ))⁻¹ :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hple (z + y)) (probDensity_nonneg A2 y)
      _ = ((A1.card : ℝ))⁻¹ := by
          rw [← Finset.sum_mul, sum_probDensity hA2, one_mul]
  · have hA1empty : A1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA1
    subst hA1empty
    simp [probDensity]

/-- Third moment bound: `∑wμ³ ≤ (∑wμ²)/|A1|`. -/
theorem sum_wmu_cube_le {A1 A2 : Finset G} (hA2 : A2.Nonempty) :
    (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 3) ≤
      (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) /
        ((A1.card : ℝ)) := by
  classical
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have hw := wmu_le_inv_card (A1 := A1) (A2 := A2) hA2 z
  have hnn : (0 : ℝ) ≤ ∑ y : G, probDensity A2 y * probDensity A1 (z + y) :=
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  calc (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 3
      = (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2 *
          (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) := by ring
    _ ≤ (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2 *
          ((A1.card : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hw (pow_nonneg hnn 2)

/-- Threshold dichotomy half: if the second moment `e1` reaches
the `(1+3ε/4)/|B|` threshold, the Paley–Zygmund level
`θ = (1+3ε/4)/(|B|e1)` lies in `[0,1]` and satisfies
`θe1 = (1+3ε/4)/|B|`. -/
theorem exists_theta_threshold {Bcard e1 ε : ℝ}
    (hB : 0 < Bcard) (he1 : 0 < e1) (hε : 0 ≤ ε)
    (hbranch : (1 + 3 * ε / 4) / Bcard ≤ e1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * e1 = (1 + 3 * ε / 4) / Bcard := by
  refine ⟨(1 + 3 * ε / 4) / (Bcard * e1),
    div_nonneg (by linarith) (mul_pos hB he1).le, ?_, ?_⟩
  · rw [div_le_one (mul_pos hB he1)]
    rw [div_le_iff₀ hB] at hbranch
    calc (1 + 3 * ε / 4) ≤ e1 * Bcard := hbranch
      _ = Bcard * e1 := mul_comm e1 Bcard
  · field_simp [he1.ne']

/-- Threaded end-to-end A.5: `b, s₀, T` and the good-tuple
moment bound come from `exists_good_shift_set` internally (at
the `hKζ` budget), and `a5_smoothed_lower_endtoend` concludes;
the ratio bound for `T` is retained for the orbit step. -/
theorem a5_smoothed_lower_of_good_shift_endtoend {Γ : Finset (AddChar G ℂ)}
    {ρ1 ρ2 lam θ ε : ℝ} {r m : ℕ}
    (hρ1nn : 0 ≤ ρ1) (hθnn : 0 ≤ θ) (hρ2pos : 0 < ρ2) (hlampos : 0 < lam)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεpos : 0 < ε) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hΓ : Γ.Nonempty) (hρbig : 4 * lam * ρ2 ≤ 2)
    {A1 A2 : Finset G}
    (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    (hA1B1 : A1 ⊆ bohrSet Γ ρ1) (hA2B1 : A2 ⊆ bohrSet Γ ρ1)
    (hwidth : ρ1 + 2 * (r : ℝ) * (lam * ρ2) ≤ (1 + θ) * ρ1)
    (hBsharp_le : ((bohrSet Γ ((1 + θ) * ρ1)).card : ℝ) ≤
      2 * ((bohrSet Γ ρ1).card : ℝ))
    (hKζ : 2 * (120 * (⌈Real.log
        (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ : ℝ) /
        ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ ≤
      (ε / (1000 * (r : ℝ))) ^
        ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (hF0 : ((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹)) x ≤
        ε / 16)
    (hrν : 2 * (1 / 2 : ℝ) ^ r ≤ ε * Real.sqrt
      (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
        ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) :
    ∃ (b : Fin m → G) (s0 : G) (T : Finset G), s0 ∈ T ∧
      T ⊆ bohrSet Γ (lam * ρ2) ∧
      (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
        ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
          (fun q => q.1 + q.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) ∧
      ∃ (Δ : Finset (AddChar G ℂ)) (ρ'' : ℝ), 0 < ρ'' ∧
        (∀ γ ∈ Finset.univ.filter
            (fun γ => (1 / 2 : ℝ) ≤ ‖fourierCoeff
              (densityOfSubset (T.image (· - s0))) γ‖),
          ∀ t ∈ bohrSet (Γ ∪ Δ) ρ'', ‖γ t - 1‖ ≤ ε * Real.sqrt
            (((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)) *
              ((A2.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) / 64) ∧
        1 + ε / 2 ≤ ((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ) *
          (∑ x : G, (((∑ y : G, probDensity A2 y * probDensity A1 (x + y)) : ℝ) : ℂ) *
            ((((bohrSet (Γ ∪ Δ) ρ'').card : ℂ))⁻¹ *
              (∑ t ∈ bohrSet (Γ ∪ Δ) ρ'', (∑ tt : Fin r → G,
                ((productWeight (fun _ : Fin r => probDensity (T.image (· - s0))) tt : ℝ) : ℂ) *
                  convExp (densityOfSubset A1) (fun z => densityOfSubset A2 (-z))
                    (x + t + ∑ j, tt j))))).re := by
  classical
  have hB0nn : (0 : ℝ) ≤ lam * ρ2 := mul_nonneg hlampos.le hρ2pos.le
  have hBsharpnn : (0 : ℝ) ≤ (1 + θ) * ρ1 :=
    mul_nonneg (by linarith [hθnn]) hρ1nn
  have hDne : (A2.image Neg.neg).Nonempty := hA2ne.image _
  have hp0 : 1 ≤ ⌈Real.log
      (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊ := by
    have hB1pos : (0 : ℝ) < ((bohrSet Γ ρ1).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ1nn⟩
    have hA1pos : (0 : ℝ) < (A1.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hA1ne
    have hαpos : (0 : ℝ) < (A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ) :=
      div_pos hA1pos hB1pos
    have hαle : (A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ) ≤ 1 := by
      rw [div_le_one hB1pos]
      exact_mod_cast Finset.card_le_card hA1B1
    have hlogpos : 0 < Real.log
        (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ))) := by
      refine Real.log_pos ?_
      rw [one_lt_div hαpos]
      linarith [hαle]
    exact Nat.ceil_pos.mpr hlogpos
  obtain ⟨b, T, hTsub, hratio, hgoodfull⟩ := exists_good_shift_set
    (D := A2.image Neg.neg)
    (Q := Finset.univ \ highSet A1 A2
      ((1 + 3 * ε / 4) *
        (((bohrSet Γ ρ1).card : ℝ) / (Fintype.card G : ℝ))⁻¹))
    (B0 := bohrSet Γ (lam * ρ2)) (Bsharp := bohrSet Γ ((1 + θ) * ρ1))
    (m := m) (u := 1 / (100 * (r : ℝ)))
    (p := ⌈Real.log (2 / ((A1.card : ℝ) / ((bohrSet Γ ρ1).card : ℝ)))⌉₊)
    (ζ := ε / (1000 * (r : ℝ)))
    hDne ⟨0, zero_mem_bohrSet hB0nn⟩ ⟨0, zero_mem_bohrSet hBsharpnn⟩ hm
    (by positivity)
    (by
      have h1 : (1 : ℝ) / (100 * (r : ℝ)) ≤ 1 / 100 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith [hr1]
      linarith [h1])
    hp0 (by positivity) hKζ
  have hTne : T.Nonempty := by
    have hDB0ne : (((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
        (fun q => q.1 + q.2)).Nonempty :=
      (hDne.product ⟨0, zero_mem_bohrSet hB0nn⟩).image _
    have hpos : (0 : ℝ) < (1 / 2) * (((A2.image Neg.neg).card : ℝ) /
        ((((A2.image Neg.neg) ×ˢ bohrSet Γ (lam * ρ2)).image
          (fun q => q.1 + q.2)).card : ℝ)) ^ m := by
      have hDpos : (0 : ℝ) < ((A2.image Neg.neg).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hDne
      have hDB0pos : (0 : ℝ) < ((((A2.image Neg.neg) ×ˢ
          bohrSet Γ (lam * ρ2)).image (fun q => q.1 + q.2)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hDB0ne
      positivity
    have hB0pos : (0 : ℝ) < ((bohrSet Γ (lam * ρ2)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hB0nn⟩
    have h1 : (0 : ℝ) < (T.card : ℝ) / ((bohrSet Γ (lam * ρ2)).card : ℝ) :=
      lt_of_lt_of_le hpos hratio
    have h2 := mul_pos h1 hB0pos
    rw [div_mul_cancel₀ _ hB0pos.ne'] at h2
    exact Finset.card_pos.mp (by exact_mod_cast h2)
  obtain ⟨s0, hs0T⟩ := hTne
  refine ⟨b, s0, T, hs0T, hTsub, hratio, ?_⟩
  exact a5_smoothed_lower_endtoend hρ1nn hθnn hρ2pos hlampos hε0 hε1 hεpos hr
    hΓ hρbig hA1ne hA2ne hs0T hA1B1 hA2B1 hTsub hwidth hBsharp_le
    (fun s hs => (hgoodfull s hs).1) hF0 hrν
/-- Paley–Zygmund mass rate from the third-moment bound
`e2 ≤ e1/a`: if `(1-θ)²e1a ≥ 1-ε/16` then
`(1-θ)²e1²/e2 ≥ 1-ε/16`. -/
theorem pz_mass_rate_of_cube_le {e1 e2 a ε θ : ℝ}
    (he1 : 0 < e1) (he2pos : 0 < e2) (ha : 0 < a)
    (he2le : e2 ≤ e1 / a) (hrate : 1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 * a) :
    1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 ^ 2 / e2 := by
  rw [le_div_iff₀ he2pos]
  have hnn : (0 : ℝ) ≤ (1 - θ) ^ 2 * e1 * a :=
    mul_nonneg (mul_nonneg (sq_nonneg (1 - θ)) he1.le) ha.le
  have h1 : (1 - θ) ^ 2 * e1 * a * e2 ≤ (1 - θ) ^ 2 * e1 * a * (e1 / a) :=
    mul_le_mul_of_nonneg_left he2le hnn
  have h2 : (1 - θ) ^ 2 * e1 * a * (e1 / a) = (1 - θ) ^ 2 * e1 ^ 2 := by
    field_simp [ha.ne']
  calc (1 - ε / 16) * e2 ≤ ((1 - θ) ^ 2 * e1 * a) * e2 :=
        mul_le_mul_of_nonneg_right hrate he2pos.le
    _ = (1 - θ) ^ 2 * e1 * a * e2 := by ring
    _ ≤ (1 - θ) ^ 2 * e1 ^ 2 := le_trans h1 (le_of_eq h2)

/-- Moment dichotomy for `wμ`: either the second moment `e1`
reaches the threshold and Paley–Zygmund gives mass
`≥ 1-ε/16` at level `θe1`, or `e1` is below threshold
(the uniform case). -/
theorem moment_dichotomy {A1 A2 Bfin : Finset G} {ε : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (hBne : Bfin.Nonempty)
    (hε0 : 0 ≤ ε)
    (hrate : ∀ θ : ℝ,
      θ * (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
        (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
      1 - ε / 16 ≤ (1 - θ) ^ 2 *
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) *
        ((A1.card : ℝ))) :
    (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      θ * (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
        (1 + 3 * ε / 4) / (Bfin.card : ℝ) ∧
      1 - ε / 16 ≤ (1 - θ) ^ 2 *
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ^ 2 /
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 3)) ∨
    (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
      (1 + 3 * ε / 4) / (Bfin.card : ℝ) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : ∑ z, wμ z = 1 := sum_probDensity_conv_eq_one hA1 hA2
  have hexpos : ∃ z : G, 0 < wμ z := by
    by_contra hc
    push_neg at hc
    have hall : ∀ z, wμ z = 0 := fun z =>
      le_antisymm (hc z) (hwμnn z)
    simp [hall] at hwμsum
  obtain ⟨z0, hz0⟩ := hexpos
  have he1pos : (0 : ℝ) < ∑ z, wμ z ^ 2 :=
    lt_of_lt_of_le (pow_pos hz0 2)
      (Finset.single_le_sum (fun z _ => pow_nonneg (hwμnn z) 2)
        (Finset.mem_univ z0))
  have he2pos : (0 : ℝ) < ∑ z, wμ z ^ 3 :=
    lt_of_lt_of_le (pow_pos hz0 3)
      (Finset.single_le_sum (fun z _ => pow_nonneg (hwμnn z) 3)
        (Finset.mem_univ z0))
  have hBcardpos : (0 : ℝ) < (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hA1cardpos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1
  rcases le_or_gt ((1 + 3 * ε / 4) / (Bfin.card : ℝ)) (∑ z, wμ z ^ 2) with hbranch | hunif
  · left
    obtain ⟨θ, hθ0, hθ1, hthresh⟩ :=
      exists_theta_threshold hBcardpos he1pos hε0 hbranch
    refine ⟨θ, hθ0, hθ1, hthresh, ?_⟩
    exact pz_mass_rate_of_cube_le he1pos he2pos hA1cardpos
      (sum_wmu_cube_le hA2) (hrate θ hthresh)
  · right
    exact hunif

/-- Dichotomy corollary for `hF0`: in the non-uniform branch
the initial average bound holds via `hF0_of_moments`; in the
uniform branch the second moment is below threshold. -/
theorem hF0_or_uniform {A1 A2 Bfin : Finset G} {ε : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (hBne : Bfin.Nonempty)
    (hε0 : 0 ≤ ε)
    (hrate : ∀ θ : ℝ,
      θ * (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
        (1 + 3 * ε / 4) / (Bfin.card : ℝ) →
      1 - ε / 16 ≤ (1 - θ) ^ 2 *
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) *
        ((A1.card : ℝ))) :
    (((A1.card : ℝ))⁻¹ * ∑ x ∈ A1,
      samplerF (A2.image Neg.neg)
        (Finset.univ \ highSet A1 A2
          ((1 + 3 * ε / 4) *
            (((Bfin.card : ℝ) / (Fintype.card G : ℝ)))⁻¹)) x ≤ ε / 16) ∨
    (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
      (1 + 3 * ε / 4) / (Bfin.card : ℝ) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : ∑ z, wμ z = 1 := sum_probDensity_conv_eq_one hA1 hA2
  have hexpos : ∃ z : G, 0 < wμ z := by
    by_contra hc
    push_neg at hc
    have hall : ∀ z, wμ z = 0 := fun z =>
      le_antisymm (hc z) (hwμnn z)
    simp [hall] at hwμsum
  obtain ⟨z0, hz0⟩ := hexpos
  have he2pos : (0 : ℝ) < ∑ z, wμ z ^ 3 :=
    lt_of_lt_of_le (pow_pos hz0 3)
      (Finset.single_le_sum (fun z _ => pow_nonneg (hwμnn z) 3)
        (Finset.mem_univ z0))
  rcases moment_dichotomy hA1 hA2 hBne hε0 hrate with
    ⟨θ, hθ0, hθ1, hthresh, hmass⟩ | hunif
  · refine Or.inl (hF0_of_moments hA1 hA2 hBne hθ0 hθ1 ?_ he2pos rfl (le_refl _)
      hthresh hmass)
    exact Finset.sum_nonneg fun z _ => pow_nonneg (hwμnn z) 2
  · exact Or.inr hunif
/-- Cauchy–Schwarz support bound: `1 ≤ |supp wμ| · ∑wμ²`. -/
theorem one_le_card_support_mul_sum_sq {A1 A2 : Finset G}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) :
    (1 : ℝ) ≤ ((Finset.univ.filter
        (fun z => 0 < ∑ y : G, probDensity A2 y * probDensity A1 (z + y))).card : ℝ) *
      (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  set S : Finset G := Finset.univ.filter (fun z => 0 < wμ z) with hSdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : ∑ z, wμ z = 1 := sum_probDensity_conv_eq_one hA1 hA2
  have hsumS : ∑ z ∈ S, wμ z = 1 := by
    have h := Finset.sum_subset (f := wμ) (Finset.filter_subset _ _)
      (fun z _ hz => by
        have hnot : ¬0 < wμ z := fun hpos => hz (Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, hpos⟩)
        exact le_antisymm (not_lt.mp hnot) (hwμnn z))
    rw [hwμsum] at h
    exact h
  have hsqS : ∑ z ∈ S, wμ z ^ 2 = ∑ z, wμ z ^ 2 := by
    have h := Finset.sum_subset (f := fun z => wμ z ^ 2) (Finset.filter_subset _ _)
      (fun z _ hz => by
        have hnot : ¬0 < wμ z := fun hpos => hz (Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, hpos⟩)
        have hz0 : wμ z = 0 := le_antisymm (not_lt.mp hnot) (hwμnn z)
        rw [hz0]
        simp)
    exact h
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S wμ (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow] at hCS
  rw [hsumS, hsqS] at hCS
  have hcard : (∑ _z ∈ S, (1 : ℝ)) = (S.card : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard] at hCS
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ (∑ z, wμ z ^ 2) * (S.card : ℝ) := hCS
    _ = (S.card : ℝ) * (∑ z, wμ z ^ 2) := mul_comm _ _

/-- Uniform branch support bound: if `∑wμ² < (1+3ε/4)/|Bfin|`
then `|supp wμ| > |Bfin|/(1+3ε/4)`. -/
theorem card_support_gt_of_uniform {A1 A2 Bfin : Finset G} {ε : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (hBne : Bfin.Nonempty)
    (hε0 : 0 ≤ ε)
    (huniform : (∑ z : G,
        (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
      (1 + 3 * ε / 4) / (Bfin.card : ℝ)) :
    (Bfin.card : ℝ) / (1 + 3 * ε / 4) <
      ((Finset.univ.filter
        (fun z => 0 < ∑ y : G, probDensity A2 y * probDensity A1 (z + y))).card : ℝ) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  set S : Finset G := Finset.univ.filter (fun z => 0 < wμ z) with hSdef
  show (Bfin.card : ℝ) / (1 + 3 * ε / 4) < (S.card : ℝ)
  have hBcardpos : (0 : ℝ) < (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hCS : (1 : ℝ) ≤ (S.card : ℝ) * (∑ z, wμ z ^ 2) :=
    one_le_card_support_mul_sum_sq hA1 hA2
  have he1nn : (0 : ℝ) ≤ ∑ z, wμ z ^ 2 :=
    Finset.sum_nonneg fun z _ => pow_nonneg
      (Finset.sum_nonneg fun y _ =>
        mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)) 2
  have he1pos : (0 : ℝ) < ∑ z, wμ z ^ 2 := by
    rcases he1nn.eq_or_lt with h | h
    · rw [← h, mul_zero] at hCS
      exact absurd hCS (by norm_num)
    · exact h
  have hcardpos : (0 : ℝ) < (S.card : ℝ) := by
    have hpos : (0 : ℝ) < (S.card : ℝ) * (∑ z, wμ z ^ 2) :=
      lt_of_lt_of_le one_pos hCS
    rcases mul_pos_iff.mp hpos with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · linarith [h2, he1pos]
  have hlt : (1 : ℝ) < (S.card : ℝ) * ((1 + 3 * ε / 4) / (Bfin.card : ℝ)) := by
    calc (1 : ℝ) ≤ (S.card : ℝ) * (∑ z, wμ z ^ 2) := hCS
      _ < (S.card : ℝ) * ((1 + 3 * ε / 4) / (Bfin.card : ℝ)) :=
          mul_lt_mul_of_pos_left huniform hcardpos
  have hdenom : (0 : ℝ) < 1 + 3 * ε / 4 := by linarith [hε0]
  rw [div_lt_iff₀ hdenom]
  have h2 : (S.card : ℝ) * ((1 + 3 * ε / 4) / (Bfin.card : ℝ)) =
      ((S.card : ℝ) * (1 + 3 * ε / 4)) / (Bfin.card : ℝ) := by
    ring
  rw [h2] at hlt
  have h3 := (lt_div_iff₀ hBcardpos).mp hlt
  linarith [h3]

/-- Strong second moment supplies the mass-rate hypothesis:
if `θe1 = (1+3ε/4)/|B|` and
`1-ε/16 ≤ (e1-(1+3ε/4)/|B|)²·|A1|/e1`, then
`1-ε/16 ≤ (1-θ)²e1|A1|`. -/
theorem rate_of_strong_e1 {Bcard Acard e1 ε θ : ℝ}
    (hB : 0 < Bcard) (hA : 0 < Acard) (he1 : 0 < e1) (hε : 0 ≤ ε)
    (hθ : θ * e1 = (1 + 3 * ε / 4) / Bcard)
    (hstrong : 1 - ε / 16 ≤
      (e1 - (1 + 3 * ε / 4) / Bcard) ^ 2 * Acard / e1) :
    1 - ε / 16 ≤ (1 - θ) ^ 2 * e1 * Acard := by
  have hθeq : θ = ((1 + 3 * ε / 4) / Bcard) / e1 :=
    (eq_div_iff he1.ne').mpr hθ
  have h1θ : 1 - θ = (e1 - (1 + 3 * ε / 4) / Bcard) / e1 := by
    rw [hθeq]
    field_simp [he1.ne']
  have heq : (1 - θ) ^ 2 * e1 * Acard =
      (e1 - (1 + 3 * ε / 4) / Bcard) ^ 2 * Acard / e1 := by
    rw [h1θ]
    field_simp [he1.ne']
  rw [heq]
  exact hstrong
/-- `ν`/`r` instantiation package: for `0 < ε ≤ 1` and
`A1 A2 ⊆ B1` nonempty, `ν = ε√(α₁α₂)/64` satisfies
`0 < ν ≤ 1` and some `r ≥ 1` has `2·2^(−r) ≤ ν` (the `hrν`
input, via `exists_nat_two_mul_half_pow_le`). -/
theorem exists_nu_spec {A1 A2 B1 : Finset G} {ε : ℝ}
    (hB1 : B1.Nonempty) (hA1B1 : A1 ⊆ B1) (hA2B1 : A2 ⊆ B1)
    (hA1ne : A1.Nonempty) (hA2ne : A2.Nonempty)
    (hεpos : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ν : ℝ, ν = ε * Real.sqrt
        (((A1.card : ℝ) / (B1.card : ℝ)) * ((A2.card : ℝ) / (B1.card : ℝ))) / 64 ∧
      0 < ν ∧ ν ≤ 1 ∧ ∃ r : ℕ, 1 ≤ r ∧ 2 * (1 / 2 : ℝ) ^ r ≤ ν := by
  classical
  have hB1pos : (0 : ℝ) < (B1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hB1
  have hA1pos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1ne
  have hA2pos : (0 : ℝ) < (A2.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA2ne
  set ν : ℝ := ε * Real.sqrt
    (((A1.card : ℝ) / (B1.card : ℝ)) * ((A2.card : ℝ) / (B1.card : ℝ))) / 64
    with hνdef
  have hνpos : 0 < ν := by
    rw [hνdef]
    exact div_pos (mul_pos hεpos (Real.sqrt_pos.mpr
      (mul_pos (div_pos hA1pos hB1pos) (div_pos hA2pos hB1pos)))) (by norm_num)
  have hνle1 : ν ≤ 1 := by
    have hα1 : (A1.card : ℝ) / (B1.card : ℝ) ≤ 1 := by
      rw [div_le_one hB1pos]
      exact_mod_cast Finset.card_le_card hA1B1
    have hα2 : (A2.card : ℝ) / (B1.card : ℝ) ≤ 1 := by
      rw [div_le_one hB1pos]
      exact_mod_cast Finset.card_le_card hA2B1
    have hsqrtle : Real.sqrt
        (((A1.card : ℝ) / (B1.card : ℝ)) * ((A2.card : ℝ) / (B1.card : ℝ))) ≤ 1 := by
      calc Real.sqrt
            (((A1.card : ℝ) / (B1.card : ℝ)) * ((A2.card : ℝ) / (B1.card : ℝ)))
          ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by
              calc ((A1.card : ℝ) / (B1.card : ℝ)) *
                    ((A2.card : ℝ) / (B1.card : ℝ))
                  ≤ 1 * 1 :=
                    mul_le_mul hα1 hα2 (div_nonneg hA2pos.le hB1pos.le)
                      (by norm_num)
                _ = 1 := mul_one 1)
        _ = 1 := Real.sqrt_one
    have hεsqrt : ε * Real.sqrt
        (((A1.card : ℝ) / (B1.card : ℝ)) * ((A2.card : ℝ) / (B1.card : ℝ))) ≤ 1 := by
      calc ε * Real.sqrt
            (((A1.card : ℝ) / (B1.card : ℝ)) * ((A2.card : ℝ) / (B1.card : ℝ)))
          ≤ 1 * 1 := mul_le_mul hε1 hsqrtle (Real.sqrt_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    rw [hνdef, div_le_one (by norm_num : (0 : ℝ) < 64)]
    linarith [hεsqrt]
  obtain ⟨r0, hr0⟩ := exists_nat_two_mul_half_pow_le hνpos
  refine ⟨ν, rfl, hνpos, hνle1, r0 + 1, Nat.le_add_left 1 r0, ?_⟩
  calc 2 * (1 / 2 : ℝ) ^ (r0 + 1) ≤ 2 * (1 / 2 : ℝ) ^ r0 := by
        have hle : (1 / 2 : ℝ) ^ (r0 + 1) ≤ (1 / 2 : ℝ) ^ r0 := by
          rw [pow_succ]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r0 := by positivity
          linarith [hnn]
        exact mul_le_mul_of_nonneg_left hle (by norm_num)
    _ ≤ ν := hr0
/-- Three-way moment dichotomy for `wμ`: writing
`e1 = ∑z, wμ(z)²`, `e2 = ∑z, wμ(z)³` and
`thr = (1 + 3ε/4) / |Bfin|`, either `e1 < thr` (uniform case),
or `thr ≤ e1` but `(e1 - thr)²|A1|/e1 < 1 - ε/16` (intermediate
case), or there is `θ ∈ [0,1]` with `θe1 = thr` and
Paley–Zygmund mass rate `1 - ε/16 ≤ (1-θ)²e1²/e2` (strong case,
via `exists_theta_threshold`, `rate_of_strong_e1` and
`pz_mass_rate_of_cube_le` with `sum_wmu_cube_le`). -/
theorem three_way_moment_dichotomy {A1 A2 Bfin : Finset G} {ε : ℝ}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (hBne : Bfin.Nonempty)
    (hε0 : 0 ≤ ε) :
    ((∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
        (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ∨
    (((1 + 3 * ε / 4) / (Bfin.card : ℝ) ≤
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2)) ∧
      (((∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) -
          (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ^ 2 * (A1.card : ℝ) /
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) <
        1 - ε / 16)) ∨
    (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      θ * (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) =
        (1 + 3 * ε / 4) / (Bfin.card : ℝ) ∧
      1 - ε / 16 ≤ (1 - θ) ^ 2 *
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ^ 2 /
        (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 3)) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : ∑ z, wμ z = 1 := sum_probDensity_conv_eq_one hA1 hA2
  have hexpos : ∃ z : G, 0 < wμ z := by
    by_contra hc
    have hall : ∀ z, wμ z = 0 := by
      intro z
      have hnot : ¬ 0 < wμ z := fun hz => hc ⟨z, hz⟩
      exact le_antisymm (not_lt.mp hnot) (hwμnn z)
    simp [hall] at hwμsum
  obtain ⟨z0, hz0⟩ := hexpos
  have he1pos : (0 : ℝ) < ∑ z, wμ z ^ 2 :=
    lt_of_lt_of_le (pow_pos hz0 2)
      (Finset.single_le_sum (fun z _ => pow_nonneg (hwμnn z) 2)
        (Finset.mem_univ z0))
  have he2pos : (0 : ℝ) < ∑ z, wμ z ^ 3 :=
    lt_of_lt_of_le (pow_pos hz0 3)
      (Finset.single_le_sum (fun z _ => pow_nonneg (hwμnn z) 3)
        (Finset.mem_univ z0))
  have hBcardpos : (0 : ℝ) < (Bfin.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hA1cardpos : (0 : ℝ) < (A1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA1
  rcases le_or_gt ((1 + 3 * ε / 4) / (Bfin.card : ℝ)) (∑ z, wμ z ^ 2) with
    hbranch | hunif
  · rcases le_or_gt (1 - ε / 16)
        (((∑ z, wμ z ^ 2) - (1 + 3 * ε / 4) / (Bfin.card : ℝ)) ^ 2 *
          (A1.card : ℝ) / (∑ z, wμ z ^ 2)) with hstrong | hinter
    · obtain ⟨θ, hθ0, hθ1, hthresh⟩ :=
        exists_theta_threshold hBcardpos he1pos hε0 hbranch
      have hrate := rate_of_strong_e1 hBcardpos hA1cardpos he1pos hε0
        hthresh hstrong
      have hmass := pz_mass_rate_of_cube_le he1pos he2pos hA1cardpos
        (sum_wmu_cube_le hA2) hrate
      exact Or.inr (Or.inr ⟨θ, hθ0, hθ1, hthresh, hmass⟩)
    · exact Or.inr (Or.inl ⟨hbranch, hinter⟩)
  · exact Or.inl hunif

/-- Support bound valid in all cases (in particular the
intermediate case, where no bound of the shape
`|supp wμ| ≥ |Bfin|/(1+3ε/4)` is available): from
`1 ≤ |supp wμ| · ∑wμ²` (`one_le_card_support_mul_sum_sq`) and
`∑wμ² > 0`, `1 / ∑wμ² ≤ |supp wμ|`. -/
theorem card_support_ge_inv {A1 A2 : Finset G}
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) :
    1 / (∑ z : G, (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ^ 2) ≤
      ((Finset.univ.filter
        (fun z => 0 < ∑ y : G, probDensity A2 y * probDensity A1 (z + y))).card : ℝ) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hwμsum : ∑ z, wμ z = 1 := sum_probDensity_conv_eq_one hA1 hA2
  have hexpos : ∃ z : G, 0 < wμ z := by
    by_contra hc
    have hall : ∀ z, wμ z = 0 := by
      intro z
      have hnot : ¬ 0 < wμ z := fun hz => hc ⟨z, hz⟩
      exact le_antisymm (not_lt.mp hnot) (hwμnn z)
    simp [hall] at hwμsum
  obtain ⟨z0, hz0⟩ := hexpos
  have he1pos : (0 : ℝ) < ∑ z, wμ z ^ 2 :=
    lt_of_lt_of_le (pow_pos hz0 2)
      (Finset.single_le_sum (fun z _ => pow_nonneg (hwμnn z) 2)
        (Finset.mem_univ z0))
  have hCS : (1 : ℝ) ≤ ((Finset.univ.filter (fun z => 0 < wμ z)).card : ℝ) *
      (∑ z, wμ z ^ 2) :=
    one_le_card_support_mul_sum_sq hA1 hA2
  rw [div_le_iff₀ he1pos]
  exact hCS

/-- Pointwise bound by the square root of the second moment:
`wμ(z) ≤ √e1`, since `wμ(z)² ≤ ∑wμ²` (`Finset.single_le_sum`). -/
theorem wmu_le_sqrt_sum_sq {A1 A2 : Finset G} (z : G) :
    (∑ y : G, probDensity A2 y * probDensity A1 (z + y)) ≤
      Real.sqrt (∑ x : G, (∑ y : G, probDensity A2 y * probDensity A1 (x + y)) ^ 2) := by
  classical
  set wμ : G → ℝ := fun z => ∑ y : G, probDensity A2 y * probDensity A1 (z + y)
    with hwμdef
  have hwμnn : ∀ z, 0 ≤ wμ z := fun z =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (probDensity_nonneg A2 y) (probDensity_nonneg A1 _)
  have hle : wμ z ^ 2 ≤ ∑ x, wμ x ^ 2 :=
    Finset.single_le_sum (fun x _ => pow_nonneg (hwμnn x) 2) (Finset.mem_univ z)
  calc wμ z = Real.sqrt (wμ z ^ 2) := (Real.sqrt_sq (hwμnn z)).symm
    _ ≤ Real.sqrt (∑ x, wμ x ^ 2) := Real.sqrt_le_sqrt hle

omit [Fintype G] in
/-- Cardinality of a translate: translating by `-s₀` is injective,
so `|T.image (· - s₀)| = |T|`. Downstream `X = T.image (· - s₀)`. -/
theorem card_image_sub_right_eq (T : Finset G) (s0 : G) :
    (T.image (· - s0)).card = T.card :=
  Finset.card_image_of_injective T (Equiv.subRight s0).injective

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Rational form of the ratio inversion: from
`(1/2) * q^m ≤ |T|/|B₀|` derive `2|B₀|/|T| ≤ 4 / q^m`.
Only `0 < |T|`, `0 < |B₀|`, `0 < q` are used. -/
theorem two_mul_card_div_card_le_of_ratio {T B0 : Finset G} {m : ℕ} {q : ℝ}
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hq0 : 0 < q)
    (hratio : (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ)) :
    2 * (B0.card : ℝ) / (T.card : ℝ) ≤ 4 / q ^ m := by
  have hqmpos : (0 : ℝ) < q ^ m := pow_pos hq0 m
  have h1 : (1 / 2 : ℝ) * q ^ m * (B0.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hB0pos).mp hratio
  have h2 : 2 * (B0.card : ℝ) * q ^ m =
      4 * ((1 / 2 : ℝ) * q ^ m * (B0.card : ℝ)) := by ring
  rw [div_le_div_iff₀ hTpos hqmpos, h2]
  linarith [h1]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- Logarithmic budget: from `(1/2) * q^m ≤ |T|/|B₀|` derive
`Real.log (2|B₀|/|T|) ≤ m * Real.log (2/q) + Real.log 4`, via
`2|B₀|/|T| ≤ 4 / q^m`, `Real.log_le_log`, `Real.log_div`, and
`Real.log_pow` (the final inequality drops the nonnegative term
`m * Real.log 2`). The hypothesis `_hq1 : q ≤ 1` records the
downstream range of `q`; only `0 < q` is needed for the estimate. -/
theorem log_two_mul_card_div_card_le_of_ratio {T B0 : Finset G} {m : ℕ} {q : ℝ}
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hq0 : 0 < q) (_hq1 : q ≤ 1)
    (hratio : (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ)) :
    Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤
      (m : ℝ) * Real.log (2 / q) + Real.log 4 := by
  have hle : 2 * (B0.card : ℝ) / (T.card : ℝ) ≤ 4 / q ^ m :=
    two_mul_card_div_card_le_of_ratio hTpos hB0pos hq0 hratio
  have hpos : (0 : ℝ) < 2 * (B0.card : ℝ) / (T.card : ℝ) :=
    div_pos (mul_pos (by norm_num) hB0pos) hTpos
  have hlogle : Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤
      Real.log (4 / q ^ m) :=
    Real.log_le_log hpos hle
  have hlogeq : Real.log (4 / q ^ m) = Real.log 4 - (m : ℝ) * Real.log q := by
    rw [Real.log_div (by norm_num) (pow_ne_zero m hq0.ne'), Real.log_pow]
  have hlog2q : Real.log (2 / q) = Real.log 2 - Real.log q :=
    Real.log_div (by norm_num) hq0.ne'
  refine le_trans hlogle ?_
  rw [hlogeq, hlog2q]
  have hmnn : (0 : ℝ) ≤ (m : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg m) (Real.log_pos (by norm_num)).le
  have heq : (m : ℝ) * (Real.log 2 - Real.log q) + Real.log 4 =
      (Real.log 4 - (m : ℝ) * Real.log q) + (m : ℝ) * Real.log 2 := by ring
  rw [heq]
  linarith [hmnn]

omit [Fintype G] in
/-- Combined orbit-compression budget (abstract form): there is an
explicit budget `bound = m * Real.log (2/q) + Real.log 4` with
`Real.log (2|B₀|/|T|) ≤ bound` and `|T.image (· - s₀)| = |T|`.
This is the proved quantitative content behind audit equation (11)’s
left-hand side; the `O(ε⁻¹ r² L(α₁') L(α₂'))` bound for the budget
and the Schoen–Sisask Proposition 5.3 budget `D ≍ 1 + log (2|B₀|/|T|)`
of equations (12)–(13) remain downstream (see module docstring). -/
theorem orbit_compression_budget {T B0 : Finset G} {m : ℕ} {q : ℝ} {s0 : G}
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hratio : (1 / 2 : ℝ) * q ^ m ≤ (T.card : ℝ) / (B0.card : ℝ)) :
    ∃ bound : ℝ,
      Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
      (T.image (· - s0)).card = T.card ∧
      bound = (m : ℝ) * Real.log (2 / q) + Real.log 4 := by
  refine ⟨(m : ℝ) * Real.log (2 / q) + Real.log 4, ?_, ?_, rfl⟩
  · exact log_two_mul_card_div_card_le_of_ratio hTpos hB0pos hq0 hq1 hratio
  · exact card_image_sub_right_eq T s0
omit [Fintype G] in
/-- The extension ratio `q = |D| / |D + B0|` lies in `(0, 1]` whenever
`D`, `B0` are nonempty and `0 ∈ B0`: then `D ⊆ D + B0` (each `d ∈ D`
is `d + 0`), so `|D| ≤ |D + B0|`, and both cards are positive. -/
theorem q_glue {D B0 : Finset G} (hD : D.Nonempty) (hB0 : B0.Nonempty)
    (h0B0 : (0 : G) ∈ B0) :
    0 < (D.card : ℝ) /
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ∧
      (D.card : ℝ) /
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤ 1 := by
  have hsub : D ⊆ (D ×ˢ B0).image (fun p => p.1 + p.2) := by
    intro x hx
    exact Finset.mem_image.mpr
      ⟨(x, (0 : G)), Finset.mem_product.mpr ⟨hx, h0B0⟩, by simp⟩
  have hcard : (D.card : ℝ) ≤
      (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hD
  have hDB0ne : ((D ×ˢ B0).image (fun p => p.1 + p.2)).Nonempty :=
    (hD.product hB0).image _
  have hDB0pos : (0 : ℝ) <
      (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hDB0ne
  exact ⟨div_pos hDpos hDB0pos, (div_le_one hDB0pos).mpr hcard⟩

omit [Fintype G] in
/-- `orbit_compression_budget` instantiated at
`q = |D| / |D + B0|`: from `D`, `B0` nonempty, `0 ∈ B0` and the ratio
`(1/2) * q ^ m ≤ |T| / |B0|` (as produced by
`sampler_hiter_of_good_shift`), the budget
`m * Real.log (2 / q) + Real.log 4` bounds `Real.log (2|B0| / |T|)`. -/
theorem orbit_budget_instantiated {D B0 T : Finset G} {m : ℕ} {s0 : G}
    (hD : D.Nonempty) (hB0 : B0.Nonempty) (h0B0 : (0 : G) ∈ B0)
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hratio : (1 / 2 : ℝ) *
        ((D.card : ℝ) /
          (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ)) :
    ∃ bound : ℝ,
      Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
      (T.image (· - s0)).card = T.card ∧
      bound = (m : ℝ) * Real.log (2 /
          ((D.card : ℝ) /
            (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ))) +
        Real.log 4 := by
  obtain ⟨hq0, hq1⟩ := q_glue hD hB0 h0B0
  exact orbit_compression_budget hTpos hB0pos hq0 hq1 hratio

omit [Fintype G] in
/-- Card form of `orbit_budget_instantiated`: since
`2 / q = 2 * |D + B0| / |D|`, the budget is also
`m * Real.log (2 * |D + B0| / |D|) + Real.log 4` — the form in which
`card_image_add_bohr_le_two` (`|D + B0| ≤ 2 |Bohr(Γ, ρ₂)|`) will be
applied for audit (11). -/
theorem orbit_budget_instantiated_card_form {D B0 T : Finset G} {m : ℕ}
    {s0 : G}
    (hD : D.Nonempty) (hB0 : B0.Nonempty) (h0B0 : (0 : G) ∈ B0)
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hratio : (1 / 2 : ℝ) *
        ((D.card : ℝ) /
          (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ)) :
    ∃ bound : ℝ,
      Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
      (T.image (· - s0)).card = T.card ∧
      bound = (m : ℝ) * Real.log (2 *
          (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) /
          (D.card : ℝ)) +
        Real.log 4 := by
  obtain ⟨bound, hlog, hcardimg, hbound⟩ :=
    orbit_budget_instantiated hD hB0 h0B0 hTpos hB0pos hratio
  refine ⟨bound, hlog, hcardimg, ?_⟩
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hD
  have hDB0ne : ((D ×ˢ B0).image (fun p => p.1 + p.2)).Nonempty :=
    (hD.product hB0).image _
  have hDB0pos : (0 : ℝ) <
      (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hDB0ne
  have heq : (2 : ℝ) / ((D.card : ℝ) /
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) =
      2 * (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) /
        (D.card : ℝ) := by
    field_simp [hDpos.ne', hDB0pos.ne']
  rw [hbound, heq]
/-- Quantitative moment-parameter choice: for any `p ≥ 1`, `u, ζ > 0`,
some `m ≥ 1` with `m ≤ 2 * (120p / u) / ζ + 2` makes the Chernoff
budget `2(120p / (mu))^p ≤ ζ^p` hold (take `m = ⌈2K/ζ⌉₊ + 1` with
`K = 120p / u`, so `120p / (mu) = K / m ≤ ζ / 2`). -/
theorem exists_moment_param_bounded {p : ℕ} (hp : 1 ≤ p) {u ζ : ℝ}
    (hu : 0 < u) (hζ : 0 < ζ) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 2 * (120 * (p : ℝ) / u) / ζ + 2 ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * u)) ^ p ≤ ζ ^ p := by
  classical
  set K : ℝ := 120 * (p : ℝ) / u with hKdef
  have hKnn : (0 : ℝ) ≤ K := by positivity
  have hxnn : (0 : ℝ) ≤ 2 * K / ζ :=
    div_nonneg (by linarith [hKnn]) hζ.le
  set m : ℕ := ⌈2 * K / ζ⌉₊ + 1 with hmdef
  have hmcast : (m : ℝ) = (⌈2 * K / ζ⌉₊ : ℝ) + 1 := by
    rw [hmdef]
    push_cast
    ring
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    rw [hmcast]
    have : (0 : ℝ) ≤ (⌈2 * K / ζ⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hm1 : 1 ≤ m := by omega
  -- Upper bound on `m` from `Nat.ceil_lt_add_one`.
  have hupper : (m : ℝ) ≤ 2 * (120 * (p : ℝ) / u) / ζ + 2 := by
    have hceil := Nat.ceil_lt_add_one hxnn
    rw [hmcast]
    have heq : 2 * (120 * (p : ℝ) / u) / ζ = 2 * K / ζ := by rw [hKdef]
    rw [heq]
    linarith [hceil]
  -- Lower bound on `m` from `Nat.le_ceil`: `2K/ζ < m`.
  have hmgt : 2 * K / ζ < (m : ℝ) := by
    rw [hmcast]
    have hle := Nat.le_ceil (2 * K / ζ)
    linarith [hle]
  have hmK : K / (m : ℝ) ≤ ζ / 2 := by
    have h1 : K < (m : ℝ) * (ζ / 2) := by
      have h2 := mul_lt_mul_of_pos_right hmgt (show (0 : ℝ) < ζ / 2 by linarith [hζ])
      have heq : (2 * K / ζ) * (ζ / 2) = K := by field_simp [hζ.ne']
      rwa [heq] at h2
    rw [div_le_iff₀ hmpos]
    calc K ≤ (m : ℝ) * (ζ / 2) := le_of_lt h1
      _ = ζ / 2 * (m : ℝ) := by ring
  have heq1 : 120 * (p : ℝ) / ((m : ℝ) * u) = K / (m : ℝ) := by
    rw [hKdef]
    field_simp [hu.ne', hmpos.ne']
  refine ⟨m, hm1, hupper, ?_⟩
  rw [heq1]
  have hple : (K / (m : ℝ)) ^ p ≤ (ζ / 2) ^ p :=
    pow_le_pow_left₀ (div_nonneg hKnn hmpos.le) hmK p
  have h2p : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hζp : (0 : ℝ) ≤ ζ ^ p := by positivity
  calc 2 * (K / (m : ℝ)) ^ p ≤ 2 * (ζ / 2) ^ p :=
        mul_le_mul_of_nonneg_left hple (by norm_num)
    _ = (2 / 2 ^ p) * ζ ^ p := by
        rw [div_pow]
        field_simp
    _ ≤ 1 * ζ ^ p :=
        mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity : (0 : ℝ) < 2 ^ p)).mpr h2p) hζp
    _ = ζ ^ p := one_mul _

/-- A.5-specialized quantitative choice: at `u = 1/(100r)`,
`ζ = ε/(1000r)`, some `1 ≤ m ≤ 2 * (120p / (1/(100r))) / (ε/(1000r)) + 2`
satisfies the budget at any exponent `p ≥ 1`. -/
theorem exists_moment_param_a5_bounded {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 2 * (120 * (p : ℝ) / (1 / (100 * (r : ℝ)))) /
        (ε / (1000 * (r : ℝ))) + 2 ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p :=
  exists_moment_param_bounded hp (by positivity) (by positivity)

/-- Simplified A.5 upper bound: the raw bound
`2 * (120p / (1/(100r))) / (ε/(1000r))` equals
`24000000 * p * r^2 / ε` (since `1/u = 100r` and `1/ζ = 1000r/ε`,
giving `2 * 120p * 100r * 1000r / ε`). -/
theorem exists_moment_param_a5_bounded_simplified {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} {r : ℕ}
    (hε : 0 < ε) (hr : (0 : ℝ) < (r : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε + 2 ∧
      2 * (120 * (p : ℝ) / ((m : ℝ) * (1 / (100 * (r : ℝ))))) ^ p ≤
        (ε / (1000 * (r : ℝ))) ^ p := by
  obtain ⟨m, hm1, hupper, hbudget⟩ :=
    exists_moment_param_a5_bounded hp hε hr
  refine ⟨m, hm1, ?_, hbudget⟩
  have heq : 2 * (120 * (p : ℝ) / (1 / (100 * (r : ℝ)))) /
        (ε / (1000 * (r : ℝ))) =
      24000000 * (p : ℝ) * (r : ℝ) ^ 2 / ε := by
    field_simp [hr.ne', hε.ne']
    ring
  rwa [heq] at hupper
omit [Fintype G] in
/-- Explicit budget bound for audit equation (11), with abstract
finsets `D`, `B0 = Bohr(Γ, λρ₂)`, `B2 = Bohr(Γ, ρ₂)` (no Bohr unfolding
here) and the choice `p₀ = ⌈Real.log (2 / α₁)⌉₊` of equation (6)
substituted literally.  From `orbit_budget_instantiated_card_form`
the budget is `(m : ℝ) * Real.log (2 * |D + B0| / |D|) + Real.log 4`;
the hypotheses `|D + B0| ≤ 2|B2|` (as supplied e.g. by
`card_image_add_bohr_le_two`) and `α₂|B2| ≤ |D|` give
`2|D + B0| / |D| ≤ 4 / α₂`, and
`(m : ℝ) ≤ 24000000 * p₀ * r² / ε + 2` (as supplied e.g. by
`exists_moment_param_a5_bounded_simplified` at `p = p₀`) then bounds
the budget by
`(24000000 * p₀ * r² / ε + 2) * Real.log (4 / α₂) + Real.log 4`. -/
theorem explicit_budget_bound_audit11 {D B0 B2 T : Finset G} {m : ℕ}
    {s0 : G} {α1 α2 ε : ℝ} {r : ℕ}
    (hDne : D.Nonempty) (hB0ne : B0.Nonempty) (h0B0 : (0 : G) ∈ B0)
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hratio : (1 / 2 : ℝ) *
        ((D.card : ℝ) /
          (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ))
    (hDB0le : (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤
        2 * (B2.card : ℝ))
    (hα2pos : 0 < α2) (hα2le : α2 ≤ 1)
    (hDge : α2 * (B2.card : ℝ) ≤ (D.card : ℝ))
    (hα1pos : 0 < α1) (hα1le : α1 ≤ 1)
    (hm : (m : ℝ) ≤ 24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2) :
    ∃ bound : ℝ,
      Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
      (T.image (· - s0)).card = T.card ∧
      bound ≤ (24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2) *
          Real.log (4 / α2) + Real.log 4 := by
  obtain ⟨bound0, hlog, hcardimg, hbound0⟩ :=
    orbit_budget_instantiated_card_form (s0 := s0) hDne hB0ne h0B0
      hTpos hB0pos hratio
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hDne
  -- `p₀ = ⌈log (2 / α₁)⌉₊ ≤ log (2 / α₁) + 1`, proved inline (it is
  -- used in `explicit_budget_bound_audit11_log_alpha1` below).
  have hlogα1nn : 0 ≤ Real.log (2 / α1) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hα1pos]
    linarith [hα1le]
  have _hp0ceil : (⌈Real.log (2 / α1)⌉₊ : ℝ) ≤ Real.log (2 / α1) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hlogα1nn)
  -- Ratio bound: `2|D + B0| / |D| ≤ 4 / α₂`.
  have hratiole : 2 * (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) /
        (D.card : ℝ) ≤ 4 / α2 := by
    rw [div_le_div_iff₀ hDpos hα2pos]
    calc (2 * (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) * α2
        = 2 * α2 * (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) := by ring
      _ ≤ 2 * α2 * (2 * (B2.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hDB0le (by linarith [hα2pos.le])
      _ = 4 * (α2 * (B2.card : ℝ)) := by ring
      _ ≤ 4 * (D.card : ℝ) :=
          mul_le_mul_of_nonneg_left hDge (by norm_num)
  have hDB0pos : (0 : ℝ) <
      (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) := by
    have hDB0ne : ((D ×ˢ B0).image (fun p => p.1 + p.2)).Nonempty :=
      (hDne.product hB0ne).image _
    exact_mod_cast Finset.card_pos.mpr hDB0ne
  have hlogle : Real.log (2 *
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) / (D.card : ℝ)) ≤
      Real.log (4 / α2) :=
    Real.log_le_log (div_pos (mul_pos (by norm_num) hDB0pos) hDpos) hratiole
  have hlogα2nn : 0 ≤ Real.log (4 / α2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hα2pos]
    linarith [hα2le]
  have hstep1 : (m : ℝ) * Real.log (2 *
        (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) / (D.card : ℝ)) ≤
      (m : ℝ) * Real.log (4 / α2) :=
    mul_le_mul_of_nonneg_left hlogle (Nat.cast_nonneg m)
  have hstep2 : (m : ℝ) * Real.log (4 / α2) ≤
      (24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2) *
        Real.log (4 / α2) :=
    mul_le_mul_of_nonneg_right hm hlogα2nn
  refine ⟨bound0, hlog, hcardimg, ?_⟩
  rw [hbound0]
  linarith [hstep1, hstep2]

omit [Fintype G] in
/-- Audit equation (11) with `p₀ = ⌈Real.log (2 / α₁)⌉₊ ≤
Real.log (2 / α₁) + 1` eliminated via `Nat.ceil_lt_add_one`: the
same budget, bounded by the `L(α₁') = Real.log (2 / α₁)` form.
Needs `0 < ε` (in addition to the hypotheses of
`explicit_budget_bound_audit11`) to compare the two coefficients. -/
theorem explicit_budget_bound_audit11_log_alpha1 {D B0 B2 T : Finset G} {m : ℕ}
    {s0 : G} {α1 α2 ε : ℝ} {r : ℕ}
    (hDne : D.Nonempty) (hB0ne : B0.Nonempty) (h0B0 : (0 : G) ∈ B0)
    (hTpos : 0 < (T.card : ℝ)) (hB0pos : 0 < (B0.card : ℝ))
    (hratio : (1 / 2 : ℝ) *
        ((D.card : ℝ) /
          (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ)) ^ m ≤
        (T.card : ℝ) / (B0.card : ℝ))
    (hDB0le : (((D ×ˢ B0).image (fun p => p.1 + p.2)).card : ℝ) ≤
        2 * (B2.card : ℝ))
    (hα2pos : 0 < α2) (hα2le : α2 ≤ 1)
    (hDge : α2 * (B2.card : ℝ) ≤ (D.card : ℝ))
    (hα1pos : 0 < α1) (hα1le : α1 ≤ 1)
    (hm : (m : ℝ) ≤ 24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2)
    (hε : 0 < ε) :
    ∃ bound : ℝ,
      Real.log (2 * (B0.card : ℝ) / (T.card : ℝ)) ≤ bound ∧
      (T.image (· - s0)).card = T.card ∧
      bound ≤ (24000000 * (Real.log (2 / α1) + 1) * (r : ℝ) ^ 2 / ε + 2) *
          Real.log (4 / α2) + Real.log 4 := by
  obtain ⟨bound, hlog, hcardimg, hboundle⟩ :=
    explicit_budget_bound_audit11 (s0 := s0) hDne hB0ne h0B0 hTpos hB0pos
      hratio hDB0le hα2pos hα2le hDge hα1pos hα1le hm
  refine ⟨bound, hlog, hcardimg, ?_⟩
  have hlogα1nn : 0 ≤ Real.log (2 / α1) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hα1pos]
    linarith [hα1le]
  have hp0ceil : (⌈Real.log (2 / α1)⌉₊ : ℝ) ≤ Real.log (2 / α1) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hlogα1nn)
  have hlogα2nn : 0 ≤ Real.log (4 / α2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hα2pos]
    linarith [hα2le]
  have hAnn : (0 : ℝ) ≤ 24000000 * (r : ℝ) ^ 2 / ε :=
    div_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (Nat.cast_nonneg r) 2)) hε.le
  have hMle : 24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2 ≤
      24000000 * (Real.log (2 / α1) + 1) * (r : ℝ) ^ 2 / ε + 2 := by
    have h1 : 24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε =
        (⌈Real.log (2 / α1)⌉₊ : ℝ) * (24000000 * (r : ℝ) ^ 2 / ε) := by ring
    have h2 : 24000000 * (Real.log (2 / α1) + 1) * (r : ℝ) ^ 2 / ε =
        (Real.log (2 / α1) + 1) * (24000000 * (r : ℝ) ^ 2 / ε) := by ring
    rw [h1, h2]
    have hmul := mul_le_mul_of_nonneg_right hp0ceil hAnn
    linarith [hmul]
  have hmulle : (24000000 * (⌈Real.log (2 / α1)⌉₊ : ℝ) * (r : ℝ) ^ 2 / ε + 2) *
        Real.log (4 / α2) ≤
      (24000000 * (Real.log (2 / α1) + 1) * (r : ℝ) ^ 2 / ε + 2) *
        Real.log (4 / α2) :=
    mul_le_mul_of_nonneg_right hMle hlogα2nn
  linarith [hboundle, hmulle]
end Erdos787Analytic
