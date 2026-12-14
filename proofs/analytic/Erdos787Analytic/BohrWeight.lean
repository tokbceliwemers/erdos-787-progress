import Erdos787Analytic.BohrSets

/-!
# The Bohr convolution weight

For Sanders' local Chang argument we use the probability weight
`w = μ_{B⁺} * (μ_{B'})^{*m}`, where `B⁺ = Bohr(Γ, ρ⁺)`,
`B' = Bohr(Γ, ρ')`, and `m = 2k` will be chosen from the target
cardinality bound.  This module constructs `w` as a real convolution
power of Bohr-set densities and proves:

* nonnegativity and total mass `1`;
* constancy on `Bohr(Γ, ρ)` with value `1 / |B⁺|`, provided
  `ρ + mρ' ≤ ρ⁺` (the support of `(μ_{B'})^{*m}` lies in the
  `m`-fold sumset, contained in `Bohr(Γ, mρ')`);
* Fourier decay `‖ŵ(ξ)‖ ≤ (1/2)^m` for `ξ` outside the large spectrum
  `S = {ξ : (1/2) ≤ ‖μ̂_{B'}(ξ)‖}`, where `ŵ(ξ) = ∑ x, w x * ξ x`;
* `0 ∈ S` and `S` is negation-closed.

Together with the weighted randomisation bound of `RelativeMeasure`
(this gives `θ = 4^{-k}` dissociativity) and the representation
modulo `S`, these are the inputs needed to bound a maximal
dissociated-modulo-`S` subset of `Spec_δ(μ_X)` by
`O(δ^{-2} log (|B| / |X|))` with no error term.
-/

namespace Erdos787Analytic

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Probability density of a finset with respect to counting measure. -/
noncomputable def probDensity (A : Finset G) : G → ℝ :=
  fun x => if x ∈ A then (A.card : ℝ)⁻¹ else 0

theorem probDensity_nonneg (A : Finset G) (x : G) : 0 ≤ probDensity A x := by
  unfold probDensity
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem probDensity_of_mem {A : Finset G} {x : G} (hx : x ∈ A) :
    probDensity A x = (A.card : ℝ)⁻¹ := if_pos hx

theorem probDensity_of_notMem {A : Finset G} {x : G} (hx : x ∉ A) :
    probDensity A x = 0 := if_neg hx

theorem sum_probDensity {A : Finset G} (hA : A.Nonempty) :
    (∑ x, probDensity A x) = 1 := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have h1 : (∑ x, probDensity A x) = ∑ x ∈ A, probDensity A x := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    intro x _ hx
    exact probDensity_of_notMem hx
  rw [h1, Finset.sum_congr rfl (fun x hx => probDensity_of_mem hx),
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]

theorem probDensity_ne_zero_mem {A : Finset G} {x : G}
    (hx : probDensity A x ≠ 0) : x ∈ A := by
  by_contra hxc
  exact hx (probDensity_of_notMem hxc)

/-- Convolution of real functions with respect to counting measure. -/
noncomputable def convProb (f g : G → ℝ) (z : G) : ℝ :=
  ∑ y, f y * g (z - y)

/-- Iterated convolution powers (with the Dirac mass at `0` as the
`0`-th power). -/
noncomputable def iterConvProb (f : G → ℝ) : ℕ → G → ℝ
  | 0 => fun z => if z = 0 then 1 else 0
  | r + 1 => convProb (iterConvProb f r) f

theorem convProb_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (z : G) : 0 ≤ convProb f g z :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg (z - y))

theorem iterConvProb_nonneg (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ (r : ℕ) (z : G), 0 ≤ iterConvProb f r z := by
  intro r
  induction r with
  | zero =>
      intro z
      show 0 ≤ (if z = 0 then (1 : ℝ) else 0)
      split_ifs <;> norm_num
  | succ r ih =>
      intro z
      exact convProb_nonneg ih hf z

theorem sum_convProb (f g : G → ℝ) :
    (∑ z, convProb f g z) = (∑ y, f y) * (∑ u, g u) := by
  have hshift : ∀ y : G, (∑ z, g (z - y)) = ∑ u, g u :=
    fun y => (Equiv.subRight y).sum_comp g
  calc (∑ z, convProb f g z)
      = ∑ y, ∑ z, f y * g (z - y) := Finset.sum_comm
    _ = ∑ y, f y * (∑ z, g (z - y)) :=
        Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
    _ = ∑ y, f y * (∑ u, g u) :=
        Finset.sum_congr rfl fun y _ => by rw [hshift y]
    _ = (∑ y, f y) * (∑ u, g u) := (Finset.sum_mul ..).symm

theorem sum_iterConvProb (f : G → ℝ) (hf : (∑ x, f x) = 1) :
    ∀ r : ℕ, (∑ x, iterConvProb f r x) = 1 := by
  intro r
  induction r with
  | zero =>
      simp [iterConvProb]
  | succ r ih =>
      have h1 : (∑ x, iterConvProb f (r + 1) x) =
          ∑ x, convProb (iterConvProb f r) f x := rfl
      rw [h1, sum_convProb, ih, hf, mul_one]

/-- Support of a convolution power of a Bohr density lies in the
correspondingly widened Bohr set. -/
theorem iterConvProb_bohr_support {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ} :
    ∀ (m : ℕ) {z : G},
      iterConvProb (probDensity (bohrSet Γ ρ')) m z ≠ 0 →
      z ∈ bohrSet Γ ((m : ℝ) * ρ') := by
  intro m
  induction m with
  | zero =>
      intro z hz
      have hz0 : z = 0 := by
        by_contra hzc
        exact hz (by show (if z = 0 then (1 : ℝ) else 0) = 0; rw [if_neg hzc])
      rw [hz0]
      simp only [Nat.cast_zero, zero_mul]
      exact zero_mem_bohrSet (le_refl 0)
  | succ m ih =>
      intro z hz
      have hz' : convProb (iterConvProb (probDensity (bohrSet Γ ρ')) m)
          (probDensity (bohrSet Γ ρ')) z ≠ 0 := hz
      obtain ⟨y, hy⟩ : ∃ y, iterConvProb (probDensity (bohrSet Γ ρ')) m y *
          probDensity (bohrSet Γ ρ') (z - y) ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hz' (Finset.sum_eq_zero (fun y _ => hc y))
      have hy1 : iterConvProb (probDensity (bohrSet Γ ρ')) m y ≠ 0 :=
        (mul_ne_zero_iff.mp hy).1
      have hy2 : probDensity (bohrSet Γ ρ') (z - y) ≠ 0 :=
        (mul_ne_zero_iff.mp hy).2
      have h1 : y ∈ bohrSet Γ ((m : ℝ) * ρ') := ih hy1
      have h2 : z - y ∈ bohrSet Γ ρ' := probDensity_ne_zero_mem hy2
      have h3 : y + (z - y) ∈ bohrSet Γ ((m : ℝ) * ρ' + ρ') :=
        add_mem_bohrSet h1 h2
      have heq : ((m + 1 : ℕ) : ℝ) * ρ' = (m : ℝ) * ρ' + ρ' := by
        push_cast
        ring
      rw [heq]
      have hzy : y + (z - y) = z := by abel
      rwa [hzy] at h3

/-- Fourier transform of a real weight at a character:
`ŵ(ξ) = ∑ x, w x * ξ x`. -/
noncomputable def weightFourier (f : G → ℝ) (ξ : AddChar G ℂ) : ℂ :=
  ∑ x, (f x : ℂ) * ξ x

theorem weightFourier_convProb (f g : G → ℝ) (ξ : AddChar G ℂ) :
    weightFourier (convProb f g) ξ =
      weightFourier f ξ * weightFourier g ξ := by
  unfold weightFourier convProb
  calc (∑ z, ((∑ y, f y * g (z - y) : ℝ) : ℂ) * ξ z)
      = ∑ z, ∑ y, (f y : ℂ) * (g (z - y) : ℂ) * ξ z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by push_cast; ring
    _ = ∑ y, ∑ z, (f y : ℂ) * (g (z - y) : ℂ) * ξ z := Finset.sum_comm
    _ = (∑ y, (f y : ℂ) * ξ y) * (∑ u, (g u : ℂ) * ξ u) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : (∑ z, (f y : ℂ) * (g (z - y) : ℂ) * ξ z) =
            (f y : ℂ) * (∑ z, (g (z - y) : ℂ) * ξ z) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [h1]
        have h2 : (∑ z, (g (z - y) : ℂ) * ξ z) =
            ξ y * (∑ u, (g u : ℂ) * ξ u) := by
          have h3 : (∑ z, (g (z - y) : ℂ) * ξ z) =
              ∑ u, (g u : ℂ) * ξ (y + u) := by
            have hcomp : (∑ u, (g u : ℂ) * ξ (y + u)) =
                ∑ z, (g (z - y) : ℂ) * ξ z := by
              rw [← Equiv.sum_comp (Equiv.addLeft y)
                (fun z => (g (z - y) : ℂ) * ξ z)]
              exact Finset.sum_congr rfl fun u _ => by simp
            exact hcomp.symm
          rw [h3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [AddChar.map_add_eq_mul]
          ring
        rw [h2]
        ring

theorem weightFourier_iterConvProb (f : G → ℝ) (ξ : AddChar G ℂ) :
    ∀ r : ℕ, weightFourier (iterConvProb f r) ξ =
      (weightFourier f ξ) ^ r := by
  intro r
  induction r with
  | zero =>
      simp only [pow_zero]
      unfold weightFourier
      simp only [iterConvProb]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
  | succ r ih =>
      have h1 : weightFourier (iterConvProb f (r + 1)) ξ =
          weightFourier (iterConvProb f r) ξ * weightFourier f ξ :=
        weightFourier_convProb _ _ ξ
      rw [h1, ih, pow_succ]

theorem norm_weightFourier_le_one {f : G → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : (∑ x, f x) = 1) (ξ : AddChar G ℂ) :
    ‖weightFourier f ξ‖ ≤ 1 := by
  unfold weightFourier
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : (∑ x, ‖(f x : ℂ) * ξ x‖) = 1 := by
    have hterm : ∀ x : G, ‖(f x : ℂ) * ξ x‖ = f x := by
      intro x
      rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), hf1]
  rw [h1]

theorem weightFourier_neg (f : G → ℝ) (ξ : AddChar G ℂ) :
    weightFourier f (-ξ) = (starRingEnd ℂ) (weightFourier f ξ) := by
  have hconj : ∀ x : G, (starRingEnd ℂ) (ξ x) = (ξ x)⁻¹ := by
    intro x
    have h1 : (ξ x) * (starRingEnd ℂ) (ξ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
      simp
    rw [mul_comm] at h1
    exact eq_inv_of_mul_eq_one_left h1
  unfold weightFourier
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddChar.neg_apply', ← hconj x]
  simp [map_mul]

theorem norm_weightFourier_neg (f : G → ℝ) (ξ : AddChar G ℂ) :
    ‖weightFourier f (-ξ)‖ = ‖weightFourier f ξ‖ := by
  rw [weightFourier_neg, Complex.norm_conj]

/-- The Bohr convolution weight `μ_{B⁺} * (μ_{B'})^{*m}`. -/
noncomputable def bohrWeight (Γ : Finset (AddChar G ℂ)) (ρplus ρ' : ℝ)
    (m : ℕ) : G → ℝ :=
  convProb (probDensity (bohrSet Γ ρplus))
    (iterConvProb (probDensity (bohrSet Γ ρ')) m)

/-- The `1/2`-large spectrum of the Bohr density `μ_{B'}`. -/
noncomputable def bohrLargeSpec (Γ : Finset (AddChar G ℂ)) (ρ' : ℝ) :
    Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun ξ =>
    (1 / 2 : ℝ) ≤ ‖weightFourier (probDensity (bohrSet Γ ρ')) ξ‖)

theorem mem_bohrLargeSpec {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    {ξ : AddChar G ℂ} :
    ξ ∈ bohrLargeSpec Γ ρ' ↔
      (1 / 2 : ℝ) ≤ ‖weightFourier (probDensity (bohrSet Γ ρ')) ξ‖ := by
  simp [bohrLargeSpec]

theorem bohrWeight_nonneg (Γ : Finset (AddChar G ℂ)) (ρplus ρ' : ℝ) (m : ℕ) :
    ∀ x, 0 ≤ bohrWeight Γ ρplus ρ' m x :=
  fun x => convProb_nonneg (probDensity_nonneg _)
    (iterConvProb_nonneg _ (probDensity_nonneg _) m) x

theorem sum_bohrWeight {Γ : Finset (AddChar G ℂ)} {ρplus ρ' : ℝ}
    (hplus : (bohrSet Γ ρplus).Nonempty) (h' : (bohrSet Γ ρ').Nonempty)
    (m : ℕ) : (∑ x, bohrWeight Γ ρplus ρ' m x) = 1 := by
  unfold bohrWeight
  rw [sum_convProb, sum_probDensity hplus,
    sum_iterConvProb _ (sum_probDensity h'), mul_one]

theorem zero_mem_bohrLargeSpec {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    (h' : (bohrSet Γ ρ').Nonempty) : (0 : AddChar G ℂ) ∈ bohrLargeSpec Γ ρ' := by
  rw [mem_bohrLargeSpec]
  have h1 : weightFourier (probDensity (bohrSet Γ ρ')) 0 = 1 := by
    unfold weightFourier
    simp only [AddChar.zero_apply, mul_one]
    have hcast : ((∑ x, probDensity (bohrSet Γ ρ') x : ℝ) : ℂ) =
        ∑ x, (probDensity (bohrSet Γ ρ') x : ℂ) := by
      rw [Complex.ofReal_sum]
    rw [← hcast, sum_probDensity h']
    simp
  rw [h1]
  norm_num

theorem neg_mem_bohrLargeSpec {Γ : Finset (AddChar G ℂ)} {ρ' : ℝ}
    {ξ : AddChar G ℂ} (hξ : ξ ∈ bohrLargeSpec Γ ρ') :
    (-ξ) ∈ bohrLargeSpec Γ ρ' := by
  rw [mem_bohrLargeSpec] at hξ ⊢
  rwa [norm_weightFourier_neg]

/-- Constancy of the Bohr weight on the base Bohr set. -/
theorem bohrWeight_eq_inv_card {Γ : Finset (AddChar G ℂ)} {ρ ρ' ρplus : ℝ}
    (m : ℕ) (hplus : ρ + (m : ℝ) * ρ' ≤ ρplus)
    (h' : (bohrSet Γ ρ').Nonempty)
    {x : G} (hx : x ∈ bohrSet Γ ρ) :
    bohrWeight Γ ρplus ρ' m x = ((bohrSet Γ ρplus).card : ℝ)⁻¹ := by
  unfold bohrWeight convProb
  have hmass : (∑ z, iterConvProb (probDensity (bohrSet Γ ρ')) m z) = 1 :=
    sum_iterConvProb _ (sum_probDensity h') m
  have hreindex : (∑ y, probDensity (bohrSet Γ ρplus) y *
        iterConvProb (probDensity (bohrSet Γ ρ')) m (x - y)) =
      ∑ z, probDensity (bohrSet Γ ρplus) (x - z) *
        iterConvProb (probDensity (bohrSet Γ ρ')) m z := by
    rw [← (Equiv.subLeft x).sum_comp
      (fun y => probDensity (bohrSet Γ ρplus) y *
        iterConvProb (probDensity (bohrSet Γ ρ')) m (x - y))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp
  rw [hreindex]
  have hterm : ∀ z : G, probDensity (bohrSet Γ ρplus) (x - z) *
        iterConvProb (probDensity (bohrSet Γ ρ')) m z =
      ((bohrSet Γ ρplus).card : ℝ)⁻¹ *
        iterConvProb (probDensity (bohrSet Γ ρ')) m z := by
    intro z
    by_cases hz : iterConvProb (probDensity (bohrSet Γ ρ')) m z = 0
    · simp [hz]
    · have hzmem : z ∈ bohrSet Γ ((m : ℝ) * ρ') :=
        iterConvProb_bohr_support m hz
      have hxz : x - z ∈ bohrSet Γ (ρ + (m : ℝ) * ρ') := by
        have h1 : x + (-z) ∈ bohrSet Γ (ρ + (m : ℝ) * ρ') :=
          add_mem_bohrSet hx (neg_mem_bohrSet hzmem)
        have h2 : x + (-z) = x - z := by abel
        rwa [h2] at h1
      have hxzplus : x - z ∈ bohrSet Γ ρplus :=
        bohrSet_mono hplus hxz
      rw [probDensity_of_mem hxzplus]
  rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum, hmass,
    mul_one]

/-- Fourier decay of the Bohr weight outside its large spectrum. -/
theorem norm_weightFourier_bohrWeight_le {Γ : Finset (AddChar G ℂ)}
    {ρplus ρ' : ℝ} (hplus : (bohrSet Γ ρplus).Nonempty)
    (h' : (bohrSet Γ ρ').Nonempty) (m : ℕ) {ξ : AddChar G ℂ}
    (hξ : ‖weightFourier (probDensity (bohrSet Γ ρ')) ξ‖ ≤ 1 / 2) :
    ‖weightFourier (bohrWeight Γ ρplus ρ' m) ξ‖ ≤ (1 / 2 : ℝ) ^ m := by
  unfold bohrWeight
  rw [weightFourier_convProb, weightFourier_iterConvProb, norm_mul, norm_pow]
  have h1 : ‖weightFourier (probDensity (bohrSet Γ ρplus)) ξ‖ ≤ 1 :=
    norm_weightFourier_le_one (probDensity_nonneg _)
      (sum_probDensity hplus) ξ
  have h2 : ‖weightFourier (probDensity (bohrSet Γ ρ')) ξ‖ ^ m ≤
      (1 / 2 : ℝ) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) hξ m
  calc ‖weightFourier (probDensity (bohrSet Γ ρplus)) ξ‖ *
        ‖weightFourier (probDensity (bohrSet Γ ρ')) ξ‖ ^ m
      ≤ 1 * (1 / 2 : ℝ) ^ m :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = (1 / 2 : ℝ) ^ m := one_mul _

/-- Membership in `bohrLargeSpec` is exactly where the decay bound
fails: off `bohrLargeSpec`, the Bohr weight has Fourier coefficients
`≤ (1/2)^m`. -/
theorem norm_weightFourier_bohrWeight_le_of_notMem {Γ : Finset (AddChar G ℂ)}
    {ρplus ρ' : ℝ} (hplus : (bohrSet Γ ρplus).Nonempty)
    (h' : (bohrSet Γ ρ').Nonempty) (m : ℕ) {ξ : AddChar G ℂ}
    (hξ : ξ ∉ bohrLargeSpec Γ ρ') :
    ‖weightFourier (bohrWeight Γ ρplus ρ' m) ξ‖ ≤ (1 / 2 : ℝ) ^ m := by
  refine norm_weightFourier_bohrWeight_le hplus h' m ?_
  rw [mem_bohrLargeSpec] at hξ
  push_neg at hξ
  exact hξ.le

/-- Green--Konyagin annihilation: elements of the `1/2`-large
spectrum of a regular Bohr density are approximately annihilated on
a smaller dilate.  For `t ∈ Bohr(Γ, ηρ')` with
`η ≤ 1 / (100 |Γ|)`, every `φ` with
`‖μ̂_{B'}(φ)‖ ≥ 1/2` satisfies `‖φ t - 1‖ ≤ 400 |Γ| η`, via
`‖φ t - 1‖ · ‖μ̂_{B'}(φ)‖ ≤ |B' Δ (B' + t)| / |B'| ≤ 200 |Γ| η`. -/
theorem norm_sub_one_le_of_mem_bohrLargeSpec {Γ : Finset (AddChar G ℂ)}
    {ρ' : ℝ} (hρ'0 : 0 ≤ ρ') (hreg : IsRegularBohr Γ ρ')
    {η : ℝ} (hη0 : 0 < η) (hηle : η ≤ 1 / (100 * (Γ.card : ℝ)))
    {φ : AddChar G ℂ} (hφ : φ ∈ bohrLargeSpec Γ ρ')
    {t : G} (ht : t ∈ bohrSet Γ (η * ρ')) :
    ‖φ t - 1‖ ≤ 400 * (Γ.card : ℝ) * η := by
  classical
  set B := bohrSet Γ ρ' with hBdef
  set BL := bohrSet Γ ((1 + η) * ρ') with hBLdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ'0⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hBne
  have hφnorm : (1 / 2 : ℝ) ≤ ‖weightFourier (probDensity B) φ‖ :=
    mem_bohrLargeSpec.mp hφ
  set C := B.image (· + t) with hCdef
  set SD := (B \ C) ∪ (C \ B) with hSDdef
  have hCmem : ∀ z : G, z ∈ C ↔ z - t ∈ B := by
    intro z
    constructor
    · intro hz
      obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz
      have h1 : z - t = x := by rw [← hxz]; abel
      rwa [h1]
    · intro hz
      exact Finset.mem_image.mpr ⟨z - t, hz, by abel⟩
  have hρ'le : ρ' ≤ (1 + η) * ρ' := by
    have h1 : 0 ≤ η * ρ' := mul_nonneg hη0.le hρ'0
    linarith [h1]
  have hBsubBL : B ⊆ BL := bohrSet_mono hρ'le
  have hcardBL : ((BL \ B).card : ℝ) ≤ 100 * η * (Γ.card : ℝ) * (B.card : ℝ) := by
    have hreg2 := (hreg η hη0 hηle).2
    have hdiff : ((BL \ B).card : ℝ) = (BL.card : ℝ) - (B.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBsubBL]
      exact Nat.cast_sub (Finset.card_le_card hBsubBL)
    rw [hdiff]
    have hcast : ((B.card : ℝ)) = ((bohrSet Γ ρ').card : ℝ) := rfl
    linarith [hreg2]
  have hCBsub : C \ B ⊆ BL \ B := by
    intro z hzmem
    obtain ⟨hzC, hzB⟩ := Finset.mem_sdiff.mp hzmem
    have hztB : z - t ∈ B := (hCmem z).mp hzC
    have hzBL : z ∈ BL := by
      have heq : (1 + η) * ρ' = ρ' + η * ρ' := by ring
      rw [hBLdef, heq]
      have h1 : (z - t) + t ∈ bohrSet Γ (ρ' + η * ρ') :=
        add_mem_bohrSet hztB ht
      have h2 : (z - t) + t = z := by abel
      rwa [h2] at h1
    exact Finset.mem_sdiff.mpr ⟨hzBL, hzB⟩
  have hBCcard : (B \ C).card ≤ (BL \ B).card := by
    refine Finset.card_le_card_of_injOn (fun z => z - t) ?_ ?_
    · intro z hzmem
      obtain ⟨hzB, hzC⟩ := Finset.mem_sdiff.mp hzmem
      have hztBL : z - t ∈ BL := by
        have heq : (1 + η) * ρ' = ρ' + η * ρ' := by ring
        rw [hBLdef, heq]
        have h1' : z + (-t) ∈ bohrSet Γ (ρ' + η * ρ') :=
          add_mem_bohrSet hzB (neg_mem_bohrSet ht)
        have h2' : z + (-t) = z - t := by abel
        rwa [h2'] at h1'
      have hztB : z - t ∉ B := fun h => hzC ((hCmem z).mpr h)
      exact Finset.mem_sdiff.mpr ⟨hztBL, hztB⟩
    · intro a _ b _ hab
      have hab' : a - t = b - t := hab
      have h1' : (a - t) + t = (b - t) + t := by rw [hab']
      simpa using h1'
  have hcardSD : (SD.card : ℝ) ≤ 200 * η * (Γ.card : ℝ) * (B.card : ℝ) := by
    have h1 : ((C \ B).card : ℝ) ≤ 100 * η * (Γ.card : ℝ) * (B.card : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card hCBsub) hcardBL
    have h3 : ((B \ C).card : ℝ) ≤ 100 * η * (Γ.card : ℝ) * (B.card : ℝ) :=
      le_trans (by exact_mod_cast hBCcard) hcardBL
    have h4 : SD.card ≤ (B \ C).card + (C \ B).card := Finset.card_union_le _ _
    have h5 : (SD.card : ℝ) ≤ ((B \ C).card : ℝ) + ((C \ B).card : ℝ) := by
      exact_mod_cast h4
    linarith [h5, h1, h3]
  have hdiff0 : ∀ z ∉ SD, probDensity B (z - t) = probDensity B z := by
    intro z hzSD
    by_cases hzB : z ∈ B <;> by_cases hzC : z ∈ C
    · rw [probDensity_of_mem ((hCmem z).mp hzC), probDensity_of_mem hzB]
    · exfalso
      exact hzSD (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzB, hzC⟩))
    · exfalso
      exact hzSD (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzC, hzB⟩))
    · have hztB : z - t ∉ B := fun h => hzC ((hCmem z).mpr h)
      rw [probDensity_of_notMem hztB, probDensity_of_notMem hzB]
  have hdiffle : ∀ z ∈ SD,
      |probDensity B (z - t) - probDensity B z| ≤ (B.card : ℝ)⁻¹ := by
    intro z _
    have hinvnn : (0 : ℝ) ≤ (B.card : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    by_cases h1 : z - t ∈ B <;> by_cases h2 : z ∈ B
    · rw [probDensity_of_mem h1, probDensity_of_mem h2]
      simp [hinvnn]
    · rw [probDensity_of_mem h1, probDensity_of_notMem h2]
      simp [abs_of_nonneg hinvnn]
    · rw [probDensity_of_notMem h1, probDensity_of_mem h2]
      rw [abs_sub_comm]
      simp [abs_of_nonneg hinvnn]
    · rw [probDensity_of_notMem h1, probDensity_of_notMem h2]
      simp [hinvnn]
  have hsumdiff : (∑ z, |probDensity B (z - t) - probDensity B z|) ≤
      200 * η * (Γ.card : ℝ) := by
    calc (∑ z, |probDensity B (z - t) - probDensity B z|)
        = ∑ z ∈ SD, |probDensity B (z - t) - probDensity B z| := by
          rw [← Finset.sum_subset (Finset.subset_univ SD)]
          intro z _ hzSD
          rw [hdiff0 z hzSD, sub_self, abs_zero]
      _ ≤ ∑ _z ∈ SD, (B.card : ℝ)⁻¹ := Finset.sum_le_sum hdiffle
      _ = (SD.card : ℝ) * (B.card : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 200 * η * (Γ.card : ℝ) :=
          (mul_inv_le_iff₀ hBcardpos).mpr hcardSD
  have hkey : (φ t - 1) * weightFourier (probDensity B) φ =
      ∑ z, ((probDensity B (z - t) - probDensity B z : ℝ) : ℂ) * φ z := by
    have hshift : (∑ x, (probDensity B x : ℂ) * φ (x + t)) =
        ∑ z, (probDensity B (z - t) : ℂ) * φ z := by
      have hcomp : (∑ z, (probDensity B (z - t) : ℂ) * φ z) =
          ∑ x, (probDensity B x : ℂ) * φ (x + t) := by
        rw [← Equiv.sum_comp (Equiv.addRight t)
          (fun z => (probDensity B (z - t) : ℂ) * φ z)]
        exact Finset.sum_congr rfl fun x _ => by simp
      exact hcomp.symm
    have hφt : (∑ x, (probDensity B x : ℂ) * φ (x + t)) =
        φ t * weightFourier (probDensity B) φ := by
      unfold weightFourier
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [AddChar.map_add_eq_mul]
        ring
    calc (φ t - 1) * weightFourier (probDensity B) φ
        = φ t * weightFourier (probDensity B) φ -
            weightFourier (probDensity B) φ := by ring
      _ = (∑ x, (probDensity B x : ℂ) * φ (x + t)) -
            ∑ x, (probDensity B x : ℂ) * φ x := by
          rw [hφt]
          rfl
      _ = ∑ z, ((probDensity B (z - t) - probDensity B z : ℝ) : ℂ) * φ z := by
          rw [hshift, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ => by push_cast; ring
  have hnormkey : ‖φ t - 1‖ * (1 / 2 : ℝ) ≤ 200 * η * (Γ.card : ℝ) := by
    calc ‖φ t - 1‖ * (1 / 2 : ℝ)
        ≤ ‖φ t - 1‖ * ‖weightFourier (probDensity B) φ‖ :=
          mul_le_mul_of_nonneg_left hφnorm (norm_nonneg _)
      _ = ‖(φ t - 1) * weightFourier (probDensity B) φ‖ := by rw [norm_mul]
      _ = ‖∑ z, ((probDensity B (z - t) - probDensity B z : ℝ) : ℂ) * φ z‖ := by
          rw [hkey]
      _ ≤ ∑ z, ‖((probDensity B (z - t) - probDensity B z : ℝ) : ℂ) * φ z‖ :=
          norm_sum_le _ _
      _ = ∑ z, |probDensity B (z - t) - probDensity B z| :=
          Finset.sum_congr rfl fun z _ => by
            rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
              Real.norm_eq_abs]
      _ ≤ 200 * η * (Γ.card : ℝ) := hsumdiff
  linarith [hnormkey]

end Erdos787Analytic
