import Erdos787Analytic.Sub571W1

/-!
# W2 and W3 (Round 4 R4-C): capacity ceiling and variational certificate

Conventions match `Erdos787Analytic.W1Formalize` (`Sub571W1`):
probability mass `p : ↥X → ℝ` on the subtype of a finset `X` in an
additive commutative group `G`; ordered convolution
`convAt p s = ∑ x y : ↥X, if (x:G)+(y:G)=s then p x * p y else 0`
(`W1Formalize.convAt`); midpoint graph `alphaMid`.

Here `energy X p = ∑ s ∈ X+X, (convAt p s)^2` (the support finset makes
the sum finite for arbitrary, possibly infinite, `G`; terms outside
`X+X` vanish).  `capacityW X = (minEnergy X)⁻¹` where
`minEnergy X = sInf {energy X p | p a probability on ↥X}`; attainment of
the infimum is proved separately (`exists_minimizer_energy`), and for a
minimizer `energy X p = minEnergy X`.

Paper source: `phase2-capacity/CAPACITY.md` §2 (W2) and §3 (W3),
including Correction C2: in W3 `∑ ψ = W(X)` is the sum over the whole
ambient group, formalized here as the sum over `tripleFinset X`
(the support of `ψ`; `ψ` vanishes outside it).
-/

namespace Erdos787Analytic.W2W3Formalize

open Finset
open Erdos787Analytic.W1Formalize

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## Finite support finsets and convolutions -/

/-- Sumset finset `X + X = {a + b | a, b ∈ X}`. -/
def sumFinset (X : Finset G) : Finset G :=
  (X ×ˢ X).image fun ab => ab.1 + ab.2

theorem mem_sumFinset {X : Finset G} {s : G} :
    s ∈ sumFinset X ↔ ∃ a ∈ X, ∃ b ∈ X, a + b = s := by
  simp only [sumFinset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ⟨ha, hb⟩, hab⟩

theorem sumFinset_nonempty {X : Finset G} (hX : X.Nonempty) :
    (sumFinset X).Nonempty := by
  obtain ⟨a, ha⟩ := hX
  exact ⟨a + a, mem_sumFinset.mpr ⟨a, ha, a, ha, rfl⟩⟩

/-- Ordered cross-convolution `(f * g) s` over `↥X`. -/
def convCross {X : Finset G} (f g : ↥X → ℝ) (s : G) : ℝ :=
  ∑ a : ↥X, ∑ b : ↥X, if (a : G) + (b : G) = s then f a * g b else 0

theorem convAt_eq_convCross_self {X : Finset G} (p : ↥X → ℝ) (s : G) :
    convAt p s = convCross p p s := rfl

theorem convCross_comm {X : Finset G} (f g : ↥X → ℝ) (s : G) :
    convCross f g s = convCross g f s := by
  unfold convCross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (b : G) + (a : G) = s
  · have h2 : (a : G) + (b : G) = s := by rw [add_comm]; exact h
    rw [ite_eq_left h2, ite_eq_left h]; ring
  · have h2 : ¬ (a : G) + (b : G) = s := fun hh => h (by rw [add_comm]; exact hh)
    rw [ite_eq_right h2, ite_eq_right h]

theorem convCross_nonneg {X : Finset G} {f g : ↥X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (s : G) :
    0 ≤ convCross f g s := by
  unfold convCross
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

theorem convCross_eq_zero_of_not_mem {X : Finset G} {f g : ↥X → ℝ} {s : G}
    (hs : s ∉ sumFinset X) : convCross f g s = 0 := by
  unfold convCross
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rw [ite_eq_right]
  intro h
  exact hs (mem_sumFinset.mpr ⟨a.1, a.2, b.1, b.2, h⟩)

theorem convAt_eq_zero_of_not_mem {X : Finset G} {p : ↥X → ℝ} {s : G}
    (hs : s ∉ sumFinset X) : convAt p s = 0 :=
  convCross_eq_zero_of_not_mem hs

theorem convAt_nonneg' {X : Finset G} {p : ↥X → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (s : G) : 0 ≤ convAt p s :=
  convAt_nonneg hp0 s

/-- Energy `E(p) = ∑_{s∈X+X} (p*p)(s)^2`. -/
def energy (X : Finset G) (p : ↥X → ℝ) : ℝ :=
  ∑ s ∈ sumFinset X, (convAt p s) ^ 2

theorem energy_nonneg {X : Finset G} (p : ↥X → ℝ) : 0 ≤ energy X p := by
  unfold energy
  exact Finset.sum_nonneg fun s _ => sq_nonneg _

/-! ## Collapse sums over the sumset -/

theorem sum_sumFinset_ite_eq {X : Finset G} {a b : G} (ha : a ∈ X) (hb : b ∈ X)
    (C : ℝ) :
    (∑ s ∈ sumFinset X, if a + b = s then C else 0) = C := by
  have h := Finset.sum_eq_single (a + b)
    (s := sumFinset X) (f := fun s => if a + b = s then C else 0)
    (fun s _ hne => by
      rw [ite_eq_right]
      exact fun h => hne h.symm)
    (fun hnot => absurd (mem_sumFinset.mpr ⟨a, ha, b, hb, rfl⟩) hnot)
  rw [ite_eq_left rfl] at h
  exact h

/-- Total convolution mass: `∑_{s∈X+X} (p*p)(s) = (∑ p)^2`. -/
theorem sum_convAt_sumFinset {X : Finset G} {p : ↥X → ℝ} :
    (∑ s ∈ sumFinset X, convAt p s) = (∑ x, p x) ^ 2 := by
  calc (∑ s ∈ sumFinset X, convAt p s)
      = ∑ s ∈ sumFinset X, ∑ a : ↥X, ∑ b : ↥X,
          if (a : G) + (b : G) = s then p a * p b else 0 := rfl
    _ = ∑ a : ↥X, ∑ s ∈ sumFinset X, ∑ b : ↥X,
          if (a : G) + (b : G) = s then p a * p b else 0 := Finset.sum_comm
    _ = ∑ a : ↥X, ∑ b : ↥X, ∑ s ∈ sumFinset X,
          if (a : G) + (b : G) = s then p a * p b else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : ↥X, ∑ b : ↥X, p a * p b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact sum_sumFinset_ite_eq a.2 b.2 _
    _ = (∑ x, p x) ^ 2 := by
        rw [pow_two, Finset.sum_mul_sum]

/-! ## Quadruple expansion (CAPACITY Identity I, expanded form) -/

/-- Expansion of a product of cross-convolutions summed over the sumset
into the quadruple sum over `a+b=c+d`.  This is the expanded form of
CAPACITY Identity I: `∑ s (f*g)(s)(h*k)(s)`. -/
theorem sum_convCross_mul {X : Finset G} {f g h k : ↥X → ℝ} :
    (∑ s ∈ sumFinset X, convCross f g s * convCross h k s) =
      ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
        if (a : G) + (b : G) = (c : G) + (d : G) then
          f a * g b * h c * k d else 0 := by
  have hterm : ∀ s : G, convCross f g s * convCross h k s =
      ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
        (if (a : G) + (b : G) = s then f a * g b else 0) *
          (if (c : G) + (d : G) = s then h c * k d else 0) := by
    intro s
    unfold convCross
    rw [Finset.sum_mul_sum]
    -- now order is a, c, (inner b, inner d)
    calc (∑ a : ↥X, ∑ c : ↥X, (∑ b : ↥X, if (a : G) + (b : G) = s then f a * g b else 0) *
            (∑ d : ↥X, if (c : G) + (d : G) = s then h c * k d else 0))
        = ∑ a : ↥X, ∑ c : ↥X, ∑ b : ↥X, ∑ d : ↥X,
            (if (a : G) + (b : G) = s then f a * g b else 0) *
              (if (c : G) + (d : G) = s then h c * k d else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.sum_mul_sum]
      _ = ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
            (if (a : G) + (b : G) = s then f a * g b else 0) *
              (if (c : G) + (d : G) = s then h c * k d else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  have hinner : ∀ a b c d : ↥X,
      (∑ s ∈ sumFinset X,
        (if (a : G) + (b : G) = s then f a * g b else 0) *
          (if (c : G) + (d : G) = s then h c * k d else 0)) =
        if (a : G) + (b : G) = (c : G) + (d : G) then
          f a * g b * h c * k d else 0 := by
    intro a b c d
    have hterm2 : ∀ s : G,
        (if (a : G) + (b : G) = s then f a * g b else 0) *
            (if (c : G) + (d : G) = s then h c * k d else 0) =
          if (a : G) + (b : G) = s ∧ (c : G) + (d : G) = s then
            f a * g b * h c * k d else 0 := by
      intro s
      by_cases h1 : (a : G) + (b : G) = s <;> by_cases h2 : (c : G) + (d : G) = s <;>
        simp [h1, h2]
      ring
    simp_rw [hterm2]
    by_cases heq : (a : G) + (b : G) = (c : G) + (d : G)
    · rw [ite_eq_left heq]
      have hmem : (a : G) + (b : G) ∈ sumFinset X :=
        mem_sumFinset.mpr ⟨a.1, a.2, b.1, b.2, rfl⟩
      have h := Finset.sum_eq_single ((a : G) + (b : G))
        (s := sumFinset X)
        (f := fun s => if (a : G) + (b : G) = s ∧ (c : G) + (d : G) = s then
          f a * g b * h c * k d else 0)
        (fun s _ hne => by
          rw [ite_eq_right]
          rintro ⟨h1, -⟩
          exact hne h1.symm)
        (fun hnot => absurd hmem hnot)
      rw [ite_eq_left ⟨rfl, heq.symm⟩] at h
      exact h
    · rw [ite_eq_right heq]
      apply Finset.sum_eq_zero
      intro s _
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact heq (h1.trans h2.symm)
  calc (∑ s ∈ sumFinset X, convCross f g s * convCross h k s)
      = ∑ s ∈ sumFinset X, ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
          (if (a : G) + (b : G) = s then f a * g b else 0) *
            (if (c : G) + (d : G) = s then h c * k d else 0) :=
        Finset.sum_congr rfl fun s _ => hterm s
    _ = ∑ a : ↥X, ∑ s ∈ sumFinset X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
          (if (a : G) + (b : G) = s then f a * g b else 0) *
            (if (c : G) + (d : G) = s then h c * k d else 0) := Finset.sum_comm
    _ = ∑ a : ↥X, ∑ b : ↥X, ∑ s ∈ sumFinset X, ∑ c : ↥X, ∑ d : ↥X,
          (if (a : G) + (b : G) = s then f a * g b else 0) *
            (if (c : G) + (d : G) = s then h c * k d else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ s ∈ sumFinset X, ∑ d : ↥X,
          (if (a : G) + (b : G) = s then f a * g b else 0) *
            (if (c : G) + (d : G) = s then h c * k d else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X, ∑ s ∈ sumFinset X,
          (if (a : G) + (b : G) = s then f a * g b else 0) *
            (if (c : G) + (d : G) = s then h c * k d else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
          if (a : G) + (b : G) = (c : G) + (d : G) then
            f a * g b * h c * k d else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hinner a b c d

/-- Energy in quadruple form (CAPACITY §2.1, elementary view). -/
theorem energy_eq_quad_sum {X : Finset G} {p : ↥X → ℝ} :
    energy X p =
      ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ d : ↥X,
        if (a : G) + (b : G) = (c : G) + (d : G) then
          p a * p b * p c * p d else 0 := by
  unfold energy
  have h := sum_convCross_mul (f := p) (g := p) (h := p) (k := p) (X := X)
  rw [← h]
  apply Finset.sum_congr rfl
  intro s _
  rw [convAt_eq_convCross_self, pow_two]

/-! ## W2(a): `∑ p² ≤ √E(p)` (CAPACITY (2), constant 1) -/

theorem energy_eq_sum_filter_quad {X : Finset G} {p : ↥X → ℝ} :
    energy X p =
      ∑ q ∈ Finset.univ.filter
          (fun q : ↥X × ↥X × ↥X × ↥X =>
            (q.1 : G) + (q.2.1 : G) = (q.2.2.1 : G) + (q.2.2.2 : G)),
        p q.1 * p q.2.1 * p q.2.2.1 * p q.2.2.2 := by
  rw [energy_eq_quad_sum, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]

/-- **W2(a), squared form**: `(∑ p²)^2 ≤ E(p)` for `p ≥ 0`.
CAPACITY §2.1: the quadruple expansion of `E(p)` contains the injective
subfamily `(x, x', x', x)`, whose sum is `(∑ p²)^2`; all terms are
nonnegative. -/
theorem sq_sum_sq_le_energy {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) :
    (∑ x, p x ^ 2) ^ 2 ≤ energy X p := by
  classical
  set φ : ↥X × ↥X → ↥X × ↥X × ↥X × ↥X :=
    fun u => (u.1, u.2, u.2, u.1) with hφ
  have hφinj : Function.Injective φ := by
    intro q1 q2 h
    obtain ⟨a, b⟩ := q1
    obtain ⟨c, d⟩ := q2
    have h1 : a = c := congrArg Prod.fst h
    have h2 : b = d := congrArg (fun q : ↥X × ↥X × ↥X × ↥X => q.2.1) h
    exact Prod.ext h1 h2
  have hU : (∑ x, p x ^ 2) ^ 2 =
      ∑ q ∈ Finset.univ.image φ,
        p q.1 * p q.2.1 * p q.2.2.1 * p q.2.2.2 := by
    have hprod : (∑ x, p x ^ 2) ^ 2 =
        ∑ u : ↥X × ↥X, p u.1 ^ 2 * p u.2 ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Fintype.sum_prod_type]
    rw [hprod, Finset.sum_image (fun a _ b _ hab => hφinj hab)]
    apply Finset.sum_congr rfl
    intro u _
    show p u.1 ^ 2 * p u.2 ^ 2 =
      p (φ u).1 * p (φ u).2.1 * p (φ u).2.2.1 * p (φ u).2.2.2
    simp only [hφ]
    ring
  have hsub : Finset.univ.image φ ⊆ Finset.univ.filter
      (fun q : ↥X × ↥X × ↥X × ↥X =>
        (q.1 : G) + (q.2.1 : G) = (q.2.2.1 : G) + (q.2.2.2 : G)) := by
    intro q hq
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show ((φ u).1 : G) + ((φ u).2.1 : G) = ((φ u).2.2.1 : G) + ((φ u).2.2.2 : G)
    simp only [hφ]
    exact add_comm _ _
  have hle : (∑ q ∈ Finset.univ.image φ,
        p q.1 * p q.2.1 * p q.2.2.1 * p q.2.2.2) ≤
      ∑ q ∈ Finset.univ.filter
          (fun q : ↥X × ↥X × ↥X × ↥X =>
            (q.1 : G) + (q.2.1 : G) = (q.2.2.1 : G) + (q.2.2.2 : G)),
        p q.1 * p q.2.1 * p q.2.2.1 * p q.2.2.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q _ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (hp0 _)) (hp0 _)
  rw [hU, energy_eq_sum_filter_quad]
  exact hle

/-- **W2(a)**: `∑ x, p x ^ 2 ≤ √(E p)` for `p ≥ 0`, constant exactly `1`. -/
theorem sum_sq_le_sqrt_energy {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) :
    (∑ x, p x ^ 2) ≤ Real.sqrt (energy X p) :=
  Real.le_sqrt_of_sq_le (sq_sum_sq_le_energy hp0)

/-! ## Uniform distribution and W2(c) pointwise bounds -/

/-- Uniform probability on `↥X`. -/
noncomputable def uniformProb (X : Finset G) : ↥X → ℝ :=
  fun _ => 1 / (X.card : ℝ)

omit [AddCommGroup G] [DecidableEq G] in
theorem uniformProb_nonneg (X : Finset G) : ∀ x, 0 ≤ uniformProb X x := by
  intro x
  unfold uniformProb
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

omit [AddCommGroup G] [DecidableEq G] in
theorem sum_uniformProb {X : Finset G} (hX : X.Nonempty) :
    (∑ x, uniformProb X x) = 1 := by
  have hn : (X.card : ℝ) ≠ 0 := by
    have : 0 < X.card := Finset.card_pos.mpr hX
    exact_mod_cast (Nat.pos_iff_ne_zero.mp this)
  unfold uniformProb
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

theorem sum_indicator_add_le_one {X : Finset G} {a : ↥X} {s : G} :
    (∑ b : ↥X, if (a : G) + (b : G) = s then (1 : ℝ) else 0) ≤ 1 := by
  have hcard : (Finset.univ.filter (fun b : ↥X => (a : G) + (b : G) = s)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro b1 hb1 b2 hb2
    rw [Finset.mem_filter] at hb1 hb2
    apply Subtype.ext
    apply add_left_cancel (a := (a : G))
    rw [hb1.2, hb2.2]
  calc (∑ b : ↥X, if (a : G) + (b : G) = s then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun b : ↥X => (a : G) + (b : G) = s)).card : ℝ) := by
        simp
    _ ≤ 1 := by exact_mod_cast hcard

/-- For the uniform `p`, each convolution value is `≤ 1/|X|`:
`r(s) ≤ |X|` in CAPACITY §2.3 (at most one partner per first coordinate). -/
theorem convAt_uniformProb_le {X : Finset G} (hX : X.Nonempty) (s : G) :
    convAt (uniformProb X) s ≤ 1 / (X.card : ℝ) := by
  have hn : (0 : ℝ) < (X.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX
  have hc : (0 : ℝ) ≤ (1 / (X.card : ℝ)) * (1 / (X.card : ℝ)) :=
    mul_nonneg (by positivity) (by positivity)
  unfold convAt uniformProb
  calc (∑ a : ↥X, ∑ b : ↥X,
          if (a : G) + (b : G) = s then (1 / (X.card : ℝ)) * (1 / (X.card : ℝ)) else 0)
      ≤ ∑ _a : ↥X, (1 / (X.card : ℝ)) * (1 / (X.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro a _
        have hfactor : (∑ b : ↥X,
              if (a : G) + (b : G) = s then
                (1 / (X.card : ℝ)) * (1 / (X.card : ℝ)) else 0) =
            ((1 / (X.card : ℝ)) * (1 / (X.card : ℝ))) *
              ∑ b : ↥X, if (a : G) + (b : G) = s then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : (a : G) + (b : G) = s <;> simp [hb]
        rw [hfactor]
        calc ((1 / (X.card : ℝ)) * (1 / (X.card : ℝ))) *
              (∑ b : ↥X, if (a : G) + (b : G) = s then (1 : ℝ) else 0)
            ≤ ((1 / (X.card : ℝ)) * (1 / (X.card : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left sum_indicator_add_le_one hc
          _ = (1 / (X.card : ℝ)) * (1 / (X.card : ℝ)) := mul_one _
    _ = 1 / (X.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        field_simp

/-- `E(uniform) ≤ 1/|X|` (W2(c) lower bound on `W`, CAPACITY §2.3). -/
theorem energy_uniformProb_le {X : Finset G} (hX : X.Nonempty) :
    energy X (uniformProb X) ≤ 1 / (X.card : ℝ) := by
  have hsum : (∑ s ∈ sumFinset X, convAt (uniformProb X) s) = 1 := by
    rw [sum_convAt_sumFinset, sum_uniformProb hX]
    simp
  unfold energy
  calc (∑ s ∈ sumFinset X, (convAt (uniformProb X) s) ^ 2)
      ≤ ∑ s ∈ sumFinset X, convAt (uniformProb X) s * (1 / (X.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro s _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (convAt_uniformProb_le hX s)
          (convAt_nonneg' (uniformProb_nonneg X) s)
    _ = (∑ s ∈ sumFinset X, convAt (uniformProb X) s) * (1 / (X.card : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = 1 / (X.card : ℝ) := by rw [hsum, one_mul]

/-- `1 ≤ |X+X| · E(p)` for every probability `p` (W2(c) upper bound on
`W`: `p*p` supported on `X+X` and summing to `1`, Cauchy--Schwarz). -/
theorem one_le_card_sumFinset_mul_energy {X : Finset G} {p : ↥X → ℝ}
    (hp1 : ∑ x, p x = 1) :
    (1 : ℝ) ≤ ((sumFinset X).card : ℝ) * energy X p := by
  have hCS : (∑ s ∈ sumFinset X, convAt p s) ^ 2 ≤
      ((sumFinset X).card : ℝ) * ∑ s ∈ sumFinset X, (convAt p s) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [sum_convAt_sumFinset, hp1] at hCS
  simp only [one_pow] at hCS
  exact hCS

/-! ## `minEnergy` and `capacityW` via `sInf` -/

/-- The set of energies of probabilities on `↥X`. -/
def energySet (X : Finset G) : Set ℝ :=
  {e | ∃ p : ↥X → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ energy X p = e}

/-- `minEnergy X = inf_p E(p)` over the probability simplex on `↥X`
(CAPACITY: `W(X) = 1 / min_p E(p)`).  Attainment is proved in
`exists_minimizer_energy` below. -/
noncomputable def minEnergy (X : Finset G) : ℝ :=
  sInf (energySet X)

/-- Capacity `W(X) = 1 / minEnergy X`. -/
noncomputable def capacityW (X : Finset G) : ℝ :=
  (minEnergy X)⁻¹

theorem energySet_nonempty {X : Finset G} (hX : X.Nonempty) :
    (energySet X).Nonempty :=
  ⟨energy X (uniformProb X), uniformProb X, uniformProb_nonneg X,
    sum_uniformProb hX, rfl⟩

theorem energySet_bddBelow (X : Finset G) : BddBelow (energySet X) := by
  refine ⟨0, ?_⟩
  intro e he
  obtain ⟨p, -, -, rfl⟩ := he
  exact energy_nonneg p

theorem minEnergy_le {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    minEnergy X ≤ energy X p :=
  csInf_le (energySet_bddBelow X) ⟨p, hp0, hp1, rfl⟩

theorem le_minEnergy {X : Finset G} (hX : X.Nonempty) {a : ℝ}
    (h : ∀ p : ↥X → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → a ≤ energy X p) :
    a ≤ minEnergy X := by
  apply le_csInf (energySet_nonempty hX)
  intro e he
  obtain ⟨p, hp0, hp1, rfl⟩ := he
  exact h p hp0 hp1

theorem one_div_card_sumFinset_le_minEnergy {X : Finset G} (hX : X.Nonempty) :
    1 / ((sumFinset X).card : ℝ) ≤ minEnergy X := by
  have hcard : (0 : ℝ) < ((sumFinset X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (sumFinset_nonempty hX)
  apply le_minEnergy hX
  intro p _ hp1
  rw [div_le_iff₀ hcard]
  have h := one_le_card_sumFinset_mul_energy hp1
  linarith [h]

theorem minEnergy_pos {X : Finset G} (hX : X.Nonempty) :
    0 < minEnergy X := by
  have hcard : (0 : ℝ) < ((sumFinset X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (sumFinset_nonempty hX)
  exact lt_of_lt_of_le (by positivity) (one_div_card_sumFinset_le_minEnergy hX)

/-- W2(c) upper bound: `W(X) ≤ |X+X|`. -/
theorem capacityW_le_card_sumFinset {X : Finset G} (hX : X.Nonempty) :
    capacityW X ≤ ((sumFinset X).card : ℝ) := by
  have hcard : (0 : ℝ) < ((sumFinset X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (sumFinset_nonempty hX)
  unfold capacityW
  calc (minEnergy X)⁻¹ ≤ (1 / ((sumFinset X).card : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (one_div_card_sumFinset_le_minEnergy hX)
    _ = ((sumFinset X).card : ℝ) := by rw [one_div, inv_inv]

/-- W2(c) lower bound: `|X| ≤ W(X)`. -/
theorem card_le_capacityW {X : Finset G} (hX : X.Nonempty) :
    (X.card : ℝ) ≤ capacityW X := by
  have hle : minEnergy X ≤ 1 / (X.card : ℝ) :=
    le_trans (minEnergy_le (uniformProb_nonneg X) (sum_uniformProb hX))
      (energy_uniformProb_le hX)
  unfold capacityW
  calc (X.card : ℝ) = (1 / (X.card : ℝ))⁻¹ := by rw [one_div, inv_inv]
    _ ≤ (minEnergy X)⁻¹ := inv_anti₀ (minEnergy_pos hX) hle

theorem card_le_capacityW_le_card_sumFinset {X : Finset G} (hX : X.Nonempty) :
    (X.card : ℝ) ≤ capacityW X ∧ capacityW X ≤ ((sumFinset X).card : ℝ) :=
  ⟨card_le_capacityW hX, capacityW_le_card_sumFinset hX⟩

/-! ## W2(b): the `A²(1+√|Y|)²` ceiling -/

/-- Doubling-injectivity on `Y` (CAPACITY assumes a torsion-free ambient
group, so `y ↦ 2y` is injective; without it the Cauchy--Schwarz step
below is false in general, e.g. `ZMod 2`). -/
theorem sum_double_sq_le_energy {X Y : Finset G} {p : ↥X → ℝ}
    (_hp0 : ∀ x, 0 ≤ p x)
    (h2inj : ∀ a ∈ Y, ∀ b ∈ Y, a + a = b + b → a = b) :
    (∑ y ∈ Y, (convAt p (y + y)) ^ 2) ≤ energy X p := by
  have heq : (∑ y ∈ Y, (convAt p (y + y)) ^ 2) =
      ∑ s ∈ doubleFinset Y, (convAt p s) ^ 2 := by
    unfold doubleFinset
    rw [Finset.sum_image (fun a ha b hb hab => h2inj a ha b hb hab)]
  calc (∑ y ∈ Y, (convAt p (y + y)) ^ 2)
      = ∑ s ∈ doubleFinset Y, (convAt p s) ^ 2 := heq
    _ ≤ ∑ s ∈ doubleFinset Y ∪ sumFinset X, (convAt p s) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun s _ _ => sq_nonneg _)
    _ = ∑ s ∈ sumFinset X, (convAt p s) ^ 2 := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro s _ hsnot
        rw [convAt_eq_zero_of_not_mem hsnot]
        simp
    _ = energy X p := rfl

/-- Cauchy--Schwarz over `Y`: `∑_{y∈Y} (p*p)(2y) ≤ √|Y| · √E(p)`. -/
theorem sum_convAt_double_le {X Y : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x)
    (h2inj : ∀ a ∈ Y, ∀ b ∈ Y, a + a = b + b → a = b) :
    (∑ y ∈ Y, convAt p (y + y)) ≤
      Real.sqrt (Y.card : ℝ) * Real.sqrt (energy X p) := by
  have hCS : (∑ y ∈ Y, convAt p (y + y)) ^ 2 ≤
      (Y.card : ℝ) * ∑ y ∈ Y, (convAt p (y + y)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hle : (∑ y ∈ Y, convAt p (y + y)) ^ 2 ≤ (Y.card : ℝ) * energy X p :=
    le_trans hCS (mul_le_mul_of_nonneg_left (sum_double_sq_le_energy hp0 h2inj)
      (Nat.cast_nonneg _))
  have hsqrt := Real.le_sqrt_of_sq_le hle
  rwa [Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt

/-- W1 + W2(a) + Cauchy--Schwarz: every probability has
`E(p) ≥ 1 / (A² (1+√|Y|)²)` (CAPACITY §2.2). -/
theorem inv_le_energy_of_w1 {X Y : Finset G} {A : ℕ} (hA : 0 < A)
    (hα : alphaMid X Y ≤ A)
    (h2inj : ∀ a ∈ Y, ∀ b ∈ Y, a + a = b + b → a = b)
    {p : ↥X → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    1 / ((A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2) ≤ energy X p := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hbpos : (0 : ℝ) < 1 + Real.sqrt (Y.card : ℝ) := by
    have := Real.sqrt_nonneg (Y.card : ℝ)
    linarith
  have hw1 := w1_bound hA hα hp0 hp1
  have hU := sum_sq_le_sqrt_energy hp0
  have hV := sum_convAt_double_le hp0 h2inj
  have hchain : 1 / (A : ℝ) ≤
      Real.sqrt (energy X p) * (1 + Real.sqrt (Y.card : ℝ)) := by
    calc 1 / (A : ℝ) ≤ (∑ x, p x ^ 2) + ∑ y ∈ Y, convAt p (y + y) := hw1
      _ ≤ Real.sqrt (energy X p) +
            Real.sqrt (Y.card : ℝ) * Real.sqrt (energy X p) := add_le_add hU hV
      _ = Real.sqrt (energy X p) * (1 + Real.sqrt (Y.card : ℝ)) := by ring
  have hsq : (1 / (A : ℝ)) ^ 2 ≤
      energy X p * (1 + Real.sqrt (Y.card : ℝ)) ^ 2 := by
    calc (1 / (A : ℝ)) ^ 2 ≤
          (Real.sqrt (energy X p) * (1 + Real.sqrt (Y.card : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hchain 2
      _ = energy X p * (1 + Real.sqrt (Y.card : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (energy_nonneg p)]
  have heq : 1 / ((A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2) =
      (1 / (A : ℝ)) ^ 2 / (1 + Real.sqrt (Y.card : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, div_div]
  rw [heq]
  exact (div_le_iff₀ (pow_pos hbpos 2)).mpr hsq

/-- **W2(b)**: `W(X) ≤ A² (1 + √|Y|)²` when `α(G(X,Y)) ≤ A`
(midpoint convention of W1) and doubling is injective on `Y`. -/
theorem capacityW_le_of_alphaMid_le {X Y : Finset G} {A : ℕ}
    (hX : X.Nonempty) (hA : 0 < A) (hα : alphaMid X Y ≤ A)
    (h2inj : ∀ a ∈ Y, ∀ b ∈ Y, a + a = b + b → a = b) :
    capacityW X ≤ (A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2 := by
  have hbound : 1 / ((A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2) ≤
      minEnergy X :=
    le_minEnergy hX (fun p hp0 hp1 => inv_le_energy_of_w1 hA hα h2inj hp0 hp1)
  have hpos : (0 : ℝ) < 1 / ((A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hbpos : (0 : ℝ) < 1 + Real.sqrt (Y.card : ℝ) := by
      have := Real.sqrt_nonneg (Y.card : ℝ)
      linarith
    positivity
  unfold capacityW
  calc (minEnergy X)⁻¹ ≤
        (1 / ((A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2))⁻¹ :=
        inv_anti₀ hpos hbound
    _ = (A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2 := by
        rw [one_div, inv_inv]

/-- **W2(b), `4A²|Y|` form** (`Y ≠ ∅` is essential). -/
theorem capacityW_le_four_mul {X Y : Finset G} {A : ℕ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hA : 0 < A) (hα : alphaMid X Y ≤ A)
    (h2inj : ∀ a ∈ Y, ∀ b ∈ Y, a + a = b + b → a = b) :
    capacityW X ≤ 4 * (A : ℝ) ^ 2 * (Y.card : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (Y.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hY
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Y.card : ℝ) := Real.one_le_sqrt.mpr hn1
  have hfac : (1 + Real.sqrt (Y.card : ℝ)) ^ 2 ≤ 4 * (Y.card : ℝ) := by
    calc (1 + Real.sqrt (Y.card : ℝ)) ^ 2 ≤ (2 * Real.sqrt (Y.card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by have := Real.sqrt_nonneg (Y.card : ℝ); linarith)
            (by linarith) 2
      _ = 4 * (Y.card : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  calc capacityW X ≤ (A : ℝ) ^ 2 * (1 + Real.sqrt (Y.card : ℝ)) ^ 2 :=
        capacityW_le_of_alphaMid_le hX hA hα h2inj
    _ ≤ (A : ℝ) ^ 2 * (4 * (Y.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
    _ = 4 * (A : ℝ) ^ 2 * (Y.card : ℝ) := by ring

/-! ## W3: triple convolution, gradient identity, Euler identity -/

/-- Ambient support of the certificate: `F+F-F`. -/
def tripleFinset (X : Finset G) : Finset G :=
  (X ×ˢ X ×ˢ X).image fun abc => abc.1 + abc.2.1 - abc.2.2

theorem mem_tripleFinset {X : Finset G} {t : G} :
    t ∈ tripleFinset X ↔
      ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a + b - c = t := by
  simp only [tripleFinset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, habc⟩
    exact ⟨a, ha, b, hb, c, hc, habc⟩
  · rintro ⟨a, ha, b, hb, c, hc, habc⟩
    exact ⟨(a, b, c), ⟨ha, hb, hc⟩, habc⟩

/-- Triple convolution `(p*p* p̃)(t) = ∑_{x+y=z+t} p x p y p z`
(CAPACITY §3: `p̃(x)=p(-x)`, so the condition is `x+y-z=t`). -/
def tripleAt {X : Finset G} (p : ↥X → ℝ) (t : G) : ℝ :=
  ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X,
    if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0

theorem tripleAt_nonneg {X : Finset G} {p : ↥X → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (t : G) : 0 ≤ tripleAt p t := by
  unfold tripleAt
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact mul_nonneg (mul_nonneg (hp0 x) (hp0 y)) (hp0 z)
  · exact le_rfl

theorem tripleAt_eq_zero_of_not_mem {X : Finset G} {p : ↥X → ℝ} {t : G}
    (ht : t ∉ tripleFinset X) : tripleAt p t = 0 := by
  unfold tripleAt
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  apply Finset.sum_eq_zero
  intro z _
  rw [ite_eq_right]
  intro h
  apply ht
  rw [mem_tripleFinset]
  refine ⟨x.1, x.2, y.1, y.2, z.1, z.2, ?_⟩
  have ht' : (x : G) + (y : G) - (z : G) = t := by
    rw [h]
    exact add_sub_cancel_left _ _
  exact ht'

/-- **Gradient identity** (CAPACITY (3), summed form): for a direction
`d`, `∑_s (p*p)(s)·(p*d)(s) = ∑_w d w · triple(w)`.  This is
`∑_s convCross_mul` with the fourth index renamed, using
`x+y=z+w` as the defining condition of `tripleAt`. -/
theorem sum_convAt_mul_convCross_eq_sum_triple {X : Finset G}
    {p d : ↥X → ℝ} :
    (∑ s ∈ sumFinset X, convAt p s * convCross p d s) =
      ∑ w : ↥X, d w * tripleAt p (w : G) := by
  have hquad : (∑ s ∈ sumFinset X, convCross p p s * convCross p d s) =
      ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ e : ↥X,
        if (a : G) + (b : G) = (c : G) + (e : G) then
          p a * p b * p c * d e else 0 :=
    sum_convCross_mul
  have htriple : (∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ e : ↥X,
        if (a : G) + (b : G) = (c : G) + (e : G) then
          p a * p b * p c * d e else 0) =
      ∑ w : ↥X, d w * tripleAt p (w : G) := by
    calc (∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X, ∑ e : ↥X,
          if (a : G) + (b : G) = (c : G) + (e : G) then
            p a * p b * p c * d e else 0)
        = ∑ a : ↥X, ∑ b : ↥X, ∑ e : ↥X, ∑ c : ↥X,
            if (a : G) + (b : G) = (c : G) + (e : G) then
              p a * p b * p c * d e else 0 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_comm
      _ = ∑ a : ↥X, ∑ e : ↥X, ∑ b : ↥X, ∑ c : ↥X,
            if (a : G) + (b : G) = (c : G) + (e : G) then
              p a * p b * p c * d e else 0 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ e : ↥X, ∑ a : ↥X, ∑ b : ↥X, ∑ c : ↥X,
            if (a : G) + (b : G) = (c : G) + (e : G) then
              p a * p b * p c * d e else 0 := Finset.sum_comm
      _ = ∑ e : ↥X, d e * tripleAt p (e : G) := by
          apply Finset.sum_congr rfl
          intro e _
          unfold tripleAt
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          by_cases h : (a : G) + (b : G) = (c : G) + (e : G) <;> simp [h]
          ring
  calc (∑ s ∈ sumFinset X, convAt p s * convCross p d s)
      = ∑ s ∈ sumFinset X, convCross p p s * convCross p d s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [convAt_eq_convCross_self]
    _ = ∑ w : ↥X, d w * tripleAt p (w : G) := hquad.trans htriple

/-- **Euler identity**: `∑_w p w · triple(w) = E(p)`
(CAPACITY §3.2: `∑ p_t ∂_t E = 4E`, divided by `4`). -/
theorem sum_mul_tripleAt_eq_energy {X : Finset G} {p : ↥X → ℝ} :
    (∑ w : ↥X, p w * tripleAt p (w : G)) = energy X p := by
  have h := sum_convAt_mul_convCross_eq_sum_triple (p := p) (d := p)
  rw [← h]
  unfold energy
  apply Finset.sum_congr rfl
  intro s _
  rw [convAt_eq_convCross_self, pow_two]

/-- `∑_{t∈F+F-F} triple(t) = (∑ p)^3` (ambient sum, Correction C2). -/
theorem sum_tripleAt_tripleFinset {X : Finset G} {p : ↥X → ℝ} :
    (∑ t ∈ tripleFinset X, tripleAt p t) = (∑ x, p x) ^ 3 := by
  have hinner : ∀ x y z : ↥X,
      (∑ t ∈ tripleFinset X,
        if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0) =
        p x * p y * p z := by
    intro x y z
    set v : G := (x : G) + (y : G) - (z : G) with hv
    have hvmem : v ∈ tripleFinset X :=
      mem_tripleFinset.mpr ⟨x.1, x.2, y.1, y.2, z.1, z.2, rfl⟩
    have hcond : (x : G) + (y : G) = (z : G) + v := by
      rw [hv]
      abel
    have h := Finset.sum_eq_single v
      (s := tripleFinset X)
      (f := fun t => if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0)
      (fun t _ hne => by
        rw [ite_eq_right]
        intro ht
        apply hne
        have ht' : t = (x : G) + (y : G) - (z : G) := by
          have h2 := congrArg (fun w : G => w - (z : G)) ht
          rw [add_sub_cancel_left] at h2
          exact h2.symm
        exact ht')
      (fun hnot => absurd hvmem hnot)
    rw [ite_eq_left hcond] at h
    exact h
  calc (∑ t ∈ tripleFinset X, tripleAt p t)
      = ∑ t ∈ tripleFinset X, ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X,
          if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0 := rfl
    _ = ∑ x : ↥X, ∑ t ∈ tripleFinset X, ∑ y : ↥X, ∑ z : ↥X,
          if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0 :=
        Finset.sum_comm
    _ = ∑ x : ↥X, ∑ y : ↥X, ∑ t ∈ tripleFinset X, ∑ z : ↥X,
          if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X, ∑ t ∈ tripleFinset X,
          if (x : G) + (y : G) = (z : G) + t then p x * p y * p z else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_comm
    _ = ∑ x : ↥X, ∑ y : ↥X, ∑ z : ↥X, p x * p y * p z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => hinner x y z
    _ = (∑ x, p x) ^ 3 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- The certificate `ψ(t) = triple(t) / E(p)`. -/
noncomputable def psiAt {X : Finset G} (p : ↥X → ℝ) (t : G) : ℝ :=
  tripleAt p t / energy X p

theorem psiAt_nonneg {X : Finset G} {p : ↥X → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (t : G) : 0 ≤ psiAt p t :=
  div_nonneg (tripleAt_nonneg hp0 t) (energy_nonneg p)

/-! ## Quartic expansion along a segment (CAPACITY §3.2) -/

theorem convAt_add_smul {X : Finset G} {p d : ↥X → ℝ} (ε : ℝ) (s : G) :
    convAt (fun x => p x + ε * d x) s =
      convAt p s + ε * (convCross p d s + convCross d p s) +
        ε ^ 2 * convCross d d s := by
  have hterm : ∀ a b : ↥X,
      (if (a : G) + (b : G) = s then (p a + ε * d a) * (p b + ε * d b) else 0) =
        (if (a : G) + (b : G) = s then p a * p b else 0) +
          ε * ((if (a : G) + (b : G) = s then p a * d b else 0) +
            (if (a : G) + (b : G) = s then d a * p b else 0)) +
          ε ^ 2 * (if (a : G) + (b : G) = s then d a * d b else 0) := by
    intro a b
    by_cases h : (a : G) + (b : G) = s <;> simp [h]
    ring
  unfold convAt convCross
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]

/-- `E(p + εd)` is a quartic polynomial in `ε` whose first-order
coefficient is `4 · ∑_w d w · triple(w)` (CAPACITY (3): `∂E = 4·triple`
in the direction `d`).  Pure finite-sum algebra, no analysis. -/
theorem exists_energy_expansion {X : Finset G} {p d : ↥X → ℝ} :
    ∃ C2 C3 C4 : ℝ, ∀ ε : ℝ,
      energy X (fun x => p x + ε * d x) =
        energy X p + ε * (4 * ∑ w : ↥X, d w * tripleAt p (w : G)) +
          ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4 := by
  refine ⟨∑ s ∈ sumFinset X,
      (4 * (convCross p d s) ^ 2 + 2 * convAt p s * convCross d d s),
    ∑ s ∈ sumFinset X, 4 * convCross p d s * convCross d d s,
    ∑ s ∈ sumFinset X, (convCross d d s) ^ 2, ?_⟩
  intro ε
  have hsq : ∀ s : G,
      (convAt (fun x => p x + ε * d x) s) ^ 2 =
        (convAt p s) ^ 2 + ε * (4 * convAt p s * convCross p d s) +
          ε ^ 2 * (4 * (convCross p d s) ^ 2 +
            2 * convAt p s * convCross d d s) +
          ε ^ 3 * (4 * convCross p d s * convCross d d s) +
          ε ^ 4 * (convCross d d s) ^ 2 := by
    intro s
    rw [convAt_add_smul, convCross_comm d p s]
    ring
  calc energy X (fun x => p x + ε * d x)
      = ∑ s ∈ sumFinset X, (convAt (fun x => p x + ε * d x) s) ^ 2 := rfl
    _ = ∑ s ∈ sumFinset X,
          ((convAt p s) ^ 2 + ε * (4 * convAt p s * convCross p d s) +
            ε ^ 2 * (4 * (convCross p d s) ^ 2 +
              2 * convAt p s * convCross d d s) +
            ε ^ 3 * (4 * convCross p d s * convCross d d s) +
            ε ^ 4 * (convCross d d s) ^ 2) :=
        Finset.sum_congr rfl fun s _ => hsq s
    _ = energy X p +
          ε * (4 * ∑ s ∈ sumFinset X, convAt p s * convCross p d s) +
          ε ^ 2 * (∑ s ∈ sumFinset X,
            (4 * (convCross p d s) ^ 2 + 2 * convAt p s * convCross d d s)) +
          ε ^ 3 * (∑ s ∈ sumFinset X, 4 * convCross p d s * convCross d d s) +
          ε ^ 4 * (∑ s ∈ sumFinset X, (convCross d d s) ^ 2) := by
        unfold energy
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have e1 : (∑ s ∈ sumFinset X, 4 * convAt p s * convCross p d s) =
            4 * ∑ s ∈ sumFinset X, convAt p s * convCross p d s := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        rw [e1]
    _ = energy X p + ε * (4 * ∑ w : ↥X, d w * tripleAt p (w : G)) +
          ε ^ 2 * (∑ s ∈ sumFinset X,
            (4 * (convCross p d s) ^ 2 + 2 * convAt p s * convCross d d s)) +
          ε ^ 3 * (∑ s ∈ sumFinset X, 4 * convCross p d s * convCross d d s) +
          ε ^ 4 * (∑ s ∈ sumFinset X, (convCross d d s) ^ 2) := by
        rw [sum_convAt_mul_convCross_eq_sum_triple]

omit [AddCommGroup G] [DecidableEq G] in
/-- If a quartic polynomial `εC₁+ε²C₂+ε³C₃+ε⁴C₄` is nonnegative on
`[0,δ]`, then `C₁ ≥ 0` (explicit small-`ε` choice; this extracts the
right-derivative sign at a minimizer without analysis). -/
theorem coeff_nonneg_of_nonneg_near_zero {C1 C2 C3 C4 δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      0 ≤ ε * C1 + ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4) :
    0 ≤ C1 := by
  by_contra hC
  push Not at hC
  set M : ℝ := |C2| + |C3| + |C4| + 1 with hMdef
  have hM : 0 < M := by
    rw [hMdef]
    have h1 := abs_nonneg C2
    have h2 := abs_nonneg C3
    have h3 := abs_nonneg C4
    linarith
  set ε : ℝ := min (δ / 2) (min (1 / 2) ((-C1) / (4 * M))) with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    apply lt_min (by linarith)
    apply lt_min (by norm_num)
    exact div_pos (by linarith) (mul_pos (by norm_num) hM)
  have hεδ : ε ≤ δ := by
    have h1 : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have hε1 : ε ≤ 1 := by
    have h1 : ε ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hεM : ε * M ≤ (-C1) / 4 := by
    have hεle : ε ≤ (-C1) / (4 * M) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc ε * M ≤ ((-C1) / (4 * M)) * M :=
          mul_le_mul_of_nonneg_right hεle hM.le
      _ = (-C1) / 4 := by field_simp
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
  have hR : ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4 ≤ ε ^ 2 * M := by
    have hpow3 : ε ^ 3 ≤ ε ^ 2 := by
      calc ε ^ 3 = ε ^ 2 * ε := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 hε2
        _ = ε ^ 2 := mul_one _
    have hpow4 : ε ^ 4 ≤ ε ^ 2 := by
      have hεsq1 : ε ^ 2 ≤ 1 := by
        calc ε ^ 2 ≤ 1 ^ 2 := by
              apply pow_le_pow_left₀ hεpos.le hε1
          _ = 1 := by norm_num
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hεsq1 hε2
        _ = ε ^ 2 := mul_one _
    have step2 : ε ^ 2 * C2 ≤ ε ^ 2 * |C2| :=
      mul_le_mul_of_nonneg_left (le_abs_self C2) hε2
    have step3 : ε ^ 3 * C3 ≤ ε ^ 2 * |C3| := by
      calc ε ^ 3 * C3 ≤ ε ^ 3 * |C3| :=
            mul_le_mul_of_nonneg_left (le_abs_self C3) (by positivity)
        _ ≤ ε ^ 2 * |C3| :=
            mul_le_mul_of_nonneg_right hpow3 (abs_nonneg C3)
    have step4 : ε ^ 4 * C4 ≤ ε ^ 2 * |C4| := by
      calc ε ^ 4 * C4 ≤ ε ^ 4 * |C4| :=
            mul_le_mul_of_nonneg_left (le_abs_self C4) (by positivity)
        _ ≤ ε ^ 2 * |C4| :=
            mul_le_mul_of_nonneg_right hpow4 (abs_nonneg C4)
    calc ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4
        ≤ ε ^ 2 * |C2| + ε ^ 2 * |C3| + ε ^ 2 * |C4| := by
          exact add_le_add (add_le_add step2 step3) step4
      _ = ε ^ 2 * (|C2| + |C3| + |C4|) := by ring
      _ ≤ ε ^ 2 * M := by
          apply mul_le_mul_of_nonneg_left _ hε2
          rw [hMdef]
          have h1 := abs_nonneg C2
          linarith
  have hε2M : ε ^ 2 * M ≤ ε * ((-C1) / 4) := by
    calc ε ^ 2 * M = ε * (ε * M) := by ring
      _ ≤ ε * ((-C1) / 4) := mul_le_mul_of_nonneg_left hεM hεpos.le
  have htotal := h ε hεpos.le hεδ
  have hlt : ε * C1 + ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4 < 0 := by
    have hR2 : ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4 ≤ ε * ((-C1) / 4) :=
      le_trans hR hε2M
    calc ε * C1 + ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4
        = ε * C1 + (ε ^ 2 * C2 + ε ^ 3 * C3 + ε ^ 4 * C4) := by ring
      _ ≤ ε * C1 + ε * ((-C1) / 4) := by linarith [hR2]
      _ = ε * (3 * C1 / 4) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hεpos (by linarith)
  linarith

/-! ## W3 perturbation: `triple(u) ≤ triple(t)` at a minimizer -/

/-- **Perturbation lemma** (CAPACITY §3.2): at a global minimizer `p`,
for `0 < p u` and any `t`, `triple(u) ≤ triple(t)`.  The direction
`d = δ_t - δ_u` gives the quartic `E(p+εd)` with first-order coefficient
`4(triple(t)-triple(u)) ≥ 0` (feasible for `0 ≤ ε ≤ p u`). -/
theorem tripleAt_le_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q)
    {t u : ↥X} (hu : 0 < p u) :
    tripleAt p (u : G) ≤ tripleAt p (t : G) := by
  by_cases htu : t = u
  · subst htu
    exact le_rfl
  set d : ↥X → ℝ := fun w =>
    (if w = t then (1 : ℝ) else 0) - (if w = u then (1 : ℝ) else 0) with hd
  have hdt : d t = 1 := by simp [hd, htu]
  have hdu : d u = -1 := by simp [hd, Ne.symm htu]
  have hdne : ∀ w : ↥X, w ≠ t → w ≠ u → d w = 0 := by
    intro w hwt hwu
    simp [hd, hwt, hwu]
  have hsum_d : (∑ w, d w) = 0 := by
    have hterm : ∀ w : ↥X, d w =
        (if w = t then (1 : ℝ) else 0) - (if w = u then (1 : ℝ) else 0) :=
      fun w => rfl
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  have hsum_triple : (∑ w, d w * tripleAt p (w : G)) =
      tripleAt p (t : G) - tripleAt p (u : G) := by
    have hterm : ∀ w : ↥X, d w * tripleAt p (w : G) =
        (if w = t then tripleAt p (w : G) else 0) -
          (if w = u then tripleAt p (w : G) else 0) := by
      intro w
      by_cases hwt : w = t
      · subst hwt
        simp [hdt, htu]
      · by_cases hwu : w = u
        · subst hwu
          simp [hdu, Ne.symm htu]
        · simp [hdne w hwt hwu, hwt, hwu]
    calc (∑ w, d w * tripleAt p (w : G))
        = ∑ w, ((if w = t then tripleAt p (w : G) else 0) -
            (if w = u then tripleAt p (w : G) else 0)) :=
          Finset.sum_congr rfl fun w _ => hterm w
      _ = tripleAt p (t : G) - tripleAt p (u : G) := by
          rw [Finset.sum_sub_distrib]
          simp
  have hprob : ∀ ε : ℝ, 0 ≤ ε → ε ≤ p u →
      (∀ x, 0 ≤ p x + ε * d x) ∧ (∑ x, (p x + ε * d x)) = 1 := by
    intro ε hε0 hεu
    constructor
    · intro x
      by_cases hxt : x = t
      · subst hxt
        rw [hdt]
        exact add_nonneg (hp0 x) (mul_nonneg hε0 zero_le_one)
      · by_cases hxu : x = u
        · subst hxu
          rw [hdu]
          have : p x + ε * (-1) = p x - ε := by ring
          rw [this]
          linarith
        · rw [hdne x hxt hxu]
          simp [hp0 x]
    · calc (∑ x, (p x + ε * d x))
          = (∑ x, p x) + ε * ∑ x, d x := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 1 := by rw [hp1, hsum_d]; simp
  obtain ⟨C2, C3, C4, hexp⟩ := exists_energy_expansion (p := p) (d := d)
  have hcoeff : 0 ≤ 4 * (tripleAt p (t : G) - tripleAt p (u : G)) :=
    coeff_nonneg_of_nonneg_near_zero
      (C1 := 4 * (tripleAt p (t : G) - tripleAt p (u : G)))
      (C2 := C2) (C3 := C3) (C4 := C4) (δ := p u) hu (by
        intro ε hε0 hεu
        have hminε := hmin (fun x => p x + ε * d x) (hprob ε hε0 hεu).1
          (hprob ε hε0 hεu).2
        have hexpε := hexp ε
        rw [hsum_triple] at hexpε
        linarith [hminε, hexpε])
  linarith

/-! ## Existence of a minimizer (compactness) -/

theorem continuous_finset_sum_local {ι β : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → β → ℝ} [TopologicalSpace β]
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  induction s using Finset.induction with
  | empty =>
      simpa using (continuous_const : Continuous fun _ : β => (0 : ℝ))
  | insert a s ha ih =>
      have hf1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have ih' : Continuous fun x => ∑ i ∈ s, f i x :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfun : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hfun]
      exact hf1.add ih'

theorem continuous_convAt {X : Finset G} (s : G) :
    Continuous fun p : ↥X → ℝ => convAt p s := by
  unfold convAt
  apply continuous_finset_sum_local
  intro a _
  apply continuous_finset_sum_local
  intro b _
  by_cases h : (a : G) + (b : G) = s
  · have hfun : (fun p : ↥X → ℝ =>
        if (a : G) + (b : G) = s then p a * p b else 0) =
        fun p : ↥X → ℝ => p a * p b :=
      funext fun p => by simp [h]
    rw [hfun]
    exact (continuous_apply a).mul (continuous_apply b)
  · simpa [h] using continuous_const

theorem continuous_energy (X : Finset G) : Continuous (energy X) := by
  unfold energy
  apply continuous_finset_sum_local
  intro s _
  exact (continuous_convAt s).pow 2

omit [AddCommGroup G] [DecidableEq G] in
theorem isCompact_probabilitySet {X : Finset G} :
    IsCompact {p : ↥X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)} := by
  classical
  have h1 : IsClosed {p : ↥X → ℝ | ∀ x, 0 ≤ p x} := by
    have heq : {p : ↥X → ℝ | ∀ x, 0 ≤ p x} = ⋂ x, {p : ↥X → ℝ | 0 ≤ p x} := by
      ext p
      simp [Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun x =>
      isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {p : ↥X → ℝ | (∑ x, p x) = 1} :=
    isClosed_eq (continuous_finset_sum_local fun x _ => continuous_apply x)
      continuous_const
  have hclosed : IsClosed {p : ↥X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)} := by
    have heq : {p : ↥X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)} =
        {p : ↥X → ℝ | ∀ x, 0 ≤ p x} ∩ {p : ↥X → ℝ | (∑ x, p x) = 1} := by
      ext p
      simp
    rw [heq]
    exact h1.inter h2
  have hbox : IsCompact (Set.univ.pi fun _ : ↥X => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hbox.of_isClosed_subset hclosed
  intro p hp
  obtain ⟨hp0, hp1⟩ := hp
  rw [Set.mem_univ_pi]
  intro x
  refine ⟨hp0 x, ?_⟩
  have hle : p x ≤ ∑ i, p i :=
    Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ x)
  rwa [hp1] at hle

/-- A global minimizer of `E` on the simplex exists (simplex compact,
`E` continuous), for `X` nonempty. -/
theorem exists_minimizer_energy {X : Finset G} (hX : X.Nonempty) :
    ∃ p : ↥X → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
        energy X p ≤ energy X q := by
  have hne : ({p : ↥X → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1)}).Nonempty :=
    ⟨uniformProb X, uniformProb_nonneg X, sum_uniformProb hX⟩
  obtain ⟨p, hpS, hminOn⟩ :=
    isCompact_probabilitySet.exists_isMinOn hne (continuous_energy X).continuousOn
  refine ⟨p, hpS.1, hpS.2, ?_⟩
  intro q hq0 hq1
  exact (isMinOn_iff.mp hminOn) q ⟨hq0, hq1⟩

/-- At a minimizer, `E(p) = minEnergy X = (W X)⁻¹` in value. -/
theorem energy_eq_minEnergy_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q) :
    energy X p = minEnergy X := by
  obtain ⟨x0, hx0⟩ := exists_ne_zero_of_sum_eq_one hp1
  apply le_antisymm
  · apply le_minEnergy ⟨x0.1, x0.2⟩
    intro q hq0 hq1
    exact hmin q hq0 hq1
  · exact minEnergy_le hp0 hp1

/-! ## W3 certificate conclusions -/

theorem energy_pos_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q) :
    0 < energy X p := by
  obtain ⟨x0, -⟩ := exists_ne_zero_of_sum_eq_one hp1
  rw [energy_eq_minEnergy_of_minimizer hp0 hp1 hmin]
  exact minEnergy_pos ⟨x0.1, x0.2⟩

/-- `triple = E(p)` on the support of a minimizer: triple is constant
on the support (perturbation in both directions), and Euler
`∑ p·triple = E` fixes the constant. -/
theorem tripleAt_eq_energy_of_pos_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q)
    {u : ↥X} (hu : p u ≠ 0) :
    tripleAt p (u : G) = energy X p := by
  obtain ⟨u0, hu0⟩ := exists_ne_zero_of_sum_eq_one hp1
  have hupos : 0 < p u0 := lt_of_le_of_ne (hp0 u0) (Ne.symm hu0)
  have hconst : ∀ w : ↥X, p w ≠ 0 →
      tripleAt p (w : G) = tripleAt p (u0 : G) := by
    intro w hw
    have hwpos : 0 < p w := lt_of_le_of_ne (hp0 w) (Ne.symm hw)
    apply le_antisymm
    · exact tripleAt_le_of_minimizer hp0 hp1 hmin (t := u0) (u := w) hwpos
    · exact tripleAt_le_of_minimizer hp0 hp1 hmin (t := w) (u := u0) hupos
  have h0eq : tripleAt p (u0 : G) = energy X p := by
    calc tripleAt p (u0 : G)
        = ∑ w, p w * tripleAt p (u0 : G) := by
          rw [← Finset.sum_mul, hp1, one_mul]
      _ = ∑ w, p w * tripleAt p (w : G) := by
          apply Finset.sum_congr rfl
          intro w _
          by_cases hw : p w = 0
          · simp [hw]
          · rw [hconst w hw]
      _ = energy X p := sum_mul_tripleAt_eq_energy
  exact (hconst u hu).trans h0eq

/-- `E(p) ≤ triple(t)` for every `t ∈ F` at a minimizer. -/
theorem energy_le_tripleAt_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q)
    (t : ↥X) :
    energy X p ≤ tripleAt p (t : G) := by
  obtain ⟨u0, hu0⟩ := exists_ne_zero_of_sum_eq_one hp1
  have hupos : 0 < p u0 := lt_of_le_of_ne (hp0 u0) (Ne.symm hu0)
  rw [← tripleAt_eq_energy_of_pos_of_minimizer hp0 hp1 hmin hu0]
  exact tripleAt_le_of_minimizer hp0 hp1 hmin (t := t) (u := u0) hupos

/-- `ψ = 1` on the support of a minimizer. -/
theorem psiAt_eq_one_of_pos_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q)
    {u : ↥X} (hu : p u ≠ 0) :
    psiAt p (u : G) = 1 := by
  have hEpos := energy_pos_of_minimizer hp0 hp1 hmin
  unfold psiAt
  rw [tripleAt_eq_energy_of_pos_of_minimizer hp0 hp1 hmin hu,
    div_self hEpos.ne']

/-- `ψ ≥ 1` on `F` at a minimizer. -/
theorem one_le_psiAt_of_minimizer {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q)
    (t : ↥X) :
    (1 : ℝ) ≤ psiAt p (t : G) := by
  have hEpos := energy_pos_of_minimizer hp0 hp1 hmin
  have hle := energy_le_tripleAt_of_minimizer hp0 hp1 hmin t
  unfold psiAt
  exact (le_div_iff₀ hEpos).mpr (by simpa using hle)

/-- **Ambient sum** (Correction C2): `∑_{t∈F+F-F} ψ(t) = W(F)` at a
minimizer, since `∑ triple = 1` ambiently and `E(p) = 1/W(F)`. -/
theorem sum_psiAt_tripleFinset_eq_capacityW {X : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hmin : ∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      energy X p ≤ energy X q) :
    (∑ t ∈ tripleFinset X, psiAt p t) = capacityW X := by
  calc (∑ t ∈ tripleFinset X, psiAt p t)
      = (∑ t ∈ tripleFinset X, tripleAt p t) / energy X p := by
        simp only [psiAt]
        rw [Finset.sum_div]
    _ = 1 / energy X p := by
        rw [sum_tripleAt_tripleFinset, hp1]
        simp
    _ = capacityW X := by
        unfold capacityW
        rw [energy_eq_minEnergy_of_minimizer hp0 hp1 hmin, one_div]

/-- `ψ` vanishes outside the ambient support `F+F-F`. -/
theorem psiAt_eq_zero_of_not_mem {X : Finset G} {p : ↥X → ℝ} {t : G}
    (ht : t ∉ tripleFinset X) : psiAt p t = 0 := by
  unfold psiAt
  rw [tripleAt_eq_zero_of_not_mem ht, zero_div]

/-- **W3 (CAPACITY §3), bundled form**: for nonempty `F` there is a
minimizer `p` of `E` whose certificate `ψ = triple/E(p)` satisfies
`ψ ≥ 0` ambiently, `ψ ≥ 1` on `F`, `ψ = 1` on `supp p`, and
`∑_{ambient} ψ = W(F)` (sum over the support finset `F+F-F`, outside
which `ψ = 0`). -/
theorem w3_certificate {X : Finset G} (hX : X.Nonempty) :
    ∃ p : ↥X → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      (∀ q : ↥X → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
        energy X p ≤ energy X q) ∧
      (∀ t : G, 0 ≤ psiAt p t) ∧
      (∀ t : ↥X, (1 : ℝ) ≤ psiAt p (t : G)) ∧
      (∀ t : ↥X, p t ≠ 0 → psiAt p (t : G) = 1) ∧
      ((∑ t ∈ tripleFinset X, psiAt p t) = capacityW X) ∧
      (∀ t : G, t ∉ tripleFinset X → psiAt p t = 0) := by
  obtain ⟨p, hp0, hp1, hmin⟩ := exists_minimizer_energy hX
  exact ⟨p, hp0, hp1, hmin,
    fun t => psiAt_nonneg hp0 t,
    fun t => one_le_psiAt_of_minimizer hp0 hp1 hmin t,
    fun t ht => psiAt_eq_one_of_pos_of_minimizer hp0 hp1 hmin ht,
    sum_psiAt_tripleFinset_eq_capacityW hp0 hp1 hmin,
    fun t ht => psiAt_eq_zero_of_not_mem ht⟩

end Erdos787Analytic.W2W3Formalize

#print axioms Erdos787Analytic.W2W3Formalize.sum_sq_le_sqrt_energy
#print axioms Erdos787Analytic.W2W3Formalize.inv_le_energy_of_w1
#print axioms Erdos787Analytic.W2W3Formalize.capacityW_le_of_alphaMid_le
#print axioms Erdos787Analytic.W2W3Formalize.capacityW_le_four_mul
#print axioms Erdos787Analytic.W2W3Formalize.card_le_capacityW_le_card_sumFinset
#print axioms Erdos787Analytic.W2W3Formalize.energy_uniformProb_le
#print axioms Erdos787Analytic.W2W3Formalize.one_le_card_sumFinset_mul_energy
#print axioms Erdos787Analytic.W2W3Formalize.sum_convAt_mul_convCross_eq_sum_triple
#print axioms Erdos787Analytic.W2W3Formalize.exists_energy_expansion
#print axioms Erdos787Analytic.W2W3Formalize.coeff_nonneg_of_nonneg_near_zero
#print axioms Erdos787Analytic.W2W3Formalize.tripleAt_le_of_minimizer
#print axioms Erdos787Analytic.W2W3Formalize.exists_minimizer_energy
#print axioms Erdos787Analytic.W2W3Formalize.psiAt_eq_one_of_pos_of_minimizer
#print axioms Erdos787Analytic.W2W3Formalize.one_le_psiAt_of_minimizer
#print axioms Erdos787Analytic.W2W3Formalize.sum_psiAt_tripleFinset_eq_capacityW
#print axioms Erdos787Analytic.W2W3Formalize.w3_certificate
