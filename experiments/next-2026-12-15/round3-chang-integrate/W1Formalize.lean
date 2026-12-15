import Mathlib

/-!
# W1 (Round 3 R3-A scratch): Motzkin--Straus via mass transfer, specialized to W1

Statement (CAPACITY.md §1, midpoint convention): for finite `X Y` in an
additive commutative group, `α(G(X,Y)) ≤ A` implies for every probability
`p` on `X`,
`∑ x, p x ^ 2 + ∑ y ∈ Y, (p * p) (y + y) ≥ 1 / A`,
where `G(X,Y)` has edges between distinct `x ≠ x'` iff `x + x' ∈ 2Y`
(`2Y = Y.image (· + ·)`), and `α` is the largest independent set.

The proof formalized below is CAPACITY.md §1.1--1.2:
* a graph-general ordered Motzkin--Straus bound proved by finite mass
  transfer (strong induction on support size, no compactness/maximizer
  argument), with the clique case closed by Cauchy--Schwarz;
* assembly with the diagonal explicitly separated (dropped, as it is
  nonnegative).  The image-sum step
  `∑ s ∈ 2Y, (p*p) s ≤ ∑ y ∈ Y, (p*p) (y+y)` is proved for nonnegative
  `p*p` for *every* abelian group (multiplicity of `y ↦ y+y` only helps),
  so no torsion-free/injectivity hypothesis is needed for the inequality.

Vertex type is the subtype `↥X` (`X : Finset G`), matching the frozen
`Edge442` subtype convention (`Sub445G2k.Edge442 W Xi Xj x y` is
`x.val + y.val ∈ W` for `x : ↥Xi`, `y : ↥Xj`); here `W := 2Y`, `Xi = Xj = X`.
No frozen Motzkin--Straus lemma exists in the canonical tree (searched
2026-12-15: `TuranConflict` uses Mathlib's unweighted Turan edge bound;
`Sub441GraphInd` is a grid-moment induction; `hostMaxOfHost200` is the
`X = Y`, sum-convention special case whose max-card pattern
`alphaMid` below generalizes).
-/

namespace Erdos787Analytic.W1Formalize

open Finset

/-! ## Generic ordered quadratic form and shifting -/

section GenericMS

variable {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ}

/-- Ordered bilinear form `∑ u v, c u v * p u * q v`. -/
def bil (c : V → V → ℝ) (p q : V → ℝ) : ℝ :=
  ∑ u, ∑ v, c u v * p u * q v

/-- Ordered quadratic form `∑ u v, c u v * p u * p v`
(twice the unordered edge sum for a 0/1 adjacency). -/
def quad (c : V → V → ℝ) (p : V → ℝ) : ℝ :=
  ∑ u, ∑ v, c u v * p u * p v

/-- Row potential `∑ w, c u w * p w`. -/
def lin (c : V → V → ℝ) (p : V → ℝ) (u : V) : ℝ :=
  ∑ w, c u w * p w

/-- Support of `p` as a finset. -/
noncomputable def supp (p : V → ℝ) : Finset V :=
  Finset.univ.filter (fun x => p x ≠ 0)

omit [DecidableEq V] in
theorem mem_supp {p : V → ℝ} {x : V} : x ∈ supp p ↔ p x ≠ 0 := by
  simp [supp]

omit [DecidableEq V] in
theorem bil_comm (hsymm : ∀ a b, c a b = c b a) (p q : V → ℝ) :
    bil c p q = bil c q p := by
  unfold bil
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [hsymm y x]; ring

omit [DecidableEq V] in
/-- Expansion of `quad` along `p + ε • e`. -/
theorem quad_add_smul (hsymm : ∀ a b, c a b = c b a) (p e : V → ℝ) (ε : ℝ) :
    quad c (fun x => p x + ε * e x) =
      quad c p + 2 * ε * bil c p e + ε ^ 2 * quad c e := by
  have hterm : ∀ x y : V,
      c x y * (p x + ε * e x) * (p y + ε * e y) =
        c x y * p x * p y + ε * (c x y * p x * e y) +
          ε * (c x y * e x * p y) + ε ^ 2 * (c x y * e x * e y) := by
    intro x y; ring
  have hsplit :
      (∑ x, ∑ y, c x y * (p x + ε * e x) * (p y + ε * e y)) =
        (∑ x, ∑ y, c x y * p x * p y) +
          ε * (∑ x, ∑ y, c x y * p x * e y) +
            ε * (∑ x, ∑ y, c x y * e x * p y) +
              ε ^ 2 * (∑ x, ∑ y, c x y * e x * e y) := by
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcomm_raw : (∑ x, ∑ y, c x y * e x * p y) =
      (∑ x, ∑ y, c x y * p x * e y) := bil_comm hsymm e p
  unfold quad bil
  rw [hsplit, hcomm_raw]
  ring

/-- `lin` of the signed indicator `δv - δu`. -/
theorem lin_indicator_sub {u v : V} (a : V) :
    lin c (fun x => (if x = v then (1 : ℝ) else 0) - (if x = u then (1 : ℝ) else 0)) a =
      c a v - c a u := by
  unfold lin
  have h1 : ∀ w : V, c a w *
        ((if w = v then (1 : ℝ) else 0) - (if w = u then (1 : ℝ) else 0)) =
      (if w = v then c a v else 0) - (if w = u then c a u else 0) := by
    intro w
    by_cases hwv : w = v
    · rw [hwv]
      by_cases hvu : v = u
      · simp [hvu]
      · simp [hvu]
    · by_cases hwu : w = u
      · rw [hwu]
        have huv2 : u ≠ v := fun h => hwv (hwu.trans h)
        simp [huv2]
      · simp [hwv, hwu]
  simp_rw [h1, Finset.sum_sub_distrib]
  simp

/-- `bil p (δv - δu) = lin p v - lin p u` (for symmetric `c`). -/
theorem bil_indicator_sub (hsymm : ∀ a b, c a b = c b a) {u v : V}
    (huv : u ≠ v) (p : V → ℝ) :
    bil c p (fun x => (if x = v then (1 : ℝ) else 0) -
      (if x = u then (1 : ℝ) else 0)) = lin c p v - lin c p u := by
  unfold bil lin
  have hinner : ∀ x : V,
      (∑ y, c x y * p x *
        ((if y = v then (1 : ℝ) else 0) - (if y = u then (1 : ℝ) else 0))) =
        c x v * p x - c x u * p x := by
    intro x
    have hterm : ∀ y : V, c x y * p x *
          ((if y = v then (1 : ℝ) else 0) - (if y = u then (1 : ℝ) else 0)) =
        (if y = v then c x v * p x else 0) - (if y = u then c x u * p x else 0) := by
      intro y
      by_cases hyv : y = v
      · rw [hyv]
        simp [show ¬v = u from fun h => huv h.symm]
      · by_cases hyu : y = u
        · rw [hyu]; simp [huv]
        · simp [hyv, hyu]
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  simp_rw [hinner, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => by rw [hsymm x v]
  · exact Finset.sum_congr rfl fun x _ => by rw [hsymm x u]

/-- The signed indicator `δv - δu` is `quad`-isotropic when `c u v = 0`
and `c` vanishes on the diagonal: `quad c (δv - δu) = 0`. -/
theorem quad_indicator_sub (hsymm : ∀ a b, c a b = c b a)
    (hdiag : ∀ a, c a a = 0) {u v : V} (huv : u ≠ v) (hcuv : c u v = 0) :
    quad c (fun x => (if x = v then (1 : ℝ) else 0) -
      (if x = u then (1 : ℝ) else 0)) = 0 := by
  have h : quad c (fun x => (if x = v then (1 : ℝ) else 0) -
        (if x = u then (1 : ℝ) else 0)) =
      bil c (fun x => (if x = v then (1 : ℝ) else 0) -
        (if x = u then (1 : ℝ) else 0))
        (fun x => (if x = v then (1 : ℝ) else 0) -
          (if x = u then (1 : ℝ) else 0)) := rfl
  rw [h, bil_indicator_sub hsymm huv, lin_indicator_sub, lin_indicator_sub,
    hdiag v, hdiag u, hcuv,
    show c v u = 0 from by rw [hsymm v u]; exact hcuv]
  simp

/-- Endpoint mass transfer: move all mass at `u` to `v`. -/
def shiftMass (p : V → ℝ) (u v : V) : V → ℝ :=
  Function.update (Function.update p u 0) v (p u + p v)

omit [Fintype V] in
theorem shiftMass_apply_u {p : V → ℝ} {u v : V} (huv : u ≠ v) :
    shiftMass p u v u = 0 := by
  simp [shiftMass, Function.update_of_ne huv]

omit [Fintype V] in
theorem shiftMass_apply_v {p : V → ℝ} {u v : V} :
    shiftMass p u v v = p u + p v := by
  simp [shiftMass]

omit [Fintype V] in
theorem shiftMass_apply_ne {p : V → ℝ} {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    shiftMass p u v x = p x := by
  simp [shiftMass, Function.update_of_ne, hxu, hxv]

omit [Fintype V] in
theorem shiftMass_eq_add {p : V → ℝ} {u v : V} (huv : u ≠ v) :
    shiftMass p u v =
      fun x => p x + p u * ((if x = v then (1 : ℝ) else 0) -
        (if x = u then (1 : ℝ) else 0)) := by
  funext x
  by_cases hxv : x = v
  · subst hxv
    simp [shiftMass_apply_v, Ne.symm huv, add_comm]
  by_cases hxu : x = u
  · subst hxu
    simp [shiftMass_apply_u huv, huv]
  · simp [shiftMass_apply_ne hxu hxv, hxu, hxv]

omit [Fintype V] in
theorem shiftMass_nonneg {p : V → ℝ} (hp0 : ∀ x, 0 ≤ p x) (u v : V) :
    ∀ x, 0 ≤ shiftMass p u v x := by
  intro x
  by_cases hxv : x = v
  · subst hxv
    rw [shiftMass_apply_v]
    exact add_nonneg (hp0 u) (hp0 _)
  by_cases hxu : x = u
  · subst hxu
    simp [shiftMass_apply_u hxv]
  · rw [shiftMass_apply_ne hxu hxv]
    exact hp0 x

theorem sum_indicator_sub {u v : V} :
    (∑ x : V, ((if x = v then (1 : ℝ) else 0) - (if x = u then (1 : ℝ) else 0))) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp

theorem sum_shiftMass {p : V → ℝ} {u v : V} (huv : u ≠ v) :
    (∑ x, shiftMass p u v x) = ∑ x, p x := by
  rw [shiftMass_eq_add huv]
  simp_rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, sum_indicator_sub]
  simp

/-- Exact change of `quad` under endpoint transfer `u → v` (nonadjacent pair):
`quad (shift u→v) = quad p + 2 • p u • (lin p v - lin p u)`. -/
theorem quad_shiftMass (hsymm : ∀ a b, c a b = c b a)
    (hdiag : ∀ a, c a a = 0) {u v : V} (huv : u ≠ v) (hcuv : c u v = 0)
    (p : V → ℝ) :
    quad c (shiftMass p u v) =
      quad c p + 2 * p u * (lin c p v - lin c p u) := by
  rw [shiftMass_eq_add huv, quad_add_smul hsymm,
    bil_indicator_sub hsymm huv, quad_indicator_sub hsymm hdiag huv hcuv]
  ring

/-- Support of the shifted mass is contained in `supp p` erased at `u`
(using `p v ≠ 0`, so no new support point is created at `v`). -/
theorem supp_shiftMass_subset_erase {p : V → ℝ} {u v : V} (huv : u ≠ v)
    (hv : p v ≠ 0) :
    supp (shiftMass p u v) ⊆ (supp p).erase u := by
  intro x hx
  rw [mem_supp] at hx
  rw [Finset.mem_erase]
  constructor
  · intro hxu
    subst hxu
    rw [shiftMass_apply_u huv] at hx
    exact hx rfl
  · rw [mem_supp]
    by_cases hxv : x = v
    · subst hxv; exact hv
    by_cases hxu : x = u
    · subst hxu
      rw [shiftMass_apply_u huv] at hx
      exact absurd rfl hx
    · rwa [shiftMass_apply_ne hxu hxv] at hx

omit [DecidableEq V] in
theorem exists_ne_zero_of_sum_eq_one {p : V → ℝ} (hp1 : ∑ x, p x = 1) :
    ∃ x, p x ≠ 0 := by
  by_contra hc
  push Not at hc
  simp [hc] at hp1

/-- **Finite mass-transfer termination.** For every probability `p` there is a
probability `q` supported on a `c`-clique with `quad c p ≤ quad c q`.
Proof: strong induction on `|supp p|`; a nonadjacent support pair is shifted
at an endpoint (support shrinks, `quad` does not decrease by
`quad_shiftMass`), then the induction hypothesis applies. -/
theorem exists_clique_quad_ge (hsymm : ∀ a b, c a b = c b a)
    (hdiag : ∀ a, c a a = 0)
    (h01 : ∀ a b, a ≠ b → c a b = 0 ∨ c a b = 1) :
    ∀ (n : ℕ) (p : V → ℝ), (supp p).card = n → (∀ x, 0 ≤ p x) →
      (∑ x, p x = 1) → ∃ q : V → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
        quad c p ≤ quad c q ∧
          (∀ a b, q a ≠ 0 → q b ≠ 0 → a ≠ b → c a b = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro p hn hp0 hp1
    by_cases hcl : ∀ a b, p a ≠ 0 → p b ≠ 0 → a ≠ b → c a b = 1
    · exact ⟨p, hp0, hp1, le_rfl, hcl⟩
    push Not at hcl
    obtain ⟨u, v, hu, hv, huv, hc1⟩ := hcl
    have hc0 : c u v = 0 := (h01 u v huv).resolve_right hc1
    rcases le_total (lin c p u) (lin c p v) with hle | hle
    · have hlt : (supp (shiftMass p u v)).card < n := by
        rw [← hn]
        have hlecard := Finset.card_le_card (supp_shiftMass_subset_erase huv hv)
        rw [Finset.card_erase_of_mem (mem_supp.mpr hu)] at hlecard
        have hpos : 0 < (supp p).card :=
          Finset.card_pos.mpr ⟨u, mem_supp.mpr hu⟩
        omega
      obtain ⟨q, hq0, hq1, hqge, hqcl⟩ := IH _ hlt (shiftMass p u v) rfl
        (shiftMass_nonneg hp0 u v)
        (by rw [sum_shiftMass huv]; exact hp1)
      refine ⟨q, hq0, hq1, ?_, hqcl⟩
      refine le_trans ?_ hqge
      rw [quad_shiftMass hsymm hdiag huv hc0]
      have hnonneg : 0 ≤ 2 * p u * (lin c p v - lin c p u) :=
        mul_nonneg (mul_nonneg (by norm_num) (hp0 u)) (sub_nonneg.mpr hle)
      linarith
    · have hc0' : c v u = 0 := by rw [hsymm v u]; exact hc0
      have hlt : (supp (shiftMass p v u)).card < n := by
        rw [← hn]
        have hlecard := Finset.card_le_card
          (supp_shiftMass_subset_erase (Ne.symm huv) hu)
        rw [Finset.card_erase_of_mem (mem_supp.mpr hv)] at hlecard
        have hpos : 0 < (supp p).card :=
          Finset.card_pos.mpr ⟨v, mem_supp.mpr hv⟩
        omega
      obtain ⟨q, hq0, hq1, hqge, hqcl⟩ := IH _ hlt (shiftMass p v u) rfl
        (shiftMass_nonneg hp0 v u)
        (by rw [sum_shiftMass (Ne.symm huv)]; exact hp1)
      refine ⟨q, hq0, hq1, ?_, hqcl⟩
      refine le_trans ?_ hqge
      rw [quad_shiftMass hsymm hdiag (Ne.symm huv) hc0']
      have hnonneg : 0 ≤ 2 * p v * (lin c p u - lin c p v) :=
        mul_nonneg (mul_nonneg (by norm_num) (hp0 v)) (sub_nonneg.mpr hle)
      linarith

/-- On a clique-supported probability, `quad c p = 1 - ∑ p²`
(order terms are all present off the diagonal, absent on it). -/
theorem quad_eq_one_sub_sum_sq_of_clique_support
    (hdiag : ∀ a, c a a = 0) {p : V → ℝ} (hp1 : ∑ x, p x = 1)
    (hcl : ∀ a b, p a ≠ 0 → p b ≠ 0 → a ≠ b → c a b = 1) :
    quad c p = 1 - ∑ x, p x ^ 2 := by
  have hterm : ∀ x y : V, p x * p y =
      (if x = y then p x * p y else 0) + c x y * p x * p y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]; simp [hdiag]
    · by_cases hpx : p x = 0
      · simp [hxy, hpx]
      · by_cases hpy : p y = 0
        · simp [hxy, hpy]
        · have hc := hcl x y hpx hpy hxy
          simp [hxy, hc]
  have hsq : (∑ x, p x) ^ 2 = (∑ x, p x ^ 2) + quad c p := by
    calc (∑ x, p x) ^ 2 = ∑ x, ∑ y, p x * p y := by
          rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ x, ∑ y, ((if x = y then p x * p y else 0) + c x y * p x * p y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
      _ = (∑ x, p x ^ 2) + quad c p := by
          have h2 : ∀ x : V, (∑ y, ((if x = y then p x * p y else 0) +
                c x y * p x * p y)) =
              p x ^ 2 + (∑ y, c x y * p x * p y) := by
            intro x
            rw [Finset.sum_add_distrib]
            congr 1
            simp [pow_two]
          calc (∑ x, ∑ y, ((if x = y then p x * p y else 0) +
                c x y * p x * p y))
              = ∑ x, (p x ^ 2 + (∑ y, c x y * p x * p y)) :=
                Finset.sum_congr rfl fun x _ => h2 x
            _ = (∑ x, p x ^ 2) + (∑ x, ∑ y, c x y * p x * p y) :=
                Finset.sum_add_distrib
            _ = (∑ x, p x ^ 2) + quad c p := rfl
  rw [hp1] at hsq
  simp at hsq
  linarith

/-- Clique case bound: if every `c`-clique finset has card `≤ A` (`0 < A`),
a clique-supported probability has `quad ≤ 1 - 1/A`
(Cauchy--Schwarz `∑_{supp} p² ≥ 1/|supp| ≥ 1/A`). -/
theorem quad_le_of_clique_support (hdiag : ∀ a, c a a = 0) {A : ℕ}
    (_hApos : 0 < A)
    (hbound : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → c a b = 1) →
      S.card ≤ A)
    {p : V → ℝ} (hp1 : ∑ x, p x = 1)
    (hcl : ∀ a b, p a ≠ 0 → p b ≠ 0 → a ≠ b → c a b = 1) :
    quad c p ≤ 1 - 1 / (A : ℝ) := by
  obtain ⟨x0, hx0⟩ := exists_ne_zero_of_sum_eq_one hp1
  have hSle : (supp p).card ≤ A := hbound (supp p) (fun a ha b hb hab =>
    hcl a b (mem_supp.mp ha) (mem_supp.mp hb) hab)
  have hSpos : 0 < (supp p).card :=
    Finset.card_pos.mpr ⟨x0, mem_supp.mpr hx0⟩
  have hsumS : ∑ x ∈ supp p, p x = 1 := by
    have h : ∑ x ∈ supp p, p x = ∑ x, p x :=
      Finset.sum_subset (Finset.subset_univ _) (fun x _ hx =>
        not_ne_iff.mp (fun h => hx (mem_supp.mpr h)))
    rw [h]; exact hp1
  have hsumsqS : ∑ x ∈ supp p, p x ^ 2 = ∑ x, p x ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx0 : p x = 0 := not_ne_iff.mp (fun h => hx (mem_supp.mpr h))
    rw [hx0]; simp
  have hCS : (∑ x ∈ supp p, p x) ^ 2 ≤
      ((supp p).card : ℝ) * ∑ x ∈ supp p, p x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsumS, hsumsqS] at hCS
  simp at hCS
  have hcardposR : (0 : ℝ) < ((supp p).card : ℝ) := by exact_mod_cast hSpos
  have hge : 1 / ((supp p).card : ℝ) ≤ ∑ x, p x ^ 2 := by
    rw [div_le_iff₀ hcardposR]
    linarith [hCS]
  have hAle : 1 / (A : ℝ) ≤ 1 / ((supp p).card : ℝ) :=
    one_div_le_one_div_of_le hcardposR (by exact_mod_cast hSle)
  have hid := quad_eq_one_sub_sum_sq_of_clique_support hdiag hp1 hcl
  linarith

/-- **Ordered Motzkin--Straus bound.** For symmetric `c` with zero diagonal
and `c a b ∈ {0, 1}` off the diagonal, if every `c`-clique has card `≤ A`
(`0 < A`), every probability `p` satisfies `quad c p ≤ 1 - 1/A`. -/
theorem motzkin_straus_ordered (hsymm : ∀ a b, c a b = c b a)
    (hdiag : ∀ a, c a a = 0)
    (h01 : ∀ a b, a ≠ b → c a b = 0 ∨ c a b = 1) {A : ℕ} (hApos : 0 < A)
    (hbound : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → c a b = 1) →
      S.card ≤ A)
    {p : V → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    quad c p ≤ 1 - 1 / (A : ℝ) := by
  obtain ⟨q, _, hq1, hqge, hqcl⟩ :=
    exists_clique_quad_ge hsymm hdiag h01 (supp p).card p rfl hp0 hp1
  exact le_trans hqge (quad_le_of_clique_support hdiag hApos hbound hq1 hqcl)

end GenericMS

/-! ## Specialization to W1: midpoint graph on `↥X` -/

section W1Spec

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The doubled target `2Y = {y + y | y ∈ Y}` (CAPACITY.md midpoint convention). -/
def doubleFinset (Y : Finset G) : Finset G :=
  Y.image fun y => y + y

theorem mem_doubleFinset {Y : Finset G} {s : G} :
    s ∈ doubleFinset Y ↔ ∃ y ∈ Y, y + y = s := by
  simp [doubleFinset]

/-- Independent-set family for the sum graph with vertex finset `X` and
sum-target `T`: subsets `S ⊆ X` with `a + b ∉ T` for distinct `a b ∈ S`.
This generalizes the frozen `hostMaxOfHost200` family
(`Sub200Close.sumFreeFamilyOfHost200`, the case `T = X ⊆ ℤ`) to an
arbitrary target `T`. -/
noncomputable def targetIndepFamily (X T : Finset G) : Finset (Finset G) :=
  X.powerset.filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ T)

theorem mem_targetIndepFamily {X T S : Finset G} :
    S ∈ targetIndepFamily X T ↔
      S ⊆ X ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ T) := by
  simp [targetIndepFamily]

theorem image_card_targetIndepFamily_nonempty (X T : Finset G) :
    ((targetIndepFamily X T).image Finset.card).Nonempty := by
  refine ⟨0, ?_⟩
  exact Finset.mem_image.mpr ⟨∅, by simp [targetIndepFamily], rfl⟩

/-- Independence number `α` of the sum graph `G(X, T)`:
edges between distinct `a ≠ b` iff `a + b ∈ T`. -/
noncomputable def alphaTarget (X T : Finset G) : ℕ :=
  ((targetIndepFamily X T).image Finset.card).max'
    (image_card_targetIndepFamily_nonempty X T)

theorem card_le_alphaTarget {X T S : Finset G} (hsub : S ⊆ X)
    (hindep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ T) :
    S.card ≤ alphaTarget X T := by
  unfold alphaTarget
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨S, mem_targetIndepFamily.mpr ⟨hsub, hindep⟩, rfl⟩

/-- Independence number for the midpoint graph `G(X, Y)`:
edges iff `a + b ∈ 2Y`. -/
noncomputable def alphaMid (X Y : Finset G) : ℕ :=
  alphaTarget X (doubleFinset Y)

theorem card_le_alphaMid {X Y S : Finset G} (hsub : S ⊆ X)
    (hindep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ∉ doubleFinset Y) :
    S.card ≤ alphaMid X Y :=
  card_le_alphaTarget hsub hindep

/-- Nonnegative image-sum bound: `∑ s ∈ Y.image d, F s ≤ ∑ y ∈ Y, F (d y)`
(grouping by fibres; each fibre over the image is nonempty). -/
theorem sum_doubleFinset_le_sum_comp {Y : Finset G} {F : G → ℝ}
    (hF : ∀ s, 0 ≤ F s) :
    ∑ s ∈ doubleFinset Y, F s ≤ ∑ y ∈ Y, F (y + y) := by
  have hmaps : ∀ y ∈ Y, (fun z : G => z + z) y ∈ doubleFinset Y := by
    intro y hy
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  calc ∑ s ∈ doubleFinset Y, F s
      ≤ ∑ s ∈ doubleFinset Y,
          ∑ y ∈ Y.filter (fun y => y + y = s), F (y + y) := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨y0, hy0, hy0eq⟩ := Finset.mem_image.mp hs
        have hne : (Y.filter (fun y => y + y = s)).Nonempty :=
          ⟨y0, Finset.mem_filter.mpr ⟨hy0, hy0eq⟩⟩
        have hsum_eq : (∑ y ∈ Y.filter (fun y => y + y = s), F (y + y)) =
            ∑ _y ∈ Y.filter (fun y => y + y = s), F s :=
          Finset.sum_congr rfl (fun y hy => by
            rw [(Finset.mem_filter.mp hy).2])
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
        have hcard1 : (1 : ℝ) ≤ ((Y.filter (fun y => y + y = s)).card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr hne
        exact le_mul_of_one_le_left (hF s) hcard1
    _ = ∑ y ∈ Y, F (y + y) :=
        Finset.sum_fiberwise_of_maps_to hmaps _

/-- Complementary adjacency (for target `T`): distinct `x y : ↥X` with
`x + y ∉ T`.  Cliques for this relation are independent sets of the
sum graph.  With `T := doubleFinset Y` this is CAPACITY.md's graph `H`;
its adjacency predicate is the negation of the frozen
`Edge442 T X X x y` (`Sub445G2k`, definitionally `x.val + y.val ∈ T`). -/
def adjH {X : Finset G} (T : Finset G) (x y : ↥X) : ℝ :=
  if x ≠ y ∧ (x : G) + (y : G) ∉ T then 1 else 0

/-- Sum-graph adjacency (for target `T`): distinct `x y : ↥X` with
`x + y ∈ T` (the `Edge442 T X X` predicate). -/
def adjG {X : Finset G} (T : Finset G) (x y : ↥X) : ℝ :=
  if x ≠ y ∧ (x : G) + (y : G) ∈ T then 1 else 0

theorem adjH_symm {X : Finset G} (T : Finset G) :
    ∀ a b : ↥X, adjH T a b = adjH T b a := by
  intro a b
  by_cases hab : a = b
  · subst hab; simp [adjH]
  · by_cases hsum : (a : G) + (b : G) ∈ T
    · have hsum2 : (b : G) + (a : G) ∈ T := by rwa [add_comm]
      simp [adjH, hab, Ne.symm hab, hsum, hsum2]
    · have hsum2 : (b : G) + (a : G) ∉ T := by rwa [add_comm]
      simp [adjH, hab, Ne.symm hab, hsum, hsum2]

theorem adjG_symm {X : Finset G} (T : Finset G) :
    ∀ a b : ↥X, adjG T a b = adjG T b a := by
  intro a b
  by_cases hab : a = b
  · subst hab; simp [adjG]
  · by_cases hsum : (a : G) + (b : G) ∈ T
    · have hsum2 : (b : G) + (a : G) ∈ T := by rwa [add_comm]
      simp [adjG, hab, Ne.symm hab, hsum, hsum2]
    · have hsum2 : (b : G) + (a : G) ∉ T := by rwa [add_comm]
      simp [adjG, hab, Ne.symm hab, hsum, hsum2]

theorem adjH_diag {X : Finset G} (T : Finset G) :
    ∀ a : ↥X, adjH T a a = 0 := by
  intro a; simp [adjH]

theorem adjH01 {X : Finset G} (T : Finset G) :
    ∀ a b : ↥X, a ≠ b → adjH T a b = 0 ∨ adjH T a b = 1 := by
  intro a b _
  unfold adjH
  split_ifs <;> simp

/-- An `adjH`-clique finset in `↥X` has card `≤ alphaTarget X T`
(image under `Subtype.val` is an independent set). -/
theorem card_le_of_adjH_clique {X T : Finset G} {A : ℕ}
    (hα : alphaTarget X T ≤ A) {S : Finset ↥X}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adjH T a b = 1) : S.card ≤ A := by
  have hcard : (S.image Subtype.val).card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  have hle : (S.image Subtype.val).card ≤ alphaTarget X T := by
    apply card_le_alphaTarget
    · intro a ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
      exact b.2
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      have huv : u ≠ v := fun h => hab (by rw [h])
      have hc := hS u hu v hv huv
      intro hmem
      have hc0 : adjH T u v = 0 := by simp [adjH, huv, hmem]
      rw [hc0] at hc
      exact one_ne_zero hc.symm
  rw [hcard] at hle
  exact le_trans hle hα

/-- Ordered convolution at `s`: `(p * p) s` over `↥X × ↥X`. -/
def convAt {X : Finset G} (p : ↥X → ℝ) (s : G) : ℝ :=
  ∑ x : ↥X, ∑ y : ↥X, if (x : G) + (y : G) = s then p x * p y else 0

theorem convAt_nonneg {X : Finset G} {p : ↥X → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (s : G) : 0 ≤ convAt p s := by
  unfold convAt
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split_ifs
  · exact mul_nonneg (hp0 x) (hp0 y)
  · exact le_refl 0

/-- Assembly identity (CAPACITY.md (1), ordered form):
`∑ p² + quad(adjG) + quad(adjH) = 1`. -/
theorem sum_sq_add_quad_adjG_add_quad_adjH {X T : Finset G} {p : ↥X → ℝ}
    (hp1 : ∑ x, p x = 1) :
    (∑ x, p x ^ 2) + quad (adjG T) p + quad (adjH T) p = 1 := by
  have hterm : ∀ x y : ↥X, p x * p y =
      ((if x = y then p x * p y else 0) + adjG T x y * p x * p y) +
        adjH T x y * p x * p y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]; simp [adjG, adjH]
    · by_cases hsum : (x : G) + (y : G) ∈ T <;>
        simp [adjG, adjH, hxy, hsum]
  have hsq : (∑ x, p x) ^ 2 =
      (∑ x, p x ^ 2) + quad (adjG T) p + quad (adjH T) p := by
    calc (∑ x, p x) ^ 2 = ∑ x, ∑ y, p x * p y := by
          rw [pow_two, Finset.sum_mul_sum]
      _ = ∑ x, ∑ y, (((if x = y then p x * p y else 0) +
            adjG T x y * p x * p y) + adjH T x y * p x * p y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
      _ = (∑ x, p x ^ 2) + quad (adjG T) p + quad (adjH T) p := by
          have h2 : ∀ x : ↥X, (∑ y, (((if x = y then p x * p y else 0) +
                adjG T x y * p x * p y) + adjH T x y * p x * p y)) =
              p x ^ 2 + (∑ y, adjG T x y * p x * p y) +
                (∑ y, adjH T x y * p x * p y) := by
            intro x
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            congr 1
            congr 1
            simp [pow_two]
          calc (∑ x, ∑ y, (((if x = y then p x * p y else 0) +
                adjG T x y * p x * p y) + adjH T x y * p x * p y))
              = ∑ x, (p x ^ 2 + (∑ y, adjG T x y * p x * p y) +
                  (∑ y, adjH T x y * p x * p y)) :=
                Finset.sum_congr rfl fun x _ => h2 x
            _ = ((∑ x, p x ^ 2) + (∑ x, ∑ y, adjG T x y * p x * p y)) +
                  (∑ x, ∑ y, adjH T x y * p x * p y) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ = (∑ x, p x ^ 2) + quad (adjG T) p + quad (adjH T) p := rfl
  rw [hp1] at hsq
  simp only [one_pow] at hsq
  linarith [hsq.symm]

/-- The `adjG` ordered sum is at most the target convolution sum
(each ordered pair with sum in `T` contributes to exactly that `s`;
diagonal terms in the convolution sum are dropped as nonnegative). -/
theorem quad_adjG_le_sum_conv_target {X T : Finset G} {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) :
    quad (adjG T) p ≤ ∑ s ∈ T, convAt p s := by
  have hexpand : (∑ s ∈ T, convAt p s) =
      ∑ x : ↥X, ∑ y : ↥X, if (x : G) + (y : G) ∈ T then p x * p y else 0 := by
    calc (∑ s ∈ T, convAt p s)
        = ∑ s ∈ T, ∑ x : ↥X, ∑ y : ↥X,
            if (x : G) + (y : G) = s then p x * p y else 0 := rfl
      _ = ∑ x : ↥X, ∑ s ∈ T, ∑ y : ↥X,
            if (x : G) + (y : G) = s then p x * p y else 0 := Finset.sum_comm
      _ = ∑ x : ↥X, ∑ y : ↥X, ∑ s ∈ T,
            if (x : G) + (y : G) = s then p x * p y else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ↥X, ∑ y : ↥X,
            if (x : G) + (y : G) ∈ T then p x * p y else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          have heq : ∀ s : G,
              (if (x : G) + (y : G) = s then p x * p y else 0) =
                (if s = (x : G) + (y : G) then p x * p y else 0) := by
            intro s
            by_cases h : (x : G) + (y : G) = s
            · have h2 : s = (x : G) + (y : G) := h.symm
              rw [ite_eq_left h, ite_eq_left h2]
            · have h2 : ¬s = (x : G) + (y : G) := fun hh => h hh.symm
              rw [ite_eq_right h, ite_eq_right h2]
          simp_rw [heq]
          simp
  rw [hexpand]
  unfold quad
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  by_cases hxy : x = y
  · have hc0 : adjG T x y = 0 := by simp [adjG, hxy]
    rw [hc0]
    split_ifs
    · simp [mul_nonneg (hp0 x) (hp0 y)]
    · simp
  · by_cases hsum : (x : G) + (y : G) ∈ T
    · have hc1 : adjG T x y = 1 := by simp [adjG, hxy, hsum]
      simp [hc1, hsum]
    · have hc0 : adjG T x y = 0 := by simp [adjG, hxy, hsum]
      simp [hc0, hsum]

/-- **W1, sum-target form** (the `Edge442 T X X` graph): if
`α(G(X,T)) ≤ A` then every probability `p` on `X` satisfies
`∑ p² + ∑ s ∈ T, (p*p) s ≥ 1/A`. -/
theorem w1_bound_target {X T : Finset G} {A : ℕ} (_hApos : 0 < A)
    (hα : alphaTarget X T ≤ A) {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    1 / (A : ℝ) ≤ (∑ x, p x ^ 2) + ∑ s ∈ T, convAt p s := by
  have hMS : quad (adjH T) p ≤ 1 - 1 / (A : ℝ) :=
    motzkin_straus_ordered (adjH_symm T) (adjH_diag T) (adjH01 T) _hApos
      (fun S hS => card_le_of_adjH_clique hα hS) hp0 hp1
  have heq := sum_sq_add_quad_adjG_add_quad_adjH (T := T) hp1
  have hG := quad_adjG_le_sum_conv_target (T := T) hp0
  linarith

/-- **W1, midpoint form (CAPACITY.md §1).** If `α(G(X,Y)) ≤ A`
(midpoint graph: distinct `x x'` adjacent iff `x + x' ∈ 2Y`), then every
probability `p` on `X` satisfies
`∑ p² + ∑ y ∈ Y, (p*p) (y + y) ≥ 1/A`. -/
theorem w1_bound {X Y : Finset G} {A : ℕ} (hApos : 0 < A)
    (hα : alphaMid X Y ≤ A) {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    1 / (A : ℝ) ≤ (∑ x, p x ^ 2) + ∑ y ∈ Y, convAt p (y + y) := by
  have htarget := w1_bound_target (T := doubleFinset Y) hApos hα hp0 hp1
  have himage : (∑ s ∈ doubleFinset Y, convAt p s) ≤
      ∑ y ∈ Y, convAt p (y + y) :=
    sum_doubleFinset_le_sum_comp (fun s => convAt_nonneg hp0 s)
  linarith

/-- W1 with a real bound `Ar ≥ α(G(X,Y))`, `Ar > 0` (via `A := α`). -/
theorem w1_bound_of_alpha_le_real {X Y : Finset G} {Ar : ℝ}
    (hα : (alphaMid X Y : ℝ) ≤ Ar) {p : ↥X → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    1 / Ar ≤ (∑ x, p x ^ 2) + ∑ y ∈ Y, convAt p (y + y) := by
  obtain ⟨x, hx⟩ := exists_ne_zero_of_sum_eq_one hp1
  have hαpos : 0 < alphaMid X Y := by
    have hle := card_le_alphaMid (X := X) (Y := Y) (S := {x.1})
      (Finset.singleton_subset_iff.mpr x.2) (by
        intro a ha b hb hab
        exfalso
        apply hab
        rw [Finset.mem_singleton] at ha hb
        rw [ha, hb])
    rw [Finset.card_singleton] at hle
    omega
  have hmain := w1_bound hαpos le_rfl hp0 hp1
  have hleReal : 1 / Ar ≤ 1 / (alphaMid X Y : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hαpos) hα
  linarith

end W1Spec

end Erdos787Analytic.W1Formalize
