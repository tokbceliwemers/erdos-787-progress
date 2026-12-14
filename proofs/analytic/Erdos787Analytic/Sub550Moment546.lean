import Erdos787Analytic.Sub546Variance
import Erdos787Analytic.Sub540Moment2
import Erdos787Analytic.Sub545Dom
import Erdos787Analytic.Sub436Prefix435
import Erdos787Analytic.Sub270Km44

/-!
# Sub546Moment (scratch) — MomentKM492avg via θ/prefix: ratio form refuted,
# additive prefix form proved sufficient, ∀p′ form = pointwise

Scratch only: `C:\Temp\opencode\sub546Moment.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub550Moment546`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub546Moment.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Setup read in-tree

* Sub536 `gram492`/`MomentKM492` (pointwise) / `MomentKM492avg`
  (∀p′ averaged, Sub536Moment:144–148), `mom489_of_MomentKM492avg`.
* Sub545 `sameCentre_dom494` consumes `MomentKM492avg` **only** through
  `grid_le_of_avg494` (Sub545Dom:432–439) at the two instances
  `(r,s) = (2, (9216k²)(p+1))`, `(2k, kp)`; its header (Sub545Dom:79–86)
  already flags that the literal ∀p′ form implies the pointwise bound.
* Sub436 `high_prefix`/`grid_to_set`: Grid `> (1+L)^R` ⇒ a prefix with
  `B·common ≥ 1` and ratio moment `𝔼_x(common(cons)/common)^s > L`.
  Its proof induction actually uses the *additive* step
  `𝔼_x common(cons)^s ≤ 1 + L·common^s` (Sub436Prefix435:77–87).
* Sub540 `diagLB_le493`, `avg_rowMean_eq_disc493`,
  `not_momentKM492avg_of_disc_gt493`; Sub536
  `not_momentKM492_of_small_gamma0`; Sub546 `sum_univ494`,
  `paley23_countermodel494`; Sub270 `knormPow259`/`starDens259`.

## Verdict

**(B) for the ratio-form θ/prefix route and for the literal ∀p′ interface;
(A) conditional on the additive prefix interface.**

1. §1 (`momentKM492_of_avg495`, `momentKM492avg_iff_momentKM492495`):
   on the finite tuple space, `MomentKM492avg` (∀p′) ⟺ pointwise
   `MomentKM492` (max tuple + `pow_unbounded_of_one_lt`).  Hence the
   ∀p′ interface is false under Row489 + `γ0(1+εeq) < 1-1/(9216k²)`
   (Sub536 obstruction, transferred in `not_avg_of_row495`), and the
   correct target is the two-exponent `MomentSpec495` of §4.
2. §2 (`prefix_grid_le495`): the additive prefix step alone gives
   `𝔼_xs common_R^s ≤ (1+L)^R` (Sub436 small-prefix + uniform-split
   induction, extracted as a standalone theorem);
   `prefix_step_of_small495` / `prefix_step_of_ratio495` /
   `prefix_grid_le_of_ratio495` discharge it in the two Sub436 cases.
3. §3 (`ratio_prefix_countermodel_univ495`): the *ratio* form
   `𝔼_x(common(cons)/common)^s ≤ L` (Sub436's bad-prefix negation,
   `L<1`) is **false** already for `X0 = univ ⊆ ZMod 3`, `γ0=1`:
   Gram ≡ 1, ratio moment ≡ 1, while `knormPow259 (starDens univ) K = 1`
   for every `K` (θ = 0 terminal knorm) and the additive step and the
   moment bound both hold.  So no θ/knorm hypothesis on `starDens`
   implies the ratio form; the additive form is the correct interface.
4. §4 (`momentSpec_of_prefixAdd495`, `mom489_of_momentSpec495`,
   `grid_bounds_of_momentSpec495`): `PrefixAdd495` (additive step at
   `r < 2`, `r < 2k` for `s = (9216k²)(p+1)`, `kp`) ⇒ `MomentSpec495`
   (using `(1+εeq)^m ≤ (1+εeq)^{p'}` for `m ≤ p'`) ⇒ `Mom489` (Sub536
   numeric budget) and the two Sub545 grid bounds.
5. §5 (`disc_pow_le_of_prefixAdd495`): `PrefixAdd495` at `r=0` forces
   `disc^{(9216k²)(p+1)} ≤ 1+εeq` and `disc^{kp} ≤ 1+εeq`
   (`disc = 𝔼 rowMean`, Sub540 Jensen) — a proved necessary condition;
   the `r=0` additive step itself is exactly
   `𝔼_x rowMean(x)^s ≤ 1+εeq`.
6. §6 (`rowMoment_le_knorm495`, `thetaRow_of_rowMoment495`,
   `thetaRow_paley_countermodel495`): passing through the
   G-normalised knorm of the row-convolution `rowMeanZ491` loses the
   factor `N/|X0|`: `𝔼_{X0} rowMean^s ≤ (N/|X0|)·knormPow_G(rowMeanZ)^s`.
   Paley23 (`B0=G`, `γ0=11/23`) has `𝔼_{X0} rowMean^s = (115/121)^s ≤ 1`
   but `knormPow_G ≥ 1 > (11/23)·1`, refuting the G-knorm
   `ThetaRow495` bound at level 1.  A usable θ must be
   `X0`-normalised (the rowMean moment over `X0` itself), and for
   `s = kp ≫ 2` no in-tree star-knorm bound gives it (Fourier
   diagonalisation in tree is `L²`-over-`G` only, Sub546 §2–§3, with
   the `α_B/γ0` Θ(1) loss of `outspan_le494`).

## Remaining exact interface

`PrefixAdd495 X0 (W0of X0) γ0 εeq p` at the produced good shift:
for every prefix `xs` of length `r < 2` (resp. `r < 2k`),
`𝔼_x Gram(cons x xs)^s ≤ 1 + εeq·Gram(xs)^s` at
`s = (9216k²)(p+1)` (resp. `kp`) — box-row equidistribution at the
Mom489 exponents.  §5 is its `r=0` necessary shadow.  Nothing in-tree
(Sub505/Sub508/Sub511 Fourier data, Sub546 DiscClose/CovBound) is
proved to give it; Sub546's interval countermodel kills the
Fourier-only route to the variance budget, and §3/§6 here kill the
ratio-form and G-knorm forms of the prefix route.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub536Moment
open Erdos787Analytic.Sub540Moment2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub270Km44
open Erdos787Analytic.Sub485Prodcond
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub446Cor

namespace Erdos787Analytic.Sub550Moment546

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Gram = Sub436 common; empty and one-element tuples -/

/-- Sub436 `common` at the `f0` kernel is Sub536 `gram492` (definitional). -/
theorem common_eq_gram495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ} {r : ℕ}
    (xs : Fin r → ↥X0) :
    Sub436Prefix435.common (f0kernel489 X0 W0 γ0) xs =
      gram492 X0 W0 γ0 xs := rfl

/-- Gram of the empty tuple is `1`. -/
theorem gram492_empty495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (xs : Fin 0 → ↥X0) :
    gram492 X0 W0 γ0 xs = 1 := by
  obtain ⟨x0, hx0⟩ := hX0
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  rw [← common_eq_gram495 xs]
  simpa [Sub436Prefix435.common, weightedExpect] using
    (uniformWeight_sum_eq_one (Ω := ↥X0))

/-- Gram of a one-element tuple is the row mean (cast form). -/
theorem gram492_one495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (x : ↥X0) :
    gram492 X0 W0 γ0 (fun _ : Fin 1 => x) =
      rowMeanZ491 X0 W0 γ0 (x : ZMod N) := by
  calc gram492 X0 W0 γ0 (fun _ : Fin 1 => x)
      = weightedExpect uniformWeight (f0kernel489 X0 W0 γ0 x) := by
        unfold gram492
        congr 1
        funext y
        simp
    _ = rowMeanZ491 X0 W0 γ0 (x : ZMod N) := by
        rw [weightedExpect_f0kernel489 hX0 x]
        rfl

/-- Gram of `cons x (empty)` is the row mean. -/
theorem gram492_cons_empty495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (x : ↥X0) (xs0 : Fin 0 → ↥X0) :
    gram492 X0 W0 γ0 (Fin.cons (α := fun _ => ↥X0) x xs0) =
      rowMeanZ491 X0 W0 γ0 (x : ZMod N) := by
  have heq : Fin.cons (α := fun _ => ↥X0) x xs0 = (fun _ : Fin 1 => x) := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp
  rw [heq]
  exact gram492_one495 hX0 x

/-! ## §1. The literal ∀p′ interface is the pointwise bound (finite max) -/

/-- **∀p′ ⇒ pointwise, by the max tuple**: if
`𝔼_xs Gram(xs)^{p'} ≤ (1+εeq)^{p'}` for every `p'`, then every Gram
value is `≤ 1+εeq` (the max tuple has weight `|X0|^{-m} > 0`). -/
theorem momentKM492_of_avg495 {k N : ℕ} {X0 W0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq)
    (hAvg : MomentKM492avg (k := k) X0 W0 γ0 εeq) :
    MomentKM492 (k := k) X0 W0 γ0 εeq := by
  classical
  intro m hm xs
  have hX0ne := hX0
  obtain ⟨x0, hx0⟩ := hX0ne
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  obtain ⟨xsStar, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ys : Fin m → ↥X0 => gram492 X0 W0 γ0 ys)
    ⟨fun _ => ⟨x0, hx0⟩, Finset.mem_univ _⟩
  by_contra hgt
  push_neg at hgt
  set M : ℝ := gram492 X0 W0 γ0 xsStar with hMdef
  have hMgt : 1 + εeq < M :=
    lt_of_lt_of_le hgt (hmax xs (Finset.mem_univ xs))
  have h1εpos : (0 : ℝ) < 1 + εeq := by linarith
  have hCpos : (0 : ℝ) < (X0.card : ℝ) ^ m := by
    have hcpos : (0 : ℝ) < (X0.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hX0
    positivity
  set R : ℝ := M / (1 + εeq) with hRdef
  have hR1 : (1 : ℝ) < R := by
    rw [hRdef, lt_div_iff₀ h1εpos]
    linarith [hMgt]
  obtain ⟨p', hp'⟩ := pow_unbounded_of_one_lt ((X0.card : ℝ) ^ m) hR1
  have hAvg' := hAvg m hm p'
  have hcardtup : Fintype.card (Fin m → ↥X0) = X0.card ^ m := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_fin]
  have hw : uniformWeight xsStar = 1 / ((X0.card : ℝ) ^ m) := by
    unfold uniformWeight
    rw [hcardtup]
    push_cast
    ring
  have hterm : uniformWeight xsStar * M ^ p' ≤
      weightedExpect uniformWeight
        (fun ys : Fin m → ↥X0 => (gram492 X0 W0 γ0 ys) ^ p') := by
    unfold weightedExpect
    exact Finset.single_le_sum
      (fun ys _ => mul_nonneg (uniformWeight_nonneg ys)
        (pow_nonneg (gram492_nonneg hγ0 ys) p')) (Finset.mem_univ xsStar)
  rw [hw] at hterm
  have hgt2 : (1 + εeq) ^ p' < M ^ p' / ((X0.card : ℝ) ^ m) := by
    rw [lt_div_iff₀ hCpos]
    have hRp : ((X0.card : ℝ) ^ m) * (1 + εeq) ^ p' < M ^ p' := by
      rw [hRdef, div_pow] at hp'
      exact (lt_div_iff₀ (pow_pos h1εpos p')).mp hp'
    calc (1 + εeq) ^ p' * ((X0.card : ℝ) ^ m)
        = ((X0.card : ℝ) ^ m) * (1 + εeq) ^ p' := by ring
      _ < M ^ p' := hRp
  have hle : M ^ p' / ((X0.card : ℝ) ^ m) ≤ (1 + εeq) ^ p' := by
    have e : M ^ p' / ((X0.card : ℝ) ^ m) =
        (1 / ((X0.card : ℝ) ^ m)) * M ^ p' := by ring
    rw [e]
    exact le_trans hterm hAvg'
  linarith [hgt2, hle]

/-- **∀p′ ⟺ pointwise** for `MomentKM492avg` (Sub536 converse). -/
theorem momentKM492avg_iff_momentKM492495 {k N : ℕ}
    {X0 W0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq) :
    MomentKM492avg (k := k) X0 W0 γ0 εeq ↔
      MomentKM492 (k := k) X0 W0 γ0 εeq :=
  ⟨momentKM492_of_avg495 hX0 hγ0 hε0,
    momentKM492avg_of_momentKM492 hX0 hγ0 hε0⟩

/-- Transfer of Sub536's small-γ₀ pointwise obstruction to the ∀p′ form. -/
theorem not_avg_of_row495 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq)
    (hRow : Row489 k X0 (W0of X0) γ0)
    (hgap : γ0 * (1 + εeq) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) :
    ¬ MomentKM492avg (k := k) X0 (W0of X0) γ0 εeq := by
  intro hAvg
  exact not_momentKM492_of_small_gamma0 hNodd hX0 hγ0 hRow hgap
    ((momentKM492avg_iff_momentKM492495 hX0 hγ0 hε0).mp hAvg)

/-! ## §2. Additive prefix induction (abstract kernel) -/

/-- Common neighbourhoods are nonnegative for a nonnegative kernel. -/
theorem common_nonneg495 {X Y : Type*} [Fintype X] [Fintype Y]
    {F : X → Y → ℝ} (hF : ∀ x y, 0 ≤ F x y) {r : ℕ} (xs : Fin r → X) :
    0 ≤ Sub436Prefix435.common F xs := by
  unfold Sub436Prefix435.common weightedExpect
  exact Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg y)
    (Finset.prod_nonneg fun i _ => hF _ _)

/-- **Additive prefix ⇒ grid bound** (Sub436 induction, standalone):
if every step `r < R` satisfies
`𝔼_x common(cons x xs)^s ≤ 1 + L·common(xs)^s`, then
`𝔼_xs common_R(xs)^s ≤ (1+L)^R`. -/
theorem prefix_grid_le495 {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {L : ℝ} (hL : 0 ≤ L) (F : X → Y → ℝ) (s R : ℕ)
    (hprefix : ∀ r, r < R → ∀ xs : Fin r → X,
      weightedExpect uniformWeight (fun x : X =>
        (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s) ≤
        1 + L * (Sub436Prefix435.common F xs) ^ s) :
    weightedExpect uniformWeight
        (fun xs : Fin R → X => (Sub436Prefix435.common F xs) ^ s) ≤
      (1 + L) ^ R := by
  have key : ∀ R : ℕ,
      (∀ r, r < R → ∀ xs : Fin r → X,
        weightedExpect uniformWeight (fun x : X =>
          (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s) ≤
          1 + L * (Sub436Prefix435.common F xs) ^ s) →
      weightedExpect uniformWeight
          (fun xs : Fin R → X => (Sub436Prefix435.common F xs) ^ s) ≤
        (1 + L) ^ R := by
    intro R
    induction R with
    | zero =>
      intro _
      have hc : ∀ xs : Fin 0 → X, Sub436Prefix435.common F xs = 1 :=
        fun xs => by
          simpa [Sub436Prefix435.common, weightedExpect] using
            (uniformWeight_sum_eq_one (Ω := Y))
      have h1 : weightedExpect uniformWeight
          (fun xs : Fin 0 → X => (Sub436Prefix435.common F xs) ^ s) = 1 := by
        simp only [hc, one_pow]
        exact weightedExpect_const _ uniformWeight_sum_eq_one 1
      rw [h1]
      simp
    | succ r ih =>
      intro hprefix
      have ih' := ih (fun r' hr' xs => hprefix r' (Nat.lt_succ_of_lt hr') xs)
      have hstep := hprefix r (Nat.lt_succ_self r)
      calc weightedExpect uniformWeight
            (fun xs : Fin (r + 1) → X => (Sub436Prefix435.common F xs) ^ s)
          = weightedExpect uniformWeight (fun xs : Fin r → X =>
              weightedExpect uniformWeight (fun x : X =>
                (Sub436Prefix435.common F
                  (Fin.cons (α := fun _ => X) x xs)) ^ s)) :=
            Sub436Prefix435.uniform_split _
        _ ≤ weightedExpect uniformWeight (fun xs : Fin r → X =>
              1 + L * (Sub436Prefix435.common F xs) ^ s) := by
            unfold weightedExpect
            exact Finset.sum_le_sum fun xs _ =>
              mul_le_mul_of_nonneg_left (hstep xs) (uniformWeight_nonneg xs)
        _ = 1 + L * weightedExpect uniformWeight
              (fun xs : Fin r → X => (Sub436Prefix435.common F xs) ^ s) := by
            rw [weightedExpect_add,
              weightedExpect_const _ uniformWeight_sum_eq_one,
              weightedExpect_mul_left_const]
        _ ≤ 1 + L * (1 + L) ^ r := by
            have hih := mul_le_mul_of_nonneg_left ih' hL
            linarith
        _ ≤ (1 + L) ^ (r + 1) := by
            have hp : (1 : ℝ) ≤ (1 + L) ^ r := one_le_pow₀ (by linarith)
            rw [pow_succ']
            linarith
  exact key R hprefix

/-- Small-prefix case of the additive step (Sub436 `small_prefix`). -/
theorem prefix_step_of_small495 {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X]
    {B L : ℝ} (hL : 0 ≤ L) {F : X → Y → ℝ}
    (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ B) {s r : ℕ} (xs : Fin r → X)
    (ht : B * Sub436Prefix435.common F xs < 1) :
    weightedExpect uniformWeight (fun x : X =>
      (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s) ≤
      1 + L * (Sub436Prefix435.common F xs) ^ s :=
  le_trans (Sub436Prefix435.small_prefix F hF xs ht s)
    (le_add_of_nonneg_right (mul_nonneg hL
      (pow_nonneg (common_nonneg495 (fun x y => (hF x y).1) xs) s)))

/-- Ratio case of the additive step: ratio moment `≤ L` (Sub436's
negated bad-prefix conclusion) gives the additive step. -/
theorem prefix_step_of_ratio495 {X Y : Type*} [Fintype X] [Fintype Y]
    {L : ℝ} (hL : 0 ≤ L) {F : X → Y → ℝ} {s r : ℕ} (xs : Fin r → X)
    (hc : 0 < Sub436Prefix435.common F xs)
    (hratio : weightedExpect uniformWeight (fun x : X =>
      ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
        (Sub436Prefix435.common F xs)) ^ s) ≤ L) :
    weightedExpect uniformWeight (fun x : X =>
      (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s) ≤
      1 + L * (Sub436Prefix435.common F xs) ^ s := by
  classical
  have hfactor : ∀ x : X,
      (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s =
        (Sub436Prefix435.common F xs) ^ s *
          ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
            (Sub436Prefix435.common F xs)) ^ s := by
    intro x
    have e : Sub436Prefix435.common F xs *
        ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
          (Sub436Prefix435.common F xs)) =
        Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs) := by
      field_simp [hc.ne']
    calc (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s
        = ((Sub436Prefix435.common F xs) *
            ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
              (Sub436Prefix435.common F xs))) ^ s := by rw [e]
      _ = (Sub436Prefix435.common F xs) ^ s *
            ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
              (Sub436Prefix435.common F xs)) ^ s := mul_pow _ _ _
  have heq : weightedExpect uniformWeight (fun x : X =>
        (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s) =
      (Sub436Prefix435.common F xs) ^ s *
        weightedExpect uniformWeight (fun x : X =>
          ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
            (Sub436Prefix435.common F xs)) ^ s) := by
    calc weightedExpect uniformWeight (fun x : X =>
          (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s)
        = weightedExpect uniformWeight (fun x : X =>
            (Sub436Prefix435.common F xs) ^ s *
              ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
                (Sub436Prefix435.common F xs)) ^ s) := by
          congr 1
          funext x
          exact hfactor x
      _ = (Sub436Prefix435.common F xs) ^ s *
            weightedExpect uniformWeight (fun x : X =>
              ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
                (Sub436Prefix435.common F xs)) ^ s) :=
          weightedExpect_mul_left_const _ _ _
  calc weightedExpect uniformWeight (fun x : X =>
        (Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) ^ s)
      = (Sub436Prefix435.common F xs) ^ s *
          weightedExpect uniformWeight (fun x : X =>
            ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
              (Sub436Prefix435.common F xs)) ^ s) := heq
    _ ≤ (Sub436Prefix435.common F xs) ^ s * L :=
        mul_le_mul_of_nonneg_left hratio (pow_nonneg hc.le s)
    _ ≤ 1 + L * (Sub436Prefix435.common F xs) ^ s := by
        have e2 : (Sub436Prefix435.common F xs) ^ s * L =
            L * (Sub436Prefix435.common F xs) ^ s := by ring
        rw [e2]
        exact le_add_of_nonneg_left zero_le_one

/-- Grid bound from the Sub436 case dichotomy at every prefix. -/
theorem prefix_grid_le_of_ratio495 {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {B L : ℝ} (_hB : 0 < B) (hL : 0 ≤ L) {F : X → Y → ℝ}
    (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ B) (s R : ℕ)
    (hcase : ∀ r, r < R → ∀ xs : Fin r → X,
      B * Sub436Prefix435.common F xs < 1 ∨
        (0 < Sub436Prefix435.common F xs ∧
          weightedExpect uniformWeight (fun x : X =>
            ((Sub436Prefix435.common F (Fin.cons (α := fun _ => X) x xs)) /
              (Sub436Prefix435.common F xs)) ^ s) ≤ L)) :
    weightedExpect uniformWeight
        (fun xs : Fin R → X => (Sub436Prefix435.common F xs) ^ s) ≤
      (1 + L) ^ R := by
  refine prefix_grid_le495 hL F s R (fun r hr xs => ?_)
  rcases hcase r hr xs with hsmall | ⟨hcpos, hratio⟩
  · exact prefix_step_of_small495 hL hF xs hsmall
  · exact prefix_step_of_ratio495 hL xs hcpos hratio

/-! ## §3. Countermodel to the ratio form: `X0 = univ ⊆ ZMod 3`, θ = 0 knorm -/

/-- Doubles of the whole of `ZMod 3` are the whole group. -/
theorem W0of_univ3_495 :
    W0of (Finset.univ : Finset (ZMod 3)) = Finset.univ := by
  classical
  ext w
  simp only [W0of, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  refine ⟨2 * w, ?_⟩
  show (2 * w) + (2 * w) = w
  have h4 : (4 : ZMod 3) = 1 := by decide
  calc (2 * w) + (2 * w) = (4 : ZMod 3) * w := by ring
    _ = w := by rw [h4]; exact one_mul w

/-- The `f0` kernel on `(univ, 1)` is identically `1`. -/
theorem f0_univ3_495 (x y : ↥(Finset.univ : Finset (ZMod 3))) :
    f0kernel489 (Finset.univ : Finset (ZMod 3))
      (W0of (Finset.univ : Finset (ZMod 3))) 1 x y = 1 := by
  unfold f0kernel489
  rw [if_pos]
  · norm_num
  · rw [W0of_univ3_495]
    exact Finset.mem_univ _

/-- Every Gram value on `(univ ⊆ ZMod 3, γ0=1)` is `1`. -/
theorem gram_univ3_495 {m : ℕ} (xs : Fin m → ↥(Finset.univ : Finset (ZMod 3))) :
    gram492 (Finset.univ : Finset (ZMod 3))
      (W0of (Finset.univ : Finset (ZMod 3))) 1 xs = 1 := by
  haveI : Nonempty ↥(Finset.univ : Finset (ZMod 3)) :=
    ⟨⟨0, Finset.mem_univ 0⟩⟩
  unfold gram492
  have hfun : (fun y : ↥(Finset.univ : Finset (ZMod 3)) =>
      ∏ i, f0kernel489 (Finset.univ : Finset (ZMod 3))
        (W0of (Finset.univ : Finset (ZMod 3))) 1 (xs i) y) =
      (fun _ => (1 : ℝ)) := by
    funext y
    simp [f0_univ3_495]
  rw [hfun]
  exact weightedExpect_const _ uniformWeight_sum_eq_one 1

/-- The density of `univ` is constant `1`. -/
theorem densR_univ3_495 (z : ZMod 3) :
    densR259 (Finset.univ : Finset (ZMod 3)) z = 1 := by
  unfold densR259
  rw [if_pos (Finset.mem_univ z)]
  simp

/-- `starDens259 univ = 1` on `ZMod 3`. -/
theorem starDens_univ3_495 (x : ZMod 3) :
    starDens259 (Finset.univ : Finset (ZMod 3)) x = 1 := by
  unfold starDens259 crossCorrR259 expectReal259
  simp only [densR_univ3_495, mul_one]
  simp

/-- θ = 0 terminal knorm on the countermodel: every knorm power is `1`. -/
theorem knormPow_univ3_495 (K : ℕ) :
    knormPow259 (starDens259 (Finset.univ : Finset (ZMod 3))) K = 1 := by
  unfold knormPow259 expectReal259
  simp only [starDens_univ3_495, abs_one, one_pow]
  simp

/-- **Ratio-form countermodel**: θ = 0 knorm, Gram ≡ 1, ratio moment ≡ 1
(not `≤ 1/2`), `B·common(empty) = 1` (not the small case), yet the
additive step and every moment bound hold. -/
theorem ratio_prefix_countermodel_univ495 :
    (∀ K : ℕ, knormPow259 (starDens259 (Finset.univ : Finset (ZMod 3))) K = 1) ∧
    (∀ {m : ℕ} (xs : Fin m → ↥(Finset.univ : Finset (ZMod 3))),
      gram492 (Finset.univ : Finset (ZMod 3))
        (W0of (Finset.univ : Finset (ZMod 3))) 1 xs = 1) ∧
    (∀ s : ℕ,
      weightedExpect uniformWeight (fun x : ↥(Finset.univ : Finset (ZMod 3)) =>
        (gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (Fin.cons (α := fun _ => ↥(Finset.univ : Finset (ZMod 3))) x
            (fun i : Fin 0 => (⟨0, Finset.mem_univ 0⟩ :
              ↥(Finset.univ : Finset (ZMod 3))))) /
        gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (fun i : Fin 0 => (⟨0, Finset.mem_univ 0⟩ :
            ↥(Finset.univ : Finset (ZMod 3))))) ^ s) = 1) ∧
    ¬ ((1 : ℝ)⁻¹ * gram492 (Finset.univ : Finset (ZMod 3))
        (W0of (Finset.univ : Finset (ZMod 3))) 1
        (fun i : Fin 0 => (⟨0, Finset.mem_univ 0⟩ :
          ↥(Finset.univ : Finset (ZMod 3)))) < 1) ∧
    (∀ s : ℕ, ∀ x : ↥(Finset.univ : Finset (ZMod 3)),
      weightedExpect uniformWeight (fun y : ↥(Finset.univ : Finset (ZMod 3)) =>
        (gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (Fin.cons (α := fun _ => ↥(Finset.univ : Finset (ZMod 3))) y
            (fun i : Fin 0 => x))) ^ s) ≤
        1 + (1 / 2) * (gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (fun i : Fin 0 => x)) ^ s) ∧
    (∀ {ε : ℝ} {p' m : ℕ} {xs0 : Fin m → ↥(Finset.univ : Finset (ZMod 3))},
      0 ≤ ε →
      weightedExpect uniformWeight
        (fun xs : Fin m → ↥(Finset.univ : Finset (ZMod 3)) =>
          (gram492 (Finset.univ : Finset (ZMod 3))
            (W0of (Finset.univ : Finset (ZMod 3))) 1 xs) ^ p') ≤
        (1 + ε) ^ p') := by
  classical
  haveI : Nonempty ↥(Finset.univ : Finset (ZMod 3)) :=
    ⟨⟨0, Finset.mem_univ 0⟩⟩
  refine ⟨fun K => knormPow_univ3_495 K, fun xs => gram_univ3_495 xs, ?_, ?_, ?_, ?_⟩
  · intro s
    have hfun : (fun x : ↥(Finset.univ : Finset (ZMod 3)) =>
        (gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (Fin.cons (α := fun _ => ↥(Finset.univ : Finset (ZMod 3))) x
            (fun i : Fin 0 => (⟨0, Finset.mem_univ 0⟩ :
              ↥(Finset.univ : Finset (ZMod 3))))) /
        gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (fun i : Fin 0 => (⟨0, Finset.mem_univ 0⟩ :
            ↥(Finset.univ : Finset (ZMod 3))))) ^ s) = (fun _ => (1 : ℝ)) := by
      funext x
      rw [gram_univ3_495, gram_univ3_495]
      norm_num
    rw [hfun]
    exact weightedExpect_const _ uniformWeight_sum_eq_one 1
  · rw [gram_univ3_495]
    norm_num
  · intro s x
    have hfun : (fun y : ↥(Finset.univ : Finset (ZMod 3)) =>
        (gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1
          (Fin.cons (α := fun _ => ↥(Finset.univ : Finset (ZMod 3))) y
            (fun i : Fin 0 => x))) ^ s) = (fun _ => (1 : ℝ)) := by
      funext y
      rw [gram_univ3_495]
      norm_num
    rw [hfun, weightedExpect_const _ uniformWeight_sum_eq_one 1,
      gram_univ3_495]
    norm_num
  · intro ε p' m xs0 hε
    have hfun : (fun xs : Fin m → ↥(Finset.univ : Finset (ZMod 3)) =>
        (gram492 (Finset.univ : Finset (ZMod 3))
          (W0of (Finset.univ : Finset (ZMod 3))) 1 xs) ^ p') =
        (fun _ => (1 : ℝ)) := by
      funext xs
      rw [gram_univ3_495]
      norm_num
    rw [hfun, weightedExpect_const _ uniformWeight_sum_eq_one 1]
    exact one_le_pow₀ (by linarith)

/-! ## §4. Two-exponent `MomentSpec495` from the additive prefix step -/

/-- **MomentSpec495**: `MomentKM492avg` weakened to the two instances
Sub545/Sub536 actually consume (orders `2, 2k`, exponents
`(9216k²)(p+1)`, `kp`). -/
def MomentSpec495 {N : ℕ} (k : ℕ) (X0 W0 : Finset (ZMod N)) (γ0 εeq : ℝ)
    (p : ℕ) : Prop :=
  weightedExpect uniformWeight
      (fun xs : Fin 2 → ↥X0 =>
        (gram492 X0 W0 γ0 xs) ^ ((9216 * k ^ 2) * (p + 1))) ≤
    (1 + εeq) ^ ((9216 * k ^ 2) * (p + 1)) ∧
  weightedExpect uniformWeight
      (fun xs : Fin (2 * k) → ↥X0 =>
        (gram492 X0 W0 γ0 xs) ^ (k * p)) ≤
    (1 + εeq) ^ (k * p)

/-- **PrefixAdd495**: the additive prefix step at the two Mom exponents. -/
def PrefixAdd495 {N : ℕ} (k : ℕ) (X0 W0 : Finset (ZMod N)) (γ0 εeq : ℝ)
    (p : ℕ) : Prop :=
  (∀ r, r < 2 → ∀ xs : Fin r → ↥X0,
    weightedExpect uniformWeight (fun x : ↥X0 =>
      (gram492 X0 W0 γ0 (Fin.cons (α := fun _ => ↥X0) x xs)) ^
        ((9216 * k ^ 2) * (p + 1))) ≤
      1 + εeq * (gram492 X0 W0 γ0 xs) ^ ((9216 * k ^ 2) * (p + 1))) ∧
  (∀ r, r < 2 * k → ∀ xs : Fin r → ↥X0,
    weightedExpect uniformWeight (fun x : ↥X0 =>
      (gram492 X0 W0 γ0 (Fin.cons (α := fun _ => ↥X0) x xs)) ^ (k * p)) ≤
      1 + εeq * (gram492 X0 W0 γ0 xs) ^ (k * p))

/-- Kernel bound for `f0`: `0 ≤ f0 ≤ γ0⁻¹`. -/
theorem f0_bounds495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (x y : ↥X0) :
    0 ≤ f0kernel489 X0 W0 γ0 x y ∧ f0kernel489 X0 W0 γ0 x y ≤ γ0⁻¹ := by
  unfold f0kernel489
  split_ifs
  · exact ⟨inv_nonneg.mpr hγ0.le, le_rfl⟩
  · exact ⟨le_rfl, inv_nonneg.mpr hγ0.le⟩

/-- **PrefixAdd ⇒ MomentSpec**: `prefix_grid_le495` at `L = εeq`,
then `(1+εeq)^m ≤ (1+εeq)^{p'}` since `m ≤ p'` at both exponents. -/
theorem momentSpec_of_prefixAdd495 {k N : ℕ} {X0 W0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq)
    (hk : 0 < k) {p : ℕ} (hp : 2 ≤ p)
    (hpre : PrefixAdd495 k X0 W0 γ0 εeq p) :
    MomentSpec495 k X0 W0 γ0 εeq p := by
  classical
  obtain ⟨x0, hx0⟩ := hX0
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  constructor
  · have hgrid := prefix_grid_le495 (X := ↥X0) (Y := ↥X0)
      hε0 (f0kernel489 X0 W0 γ0) ((9216 * k ^ 2) * (p + 1)) 2 (by
        intro r hr xs
        simp only [common_eq_gram495]
        exact hpre.1 r hr xs)
    simp only [common_eq_gram495] at hgrid
    refine le_trans hgrid (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + εeq) ?_)
    have hk2 : (1 : ℕ) ≤ k ^ 2 := Nat.one_le_pow 2 k hk
    have h9216 : 9216 ≤ 9216 * k ^ 2 :=
      Nat.le_mul_of_pos_right 9216 (by omega)
    calc (2 : ℕ) ≤ 9216 := by norm_num
      _ ≤ 9216 * k ^ 2 := h9216
      _ ≤ 9216 * k ^ 2 * (p + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
  · have hgrid := prefix_grid_le495 (X := ↥X0) (Y := ↥X0)
      hε0 (f0kernel489 X0 W0 γ0) (k * p) (2 * k) (by
        intro r hr xs
        simp only [common_eq_gram495]
        exact hpre.2 r hr xs)
    simp only [common_eq_gram495] at hgrid
    refine le_trans hgrid (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + εeq) ?_)
    calc 2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * p := Nat.mul_le_mul le_rfl hp

/-- The two grid bounds Sub545 consumes, from `MomentSpec495`
(Sub436 `grid` identity; replaces Sub545 `grid_le_of_avg494`). -/
theorem grid_bounds_of_momentSpec495 {k N : ℕ} {X0 W0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} {p : ℕ} (hSpec : MomentSpec495 k X0 W0 γ0 εeq p) :
    uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (f0kernel489 X0 W0 γ0) ≤
      (1 + εeq) ^ ((9216 * k ^ 2) * (p + 1)) ∧
    uniformGridRawMoment (2 * k) (k * p) (f0kernel489 X0 W0 γ0) ≤
      (1 + εeq) ^ (k * p) := by
  constructor
  · rw [Sub436Prefix435.grid]
    simp only [common_eq_gram495]
    exact hSpec.1
  · rw [Sub436Prefix435.grid]
    simp only [common_eq_gram495]
    exact hSpec.2

/-- **Mom489 from MomentSpec495** (Sub536 numeric budget, two exponents
only — no ∀p′ hypothesis). -/
theorem mom489_of_momentSpec495 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 α εeq : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (_hα : 0 < α)
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    {p : ℕ} (hp : 2 ≤ p) (hpeven : Even p)
    (hpcond : ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hSpec : MomentSpec495 k X0 (W0of X0) γ0 εeq p) :
    Mom489 k X0 (W0of X0) γ0 α := by
  classical
  obtain ⟨hε1, -, -⟩ := eps_budget490 hk hε0 hεbudget
  obtain ⟨hgrid2, hgrid2k⟩ := grid_bounds_of_momentSpec495 hSpec
  refine ⟨p, hp, hpeven, hpcond, ?_, ?_⟩
  · exact le_trans hgrid2
      (one_add_eps_pow_le490 hk hε0 hεbudget (p + 1))
  · refine le_trans hgrid2k ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-! ## §5. The `r = 0` shadow: `disc^s ≤ 1 + εeq` is necessary -/

/-- Gram of `cons x xs0` in `rowMean493` form (Sub540). -/
theorem gram492_cons_empty_eq_rowMean493_495 {N : ℕ}
    {X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (x : ↥X0) (xs0 : Fin 0 → ↥X0) :
    gram492 X0 (W0of X0) γ0 (Fin.cons (α := fun _ => ↥X0) x xs0) =
      rowMean493 X0 γ0 x := by
  rw [gram492_cons_empty495 hX0 x xs0]
  unfold rowMean493 rowMeanZ491
  rw [weightedExpect_f0kernel489 hX0 x]

/-- **Necessary `r=0` condition**: an additive prefix step at `r=0`
with exponent `s` forces `disc^s ≤ 1 + εeq` (Sub540 Jensen:
`(𝔼 rowMean)^s ≤ 𝔼 rowMean^s`, `𝔼 rowMean = disc`). -/
theorem disc_pow_le_of_prefix0_495 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) {s : ℕ}
    (hpre0 : ∀ xs0 : Fin 0 → ↥X0,
      weightedExpect uniformWeight (fun x : ↥X0 =>
        (gram492 X0 (W0of X0) γ0
          (Fin.cons (α := fun _ => ↥X0) x xs0)) ^ s) ≤
        1 + εeq * (gram492 X0 (W0of X0) γ0 xs0) ^ s) :
    (discNorm442 B0 (W0of X0) X0 X0) ^ s ≤ 1 + εeq := by
  classical
  have hX0ne := hX0
  obtain ⟨x0, hx0⟩ := hX0ne
  haveI : Nonempty ↥X0 := ⟨⟨x0, hx0⟩⟩
  set xs0 : Fin 0 → ↥X0 := fun _ => ⟨x0, hx0⟩ with hxs0def
  have h0 := hpre0 xs0
  rw [gram492_empty495 hX0 xs0] at h0
  simp only [one_pow, mul_one] at h0
  have hE : weightedExpect uniformWeight (fun x : ↥X0 =>
        (gram492 X0 (W0of X0) γ0
          (Fin.cons (α := fun _ => ↥X0) x xs0)) ^ s) =
      weightedExpect uniformWeight
        (fun x : ↥X0 => (rowMean493 X0 γ0 x) ^ s) := by
    congr 1
    funext x
    rw [gram492_cons_empty_eq_rowMean493_495 hX0 x xs0]
  rw [hE] at h0
  have hJ := pow_weightedExpect_le493 (Ω := ↥X0)
    (t := fun x => rowMean493 X0 γ0 x)
    (fun x => rowMean493_nonneg493 hγ0 hX0 x) s
  rw [avg_rowMean_eq_disc493 hγ0eq hγ0 hX0] at hJ
  exact le_trans hJ h0

/-- **PrefixAdd495 ⇒ disc powers small** at both Mom exponents. -/
theorem disc_pow_le_of_prefixAdd495 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) {p : ℕ}
    (hpre : PrefixAdd495 k X0 (W0of X0) γ0 εeq p) :
    (discNorm442 B0 (W0of X0) X0 X0) ^ ((9216 * k ^ 2) * (p + 1)) ≤
        1 + εeq ∧
      (discNorm442 B0 (W0of X0) X0 X0) ^ (k * p) ≤ 1 + εeq := by
  constructor
  · exact disc_pow_le_of_prefix0_495 hγ0eq hγ0 hX0
      (fun xs0 => hpre.1 0 (by norm_num) xs0)
  · exact disc_pow_le_of_prefix0_495 hγ0eq hγ0 hX0
      (fun xs0 => hpre.2 0 (by omega) xs0)

/-- Contrapositive: a large disc power kills `PrefixAdd495`. -/
theorem not_prefixAdd_of_disc_pow_gt495 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) {p : ℕ}
    (hgt : 1 + εeq <
      (discNorm442 B0 (W0of X0) X0 X0) ^ (k * p)) :
    ¬ PrefixAdd495 k X0 (W0of X0) γ0 εeq p := by
  intro hpre
  exact (not_le_of_gt hgt)
    ((disc_pow_le_of_prefixAdd495 hk hγ0eq hγ0 hX0 hpre).2)

/-! ## §6. G-normalised knorm loses `N/|X0|`; Paley23 countermodel -/

/-- `expectReal259` is the uniform `weightedExpect`. -/
theorem expectReal259_eq_weighted495 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (f : G → ℝ) :
    expectReal259 f = weightedExpect uniformWeight f := by
  unfold expectReal259 weightedExpect uniformWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [one_div]

/-- Uniform expectation over a subtype `↥X0` as a finset sum. -/
theorem weightedExpect_coe_eq495 {N : ℕ} {X0 : Finset (ZMod N)}
    (f : ZMod N → ℝ) :
    weightedExpect uniformWeight (fun x : ↥X0 => f (x : ZMod N)) =
      (1 / (X0.card : ℝ)) * ∑ x ∈ X0, f x := by
  unfold weightedExpect uniformWeight
  rw [Fintype.card_coe, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort X0 f

/-- Row means (extended to all of `G`) are nonnegative. -/
theorem rowMeanZ_nonneg495 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 ≤ γ0) (x : ZMod N) :
    0 ≤ rowMeanZ491 X0 W0 γ0 x := by
  unfold rowMeanZ491
  exact div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hγ0)

/-- **ThetaRow495**: G-normalised knorm bound on the row-convolution
`rowMeanZ491`, at level `bound` after the density factor `|X0|/N`. -/
def ThetaRow495 {N : ℕ} [NeZero N] (X0 W0 : Finset (ZMod N)) (γ0 : ℝ)
    (s : ℕ) (bound : ℝ) : Prop :=
  knormPow259 (rowMeanZ491 X0 W0 γ0) s ≤
    ((X0.card : ℝ) / (N : ℝ)) * bound

/-- **Moment over `X0` ≤ `(N/|X0|)` × G-knorm** (the loss factor). -/
theorem rowMoment_le_knorm495 {N : ℕ} [NeZero N]
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (s : ℕ) :
    weightedExpect uniformWeight
        (fun x : ↥X0 => (rowMeanZ491 X0 W0 γ0 (x : ZMod N)) ^ s) ≤
      ((N : ℝ) / (X0.card : ℝ)) *
        knormPow259 (rowMeanZ491 X0 W0 γ0) s := by
  classical
  have hnn : ∀ x : ZMod N, 0 ≤ rowMeanZ491 X0 W0 γ0 x :=
    fun x => rowMeanZ_nonneg495 hγ0.le x
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hknorm : knormPow259 (rowMeanZ491 X0 W0 γ0) s =
      ((N : ℝ)⁻¹) * ∑ x : ZMod N, (rowMeanZ491 X0 W0 γ0 x) ^ s := by
    unfold knormPow259 expectReal259
    rw [ZMod.card N]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    show |rowMeanZ491 X0 W0 γ0 x| ^ s =
      (rowMeanZ491 X0 W0 γ0 x) ^ s
    rw [abs_of_nonneg (hnn x)]
  have hsumle : (∑ x ∈ X0, (rowMeanZ491 X0 W0 γ0 x) ^ s) ≤
      ∑ x : ZMod N, (rowMeanZ491 X0 W0 γ0 x) ^ s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X0)
      (fun x _ _ => pow_nonneg (hnn x) s)
  have e : ((N : ℝ) / (X0.card : ℝ)) * ((N : ℝ)⁻¹) =
      1 / (X0.card : ℝ) := by
    field_simp [hcardposR.ne', hNposR.ne']
  have hLHS : weightedExpect uniformWeight
        (fun x : ↥X0 => (rowMeanZ491 X0 W0 γ0 (x : ZMod N)) ^ s) =
      (1 / (X0.card : ℝ)) *
        ∑ x ∈ X0, (rowMeanZ491 X0 W0 γ0 x) ^ s :=
    weightedExpect_coe_eq495 (fun z : ZMod N => (rowMeanZ491 X0 W0 γ0 z) ^ s)
  rw [hLHS, hknorm]
  calc (1 / (X0.card : ℝ)) *
        (∑ x ∈ X0, (rowMeanZ491 X0 W0 γ0 x) ^ s)
      ≤ (1 / (X0.card : ℝ)) *
          (∑ x : ZMod N, (rowMeanZ491 X0 W0 γ0 x) ^ s) :=
        mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ = ((N : ℝ) / (X0.card : ℝ)) *
          (((N : ℝ)⁻¹) *
            (∑ x : ZMod N, (rowMeanZ491 X0 W0 γ0 x) ^ s)) := by
        rw [← mul_assoc, e]

/-- `ThetaRow495` at level `bound` gives the `r=0` row moment over `X0`. -/
theorem rowMoment_le_of_thetaRow495 {N : ℕ} [NeZero N]
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (s : ℕ) {bound : ℝ}
    (hTheta : ThetaRow495 X0 W0 γ0 s bound) :
    weightedExpect uniformWeight
        (fun x : ↥X0 => (rowMeanZ491 X0 W0 γ0 (x : ZMod N)) ^ s) ≤ bound := by
  classical
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  refine le_trans (rowMoment_le_knorm495 hγ0 hX0 s) ?_
  unfold ThetaRow495 at hTheta
  have h := mul_le_mul_of_nonneg_left hTheta
    (div_nonneg hNposR.le hcardposR.le)
  have e : ((N : ℝ) / (X0.card : ℝ)) *
        (((X0.card : ℝ) / (N : ℝ)) * bound) = bound := by
    calc ((N : ℝ) / (X0.card : ℝ)) *
          (((X0.card : ℝ) / (N : ℝ)) * bound)
        = (((N : ℝ) / (X0.card : ℝ)) * ((X0.card : ℝ) / (N : ℝ))) * bound := by
          rw [mul_assoc]
      _ = (((N : ℝ) * (X0.card : ℝ)) /
            ((X0.card : ℝ) * (N : ℝ))) * bound := by
          rw [div_mul_div_comm]
      _ = bound := by
          rw [mul_comm (X0.card : ℝ) (N : ℝ),
            div_self (mul_ne_zero hNposR.ne' hcardposR.ne'), one_mul]
  rwa [e] at h

/-- **Paley23 countermodel to the G-knorm route**: the `r=0` row
moment over `X0` is `(115/121)^s ≤ 1`, but `ThetaRow495` at level
`1` fails (G-knorm `≥ 1 > (11/23)·1`, since `𝔼_G rowMeanZ = 1` by
Sub546 `sum_univ494` and Jensen). -/
theorem thetaRow_paley_countermodel495 (s : ℕ) :
    weightedExpect uniformWeight (fun x : ↥QR23_482 =>
      (rowMeanZ491 QR23_482 (W0of QR23_482)
        (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482)
        (x : ZMod 23)) ^ s) ≤ 1 ∧
    ¬ ThetaRow495 QR23_482 (W0of QR23_482)
      (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) s 1 := by
  classical
  have hγv : gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482 = 11 / 23 := by
    unfold gamma0of
    rw [W0of_card489 ⟨11, by norm_num⟩ QR23_482, card_QR23_482,
      Finset.card_univ, ZMod.card 23]
    norm_num
  have hγ0 : 0 < gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482 := by
    rw [hγv]; norm_num
  obtain ⟨q0, hq0⟩ := QR23_482_nonempty
  haveI : Nonempty ↥QR23_482 := ⟨⟨q0, hq0⟩⟩
  have hnn : ∀ x : ZMod 23, 0 ≤ rowMeanZ491 QR23_482 (W0of QR23_482)
      (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) x :=
    fun x => rowMeanZ_nonneg495 hγ0.le x
  have hbohr : bohrSet (∅ : Finset (AddChar (ZMod 23) ℂ)) (rho488 1) =
      Finset.univ := by
    ext z
    simp [mem_bohrSet]
  have hrowQ : ∀ x ∈ QR23_482, rowMeanZ491 QR23_482 (W0of QR23_482)
      (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) x = 115 / 121 := by
    intro x hx
    have h := (Erdos787Analytic.Sub546Variance.paley23_countermodel494).2.2.1 x hx
    rwa [hbohr] at h
  constructor
  · have hfun : (fun x : ↥QR23_482 =>
        (rowMeanZ491 QR23_482 (W0of QR23_482)
          (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482)
          (x : ZMod 23)) ^ s) = (fun _ => ((115 / 121 : ℝ)) ^ s) := by
      funext x
      rw [hrowQ (x : ZMod 23) x.2]
    rw [hfun, weightedExpect_const _ uniformWeight_sum_eq_one]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro hTheta
    unfold ThetaRow495 at hTheta
    have hWne : (W0of QR23_482).Nonempty :=
      Finset.Nonempty.image QR23_482_nonempty _
    have hsum : (∑ x : ZMod 23, rowMeanZ491 QR23_482 (W0of QR23_482)
        (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) x) = 23 := by
      have h := Erdos787Analytic.Sub546Variance.sum_univ494
        (B := (Finset.univ : Finset (ZMod 23))) (W := W0of QR23_482)
        (X := QR23_482) ⟨0, Finset.mem_univ 0⟩ hWne QR23_482_nonempty
        (γ0 := gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) rfl
      rw [h]
      simp [Finset.card_univ, ZMod.card]
    have hE1 : expectReal259 (rowMeanZ491 QR23_482 (W0of QR23_482)
        (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482)) = 1 := by
      rw [expectReal259_eq_weighted495]
      unfold weightedExpect uniformWeight
      rw [← Finset.mul_sum, hsum, ZMod.card 23]
      norm_num
    have hJ : (expectReal259 (rowMeanZ491 QR23_482 (W0of QR23_482)
          (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482))) ^ s ≤
        expectReal259 (fun x : ZMod 23 =>
          (rowMeanZ491 QR23_482 (W0of QR23_482)
            (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) x) ^ s) := by
      simp only [expectReal259_eq_weighted495]
      exact pow_weightedExpect_le493 hnn s
    have hknormge : (1 : ℝ) ≤ knormPow259 (rowMeanZ491 QR23_482
        (W0of QR23_482)
        (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482)) s := by
      have hknormeq : knormPow259 (rowMeanZ491 QR23_482 (W0of QR23_482)
            (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482)) s =
          expectReal259 (fun x : ZMod 23 =>
            (rowMeanZ491 QR23_482 (W0of QR23_482)
              (gamma0of (Finset.univ : Finset (ZMod 23)) QR23_482) x) ^ s) := by
        unfold knormPow259
        congr 1
        funext x
        rw [abs_of_nonneg (hnn x)]
      rw [hknormeq]
      rw [hE1] at hJ
      simpa using hJ
    rw [card_QR23_482] at hTheta
    norm_num at hTheta
    linarith [hknormge, hTheta]

end

#print axioms momentKM492_of_avg495
#print axioms momentKM492avg_iff_momentKM492495
#print axioms prefix_grid_le495
#print axioms prefix_grid_le_of_ratio495
#print axioms ratio_prefix_countermodel_univ495
#print axioms momentSpec_of_prefixAdd495
#print axioms mom489_of_momentSpec495
#print axioms disc_pow_le_of_prefixAdd495
#print axioms rowMoment_le_knorm495
#print axioms thetaRow_paley_countermodel495

end Erdos787Analytic.Sub550Moment546
