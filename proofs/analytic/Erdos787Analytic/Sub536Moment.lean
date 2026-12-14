import Erdos787Analytic.Sub535Dens490km
import Erdos787Analytic.Sub527Row
import Erdos787Analytic.Sub436Prefix435
import Erdos787Analytic.Sub519Dom2

/-!
# Sub492Moment — Moment489 modulo MomentKM492 (Gram / averaged-Gram / per-box KM)

Scratch only: `C:\Temp\opencode\sub492_moment.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub536Moment`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub492_moment.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Exact in-tree objects (quoted, see `.md` for line references)

* Kernel (Sub519Dom2 `f0kernel489`): `f0 x y = if (x:ZMod N)+(y:ZMod N) ∈ W0 then γ0⁻¹ else 0`
  on `↥X0`, with `W0 = W0of X0` (doubles image), `γ0 = gamma0of B0 X0`.
* Grid moment (GraphCount `uniformGridRawMoment`, Sub436 `grid`/`common` form):
  `uniformGridRawMoment r s F = 𝔼_{xs : Fin r → X} (𝔼_y ∏ i, F (xs i) y)^s`.
  It is **not** a Bohr-box average: the average is over tuples in `↥X0`.
  Sub436's `box E xs = {y | ∀ i, E (xs i) y}` is the common-neighbourhood
  box of a tuple, a different notion from a Bohr translate.
* `Mom489` (Sub519Dom2): some even `p ≥ 2` with `((4·(2/α))^k)^3 ≤ 2^p` and
  `uniformGridRawMoment 2 (9216k²(p+1)) f0 ≤ 2^(p+1)`,
  `uniformGridRawMoment (2k) (kp) f0 ≤ 2^(kp)`.

## What is proved

* §1–§2 Gram/tuple dictionary: `gram492_eq_tupleCount_div` (Gram =
  tuple midpoint count `/ (γ0^m |X0|)`), hence `MomentKM492`
  (pointwise Gram `≤ 1+εeq` at orders `2, 2k`) is **exactly** the
  Dens490 tuple clause of Sub527Row (`momentKM492_iff_tuple492`).
* §3 `mom489_of_MomentKM492`: Sub527's `mom489_of_dens490490` proof with
  the Dens490 tuple clause replaced by `MomentKM492` (via Sub527
  `uniformGridRawMoment_le490` + `one_add_eps_pow_le490`).
  Also `MomentKM492avg` (averaged Gram moment `𝔼_xs Gram(xs)^p' ≤ (1+εeq)^p'`,
  implied by the pointwise clause) and `mom489_of_MomentKM492avg` via the
  Sub436 `grid` identity — the weaker, correct-shaped interface.
* **Obstruction (proved)**: for a constant tuple, `Gram₂ = rowMean/γ0`
  (`gram492_const_two`), so pointwise `MomentKM492` at order 2 plus
  Row489 force `1 - 1/(9216k²) ≤ γ0(1+εeq)`
  (`gamma0_mul_ge_of_momentKM492_row`); hence `MomentKM492` is **false**
  whenever `γ0(1+εeq) < 1 - 1/(9216k²)` under Row489
  (`not_momentKM492_of_small_gamma0`). In the intended regime `γ0 ≪ 1`
  the pointwise Gram clause cannot be discharged by any per-box
  dichotomy; the averaged interface `MomentKM492avg` is the right target.
* §4 Dense-piece exclusion, extended to `2X0`: `DensePiece492` for any
  subset of `X''.image f` is impossible at a produced tuple
  (`false_of_densePiece492_subset`, Meshalkin+transfer+evens via Sub535),
  and likewise for any subset of `W0of (X''.image f)`
  (`false_of_densePieceW0of492_subset`): a ZMod AP in the doubles halves
  (N odd, `halfW492`) to a ZMod AP in `X''.image f`, contradicting evens.
  Bohr form: `false_of_bohrDenseW0of492`.
* §5 Per-box interface `PerBoxKM492` (Bohr translates at scales in
  `[ρmin,ρmax]`: `boxAvg492 ∈ [1-εeq,1+εeq]` ∨ dense piece in `X0` ∨
  dense piece in `W0`), `boxAvg492 = discNorm442` under
  `γ0 = |W0|/|B|` (`boxAvg492_eq_discNorm442`), and at a produced tuple
  the dense branches are impossible, so the interval holds
  (`boxAvg_interval_of_perBoxKM492`, single-scale `rho488` form included).

## Honest flags (details in the `.md`)

`PerBoxKM492` is **not** discharged here, and the ℤ-box KM dichotomy
(Sub535 `km_dichotomy492`, from Sub410 `iter407`/Sub412) does not supply
it: (i) it lives in `ℤ^r` boxes with no Freiman map back to `X0`;
(ii) its many-triples branch is a *lower* bound
`2^{-(J(d0+2)^12)}|A|² ≤ midCount`, which after `γ0`-normalisation is
`≪ 1`, not `≥ 1-δ_KM`, and lower bounds never give the *upper* Gram/box
bounds Mom489 needs; (iii) box×box averages do not bound tuple-slice
Grams (§3 obstruction). The upper bound needs `2X0`-equidistribution
in sum-boxes (Dens490-type input), and the tuple moments need the
Sub436 prefix/box induction (`grid_to_set`) fed by per-prefix row-on-box
bounds. The numeric claim `δ_KM ≪ εeq` in the brief assumes
`ℓ ≈ 724·log kf`, `log kf ≥ 50` — neither is in-tree (in-tree:
`γ0 ≥ α/2`, `α ≥ 1/(17·Dd(k)^4)`, `rho488 k = ((k:ℝ)^10)⁻¹`).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub535Dens490km
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub515Dom

namespace Erdos787Analytic.Sub536Moment

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §1. Gram, tuple count, halving in the doubles, and the KM interfaces -/

/-- **Gram quantity** at order `m`: `𝔼_y ∏_{i<m} f0 (xs i) y`
(Sub527's Gram, named here). -/
noncomputable def gram492 {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ)
    {m : ℕ} (xs : Fin m → ↥X0) : ℝ :=
  weightedExpect uniformWeight
    (fun y : ↥X0 => ∏ i, f0kernel489 X0 W0 γ0 (xs i) y)

/-- **Tuple midpoint count** (real cast): `#{y ∈ X0 : ∀ i, mid (xs i) y ∈ X0}`. -/
noncomputable def tupleCount492 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (X0 : Finset (ZMod N)) {m : ℕ} (xs : Fin m → ↥X0) : ℝ :=
  ((X0.filter (fun y => ∀ i, midZ490 hNodd ((xs i) : ZMod N) y ∈ X0)).card : ℝ)

/-- **Halving of a double**: the unique `z` with `z + z = w` (`N` odd),
as `midZ490 hNodd w 0`. -/
noncomputable def halfW492 {N : ℕ} [NeZero N] (hNodd : Odd N) (w : ZMod N) :
    ZMod N :=
  midZ490 hNodd w 0

theorem halfW492_add_self {N : ℕ} [NeZero N] (hNodd : Odd N) (w : ZMod N) :
    halfW492 hNodd w + halfW492 hNodd w = w := by
  have h := midZ490_add_self hNodd w 0
  simpa [halfW492] using h

theorem halfW492_mem_of_mem_W0of {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {w : ZMod N} (hw : w ∈ W0of X0) :
    halfW492 hNodd w ∈ X0 := by
  have h := (mem_W0of_iff_mid490 hNodd X0 w 0).mp (by simpa using hw)
  exact h

/-- **MomentKM492** (pointwise Gram interface, exactly the input consumed
by Sub527 `uniformGridRawMoment_le490` at orders `m = 2, 2k`):
every Gram value is `≤ 1 + εeq`.  See §2/§3 for its tuple-count form
(equivalent to Dens490.tuple) and for the proved obstruction showing
this pointwise form forces `γ0 ≈ 1` under Row489. -/
def MomentKM492 {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 εeq : ℝ) : Prop :=
  ∀ m : ℕ, m = 2 ∨ m = 2 * k → ∀ xs : Fin m → ↥X0,
    gram492 X0 W0 γ0 xs ≤ 1 + εeq

/-- **MomentKM492, tuple-count form**: the Dens490 tuple clause verbatim. -/
def MomentKM492Tuple {k N : ℕ} [NeZero N] (hNodd : Odd N)
    (X0 : Finset (ZMod N)) (γ0 εeq : ℝ) : Prop :=
  ∀ m : ℕ, m = 2 ∨ m = 2 * k → ∀ xs : Fin m → ↥X0,
    tupleCount492 hNodd X0 xs ≤ (1 + εeq) * γ0 ^ m * (X0.card : ℝ)

/-- **MomentKM492avg** (averaged Gram interface — the correct-shaped
target): for orders `m = 2, 2k` and every exponent `p'`, the averaged
Gram moment `𝔼_xs (Gram xs)^{p'} ≤ (1+εeq)^{p'}`.  By Sub436 `grid`
this is exactly the `uniformGridRawMoment` bound before the numeric
budget; it is implied by the pointwise clause but does not suffer the
constant-tuple obstruction. -/
def MomentKM492avg {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 εeq : ℝ) : Prop :=
  ∀ m : ℕ, m = 2 ∨ m = 2 * k → ∀ p' : ℕ,
    weightedExpect uniformWeight
        (fun xs : Fin m → ↥X0 => (gram492 X0 W0 γ0 xs) ^ p') ≤
      (1 + εeq) ^ p'

/-! ## §2. Gram = tuple count / (γ0^m |X0|); constant tuples; the obstruction -/

/-- **Gram/tuple-count identity** (Sub527 `gram490_le` computation,
generalised off Dens490): `Gram(xs) = #{y : ∀ i, mid (xs i) y ∈ X0} /
(γ0^m |X0|)`. -/
theorem gram492_eq_tupleCount_div {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    {m : ℕ} (xs : Fin m → ↥X0) :
    gram492 X0 (W0of X0) γ0 xs =
      tupleCount492 hNodd X0 xs / (γ0 ^ m * (X0.card : ℝ)) := by
  classical
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  set cnt : Finset (ZMod N) :=
    X0.filter (fun y => ∀ i, midZ490 hNodd ((xs i) : ZMod N) y ∈ X0) with hcntdef
  have hprod : ∀ (y : ZMod N) (hy : y ∈ X0),
      (∏ i, f0kernel489 X0 (W0of X0) γ0 (xs i) ⟨y, hy⟩) =
        (if (∀ i, midZ490 hNodd ((xs i) : ZMod N) y ∈ X0)
          then (γ0⁻¹) ^ m else 0) := by
    intro y hy
    by_cases hall : ∀ i, midZ490 hNodd ((xs i) : ZMod N) y ∈ X0
    · rw [if_pos hall]
      have hfac : ∀ i, f0kernel489 X0 (W0of X0) γ0 (xs i) ⟨y, hy⟩ = γ0⁻¹ := by
        intro i
        unfold f0kernel489
        rw [if_pos ((mem_W0of_iff_mid490 hNodd X0 ((xs i) : ZMod N) y).mpr
          (hall i))]
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold f0kernel489
      rw [if_neg]
      intro hsum
      exact hi ((mem_W0of_iff_mid490 hNodd X0 ((xs i) : ZMod N) y).mp hsum)
  have hexp : weightedExpect uniformWeight
        (fun y : ↥X0 => ∏ i, f0kernel489 X0 (W0of X0) γ0 (xs i) y) =
      (cnt.card : ℝ) / (γ0 ^ m * (X0.card : ℝ)) := by
    calc weightedExpect uniformWeight
          (fun y : ↥X0 => ∏ i, f0kernel489 X0 (W0of X0) γ0 (xs i) y)
        = (1 / (X0.card : ℝ)) *
            ∑ y : ↥X0, ∏ i, f0kernel489 X0 (W0of X0) γ0 (xs i) y := by
          unfold weightedExpect uniformWeight
          rw [Fintype.card_coe, ← Finset.mul_sum]
      _ = (1 / (X0.card : ℝ)) *
            ∑ y : ↥X0, (if (∀ i, midZ490 hNodd ((xs i) : ZMod N)
                ((y : ZMod N)) ∈ X0) then (γ0⁻¹) ^ m else 0) := by
          congr 1
          exact Finset.sum_congr rfl fun y _ => hprod ((y : ZMod N)) y.2
      _ = (1 / (X0.card : ℝ)) *
            ∑ y ∈ X0, (if (∀ i, midZ490 hNodd ((xs i) : ZMod N) y ∈ X0)
                then (γ0⁻¹) ^ m else 0) := by
          rw [Finset.sum_coe_sort X0
            (fun z : ZMod N => if (∀ i, midZ490 hNodd ((xs i) : ZMod N) z ∈ X0)
              then (γ0⁻¹) ^ m else 0)]
      _ = (1 / (X0.card : ℝ)) * ((cnt.card : ℝ) * (γ0⁻¹) ^ m) := by
          congr 1
          rw [hcntdef, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (cnt.card : ℝ) / (γ0 ^ m * (X0.card : ℝ)) := by
          rw [inv_pow]
          field_simp [hγ0.ne', hcardposR.ne']
  unfold gram492 tupleCount492
  rw [← hcntdef]
  exact hexp

/-- **Pointwise Gram ⟺ tuple clause**: `MomentKM492` is exactly
Sub527 Dens490's tuple clause (orders `2, 2k`), no more, no less. -/
theorem momentKM492_iff_tuple492 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 εeq : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    MomentKM492 (k := k) X0 (W0of X0) γ0 εeq ↔
      MomentKM492Tuple (k := k) hNodd X0 γ0 εeq := by
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  constructor
  · intro hKM m hm xs
    have h := hKM m hm xs
    rw [gram492_eq_tupleCount_div hNodd hγ0 hX0 xs] at h
    have hpos : (0 : ℝ) < γ0 ^ m * (X0.card : ℝ) :=
      mul_pos (pow_pos hγ0 m) hcardposR
    rw [div_le_iff₀ hpos] at h
    have e : (1 + εeq) * (γ0 ^ m * (X0.card : ℝ)) =
        (1 + εeq) * γ0 ^ m * (X0.card : ℝ) := by ring
    rwa [e] at h
  · intro hT m hm xs
    rw [gram492_eq_tupleCount_div hNodd hγ0 hX0 xs,
      div_le_iff₀ (mul_pos (pow_pos hγ0 m) hcardposR)]
    have e : (1 + εeq) * (γ0 ^ m * (X0.card : ℝ)) =
        (1 + εeq) * γ0 ^ m * (X0.card : ℝ) := by ring
    rw [e]
    exact hT m hm xs

/-- **Constant-tuple Gram**: for `xs ≡ x`, every midpoint condition is
the same, so `Gram(xs) = rowCount(x) / (γ0^m |X0|)`. -/
theorem gram492_const {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    {m : ℕ} (hm : 0 < m) (x : ↥X0) :
    gram492 X0 (W0of X0) γ0 (fun _ : Fin m => x) =
      (rowCount489 X0 (W0of X0) (x : ZMod N) : ℝ) /
        (γ0 ^ m * (X0.card : ℝ)) := by
  classical
  rw [gram492_eq_tupleCount_div hNodd hγ0 hX0]
  have hfilter : (X0.filter (fun y => ∀ i, midZ490 hNodd
        (((fun _ : Fin m => x) i) : ZMod N) y ∈ X0)) =
      X0.filter (fun y => (x : ZMod N) + y ∈ W0of X0) := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hyX0, hmid⟩
      have h0 := hmid ⟨0, hm⟩
      exact ⟨hyX0, (mem_W0of_iff_mid490 hNodd X0 (x : ZMod N) y).mpr h0⟩
    · rintro ⟨hyX0, hsum⟩
      refine ⟨hyX0, fun i => ?_⟩
      exact (mem_W0of_iff_mid490 hNodd X0 (x : ZMod N) y).mp hsum
  unfold tupleCount492 rowCount489
  rw [hfilter]

/-- **Constant-tuple Gram at order 2 is the slice row mean divided by
`γ0`**: `Gram₂(x,x) = rowMean(x)/γ0`.  This is the slice-vs-average
obstruction in one line: a box×box average (`discNorm`) controls the
*average* of row means, while the pointwise Gram clause controls every
slice after division by `γ0`. -/
theorem gram492_const_two {N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (x : ↥X0) :
    gram492 X0 (W0of X0) γ0 (fun _ : Fin 2 => x) =
      weightedExpect uniformWeight (f0kernel489 X0 (W0of X0) γ0 x) / γ0 := by
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  rw [gram492_const hNodd hγ0 hX0 (by norm_num : 0 < 2) x,
    weightedExpect_f0kernel489 hX0 x]
  field_simp [hγ0.ne', hcardposR.ne']

/-- **Pointwise Gram + Row489 force `γ0 ≈ 1`** (proved obstruction):
if Row489 holds at some `x ∈ X0` (row mean `≥ 1 - 1/(9216k²)`) and the
order-2 pointwise Gram bound holds for the constant tuple at `x`, then
`1 - 1/(9216k²) ≤ γ0·(1+εeq)`. -/
theorem gamma0_mul_ge_of_momentKM492_row {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hRow : Row489 k X0 (W0of X0) γ0)
    (hKM : MomentKM492 (k := k) X0 (W0of X0) γ0 εeq) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ γ0 * (1 + εeq) := by
  obtain ⟨x, hx⟩ := hX0
  have hX0 : X0.Nonempty := ⟨x, hx⟩
  set xv : ↥X0 := ⟨x, hx⟩ with hxvdef
  have hgram : gram492 X0 (W0of X0) γ0 (fun _ : Fin 2 => xv) ≤ 1 + εeq :=
    hKM 2 (Or.inl rfl) _
  rw [gram492_const_two hNodd hγ0 hX0 xv] at hgram
  have hrow : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
      weightedExpect uniformWeight (f0kernel489 X0 (W0of X0) γ0 xv) :=
    hRow xv
  have hle : γ0 * (weightedExpect uniformWeight
        (f0kernel489 X0 (W0of X0) γ0 xv) / γ0) ≤ γ0 * (1 + εeq) :=
    mul_le_mul_of_nonneg_left hgram hγ0.le
  have he : γ0 * (weightedExpect uniformWeight
        (f0kernel489 X0 (W0of X0) γ0 xv) / γ0) =
      weightedExpect uniformWeight (f0kernel489 X0 (W0of X0) γ0 xv) := by
    field_simp [hγ0.ne']
  rw [he] at hle
  linarith

/-- **Pointwise MomentKM492 is false in the small-`γ0` regime** (under
Row489): `γ0(1+εeq) < 1 - 1/(9216k²)` excludes it.  In particular no
per-box KM dichotomy can discharge the pointwise clause when
`γ0 ≪ 1`; Mom489 must be fed through the averaged interface. -/
theorem not_momentKM492_of_small_gamma0 {k N : ℕ} [NeZero N] (hNodd : Odd N)
    {X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hRow : Row489 k X0 (W0of X0) γ0)
    (hgap : γ0 * (1 + εeq) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) :
    ¬ MomentKM492 (k := k) X0 (W0of X0) γ0 εeq := by
  intro hKM
  exact (not_le_of_gt hgap)
    (gamma0_mul_ge_of_momentKM492_row hNodd hX0 hγ0 hRow hKM)

/-! ## §3. Mom489 from MomentKM492, and from the averaged interface -/

theorem gram492_nonneg {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) {m : ℕ} (xs : Fin m → ↥X0) :
    0 ≤ gram492 X0 W0 γ0 xs :=
  gram490_nonneg hγ0 xs

/-- **Mom489 modulo pointwise MomentKM492**: Sub527's
`mom489_of_dens490490` proof with Dens490.tuple replaced by
`MomentKM492` (the only Dens490 clause that proof consumes). -/
theorem mom489_of_MomentKM492 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 α εeq : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (_hα : 0 < α)
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hKM : MomentKM492 (k := k) X0 (W0of X0) γ0 εeq) :
    Mom489 k X0 (W0of X0) γ0 α := by
  classical
  obtain ⟨hε1, _, _⟩ := eps_budget490 hk hε0 hεbudget
  obtain ⟨p0, hp0⟩ := pow_unbounded_of_one_lt (((4 * (2 / α)) ^ k) ^ 3)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * p0 + 2, by omega, ⟨p0 + 1, by ring⟩, ?_, ?_, ?_⟩
  · exact le_trans hp0.le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : p0 ≤ 2 * p0 + 2))
  · have hgrid : uniformGridRawMoment 2 ((9216 * k ^ 2) * (2 * p0 + 2 + 1))
        (f0kernel489 X0 (W0of X0) γ0) ≤
        (1 + εeq) ^ ((9216 * k ^ 2) * (2 * p0 + 2 + 1)) :=
      uniformGridRawMoment_le490 hX0 hγ0
        (fun xs => hKM 2 (Or.inl rfl) xs)
    exact le_trans hgrid
      (one_add_eps_pow_le490 hk hε0 hεbudget (2 * p0 + 2 + 1))
  · have hgrid : uniformGridRawMoment (2 * k) (k * (2 * p0 + 2))
        (f0kernel489 X0 (W0of X0) γ0) ≤
        (1 + εeq) ^ (k * (2 * p0 + 2)) :=
      uniformGridRawMoment_le490 hX0 hγ0
        (fun xs => hKM (2 * k) (Or.inr rfl) xs)
    refine le_trans hgrid ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- **Pointwise ⇒ averaged**: `MomentKM492avg` follows from
`MomentKM492` by pointwise power bound under the expectation. -/
theorem momentKM492avg_of_momentKM492 {k N : ℕ}
    {X0 W0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0) (hε0 : 0 ≤ εeq)
    (hKM : MomentKM492 (k := k) X0 W0 γ0 εeq) :
    MomentKM492avg (k := k) X0 W0 γ0 εeq := by
  classical
  obtain ⟨x0, hx0⟩ := hX0
  haveI : Nonempty (↥X0) := ⟨⟨x0, hx0⟩⟩
  intro m hm p'
  calc weightedExpect uniformWeight
        (fun xs : Fin m → ↥X0 => (gram492 X0 W0 γ0 xs) ^ p')
      ≤ weightedExpect uniformWeight (fun _ : Fin m → ↥X0 => (1 + εeq) ^ p') := by
        unfold weightedExpect
        refine Finset.sum_le_sum fun xs _ => ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (gram492_nonneg hγ0 xs) (hKM m hm xs) p')
          (uniformWeight_nonneg xs)
    _ = (1 + εeq) ^ p' :=
        weightedExpect_const _ uniformWeight_sum_eq_one _

/-- **Mom489 modulo the averaged interface MomentKM492avg**: via the
Sub436 `grid` identity `uniformGridRawMoment r s F =
𝔼_xs (common F xs)^s` (`common` is `gram492` for `F = f0kernel489`),
then the same numeric budget as Sub527.  No pointwise Gram bound and
no Dens490 fibre clauses are used. -/
theorem mom489_of_MomentKM492avg {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 α εeq : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (_hα : 0 < α)
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hAvg : MomentKM492avg (k := k) X0 (W0of X0) γ0 εeq) :
    Mom489 k X0 (W0of X0) γ0 α := by
  classical
  obtain ⟨hε1, _, _⟩ := eps_budget490 hk hε0 hεbudget
  obtain ⟨p0, hp0⟩ := pow_unbounded_of_one_lt (((4 * (2 / α)) ^ k) ^ 3)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * p0 + 2, by omega, ⟨p0 + 1, by ring⟩, ?_, ?_, ?_⟩
  · exact le_trans hp0.le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : p0 ≤ 2 * p0 + 2))
  · have hgrid : uniformGridRawMoment 2 ((9216 * k ^ 2) * (2 * p0 + 2 + 1))
        (f0kernel489 X0 (W0of X0) γ0) ≤
        (1 + εeq) ^ ((9216 * k ^ 2) * (2 * p0 + 2 + 1)) := by
      rw [Sub436Prefix435.grid]
      show weightedExpect uniformWeight
          (fun xs : Fin 2 → ↥X0 =>
            (gram492 X0 (W0of X0) γ0 xs) ^ ((9216 * k ^ 2) * (2 * p0 + 2 + 1))) ≤
        (1 + εeq) ^ ((9216 * k ^ 2) * (2 * p0 + 2 + 1))
      exact hAvg 2 (Or.inl rfl) _
    exact le_trans hgrid
      (one_add_eps_pow_le490 hk hε0 hεbudget (2 * p0 + 2 + 1))
  · have hgrid : uniformGridRawMoment (2 * k) (k * (2 * p0 + 2))
        (f0kernel489 X0 (W0of X0) γ0) ≤
        (1 + εeq) ^ (k * (2 * p0 + 2)) := by
      rw [Sub436Prefix435.grid]
      show weightedExpect uniformWeight
          (fun xs : Fin (2 * k) → ↥X0 =>
            (gram492 X0 (W0of X0) γ0 xs) ^ (k * (2 * p0 + 2))) ≤
        (1 + εeq) ^ (k * (2 * p0 + 2))
      exact hAvg (2 * k) (Or.inr rfl) _
    refine le_trans hgrid ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-! ## §4. Dense pieces impossible — subsets of X0 and of 2X0 (halving) -/

/-- **Dense pieces in subsets of `X0` are impossible** at a produced
tuple (Sub535 Meshalkin + Freiman transfer + Sub518 evens, subset form). -/
theorem false_of_densePiece492_subset {kf N₀ : ℕ} [NeZero N₀]
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {A : Finset (ZMod N₀)} (hA : A ⊆ X''.image f)
    (hdense : DensePiece492 (k := kf) A) : False := by
  have hkf1 : 1 ≤ kf := (Sub518Evens.produced_chain489 hprod).2.2.2.2
  obtain ⟨a, d, hd0, hpts⟩ := exists_zmodAP_of_densePiece492 hkf1 hdense
  exact false_of_zmodAP492 hprod hf hd0 (fun j hj => hA (hpts j hj))

/-- **Dense pieces in subsets of `2X0` are impossible** at a produced
tuple: Meshalkin gives a ZMod AP of length `2kf` inside `2X0`; halving
each point (`halfW492`, `N` odd) gives a ZMod AP in `X0` — the halved
step `s` satisfies `s + s = d`, so `s ≠ 0` — contradicting evens via
Sub535 `false_of_zmodAP492`.  (In `ℤ` terms: an AP in the doubles has
all points even, hence even difference, and halves to an AP in `X''`.) -/
theorem false_of_densePieceW0of492_subset {kf N₀ : ℕ} [NeZero N₀]
    (hNodd : Odd N₀)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {A : Finset (ZMod N₀)} (hA : A ⊆ W0of (X''.image f))
    (hdense : DensePiece492 (k := kf) A) : False := by
  have hkf1 : 1 ≤ kf := (Sub518Evens.produced_chain489 hprod).2.2.2.2
  obtain ⟨a, d, hd0, hpts⟩ := exists_zmodAP_of_densePiece492 hkf1 hdense
  have hptsW : ∀ j < 2 * kf, a + j • d ∈ W0of (X''.image f) :=
    fun j hj => hA (hpts j hj)
  set u : ZMod N₀ := halfW492 hNodd a with hudef
  set v : ZMod N₀ := halfW492 hNodd (a + d) with hvdef
  set step : ZMod N₀ := v - u with hstepdef
  have huu : u + u = a := halfW492_add_self hNodd a
  have hvv : v + v = a + d := halfW492_add_self hNodd (a + d)
  have hstep2 : step + step = d := by
    have e : step + step = (v + v) - (u + u) := by
      rw [hstepdef]; abel
    rw [e, hvv, huu]; abel
  have hstepne : step ≠ 0 := by
    intro hs
    apply hd0
    have h := hstep2
    rw [hs] at h
    simpa using h.symm
  have htmem : ∀ j < 2 * kf, halfW492 hNodd (a + j • d) ∈ X''.image f :=
    fun j hj => halfW492_mem_of_mem_W0of hNodd (hptsW j hj)
  have htAP : ∀ j < 2 * kf, halfW492 hNodd (a + j • d) = u + j • step := by
    intro j _
    apply injective_add_self_of_odd hNodd
    show halfW492 hNodd (a + j • d) + halfW492 hNodd (a + j • d) =
      (u + j • step) + (u + j • step)
    rw [halfW492_add_self]
    have e : (u + j • step) + (u + j • step) = (u + u) + j • (step + step) := by
      rw [nsmul_add]; abel
    rw [e, huu, hstep2]
  exact false_of_zmodAP492 (a := u) (d := step) hprod hf hstepne
    (fun j hj => by
      rw [← htAP j hj]
      exact htmem j hj)

/-- **Bohr dense piece in `2X0` is impossible** at a produced tuple:
translates of Bohr sets supply the AP family (Sub535
`densePiece_of_bohr492` at `X0 := 2X0`), then halving + evens.  The
card hypothesis is `holes(2X0)·(2kf) < |starts|`; at starts = whole
piece, Sub535 `holes_count_lt492` converts density
`≥ 1 - 1/(16·kf·log(2kf))` into this card bound (`kf ≥ 2`). -/
theorem false_of_bohrDenseW0of492 {kf N₀ : ℕ} [NeZero N₀] (hNodd : Odd N₀)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {Γ : Finset (AddChar (ZMod N₀) ℂ)} {x0 : ZMod N₀} {ρ1 ρ2 ρbig : ℝ}
    (hρ2 : 0 ≤ ρ2) (hrad : ρ1 + (2 * (kf : ℝ)) * ρ2 ≤ ρbig)
    (hDne : ((bohrSet Γ ρ2) \ {0}).Nonempty)
    (hdense : (((bohrSet Γ ρbig).image (fun w => x0 + w)) \
        ((W0of (X''.image f)) ∩ (bohrSet Γ ρbig).image (fun w => x0 + w))).card *
        (2 * kf) <
      ((bohrSet Γ ρ1).image (fun w => x0 + w)).card) : False := by
  have hdense' : DensePiece492 (k := kf) (W0of (X''.image f)) :=
    densePiece_of_bohr492 hρ2 hrad hDne hdense
  exact false_of_densePieceW0of492_subset hNodd hprod hf
    (Finset.Subset.refl _) hdense'

/-! ## §5. Per-box KM interface: box averages, discNorm identity, interval -/

/-- **Box average of the edge density** `e(x,y) = 1_{2X0}(x+y)/γ0` over
`(X0 ∩ Q) × (X0 ∩ Q)` for a box `Q` (normalised by `γ0`, as in `f0`). -/
noncomputable def boxAvg492 {N : ℕ} (X0 : Finset (ZMod N)) (γ0 : ℝ)
    (Q : Finset (ZMod N)) : ℝ :=
  (∑ x ∈ X0 ∩ Q, ∑ y ∈ X0 ∩ Q,
      if x + y ∈ W0of X0 then γ0⁻¹ else 0) /
    (((X0 ∩ Q).card : ℝ) * ((X0 ∩ Q).card : ℝ))

/-- **Bohr box**: a translate of a Bohr set (`x0 + Bohr(Γ,ρ')` form). -/
noncomputable def bohrBox492 {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρ' : ℝ) (c : ZMod N) :
    Finset (ZMod N) :=
  (bohrSet Γ ρ').image (fun w => c + w)

/-- **PerBoxKM492** (per-box KM-shaped interface): at every Bohr scale
`ρ' ∈ [ρmin, ρmax]` and every centre `c` with `X0 ∩ Q` nonempty, either
the box×box edge average lies in `[1-εeq, 1+εeq]`, or `X0` (resp.
`2X0`) has a dense piece inside `Q` in the Sub535 `DensePiece492`
sense.  This is a named hypothesis, **not** proved here: the in-tree
KM dichotomy is in `ℤ^r` boxes and gives many-triples *lower* bounds
only (see header flags). -/
def PerBoxKM492 {k N : ℕ} [NeZero N] (X0 : Finset (ZMod N)) (γ0 εeq : ℝ)
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρmin ρmax : ℝ) : Prop :=
  ∀ ρ' : ℝ, ρmin ≤ ρ' → ρ' ≤ ρmax → ∀ c : ZMod N,
    (X0 ∩ bohrBox492 Γ ρ' c).Nonempty →
      ((1 - εeq ≤ boxAvg492 X0 γ0 (bohrBox492 Γ ρ' c) ∧
        boxAvg492 X0 γ0 (bohrBox492 Γ ρ' c) ≤ 1 + εeq) ∨
      DensePiece492 (k := k) (X0 ∩ bohrBox492 Γ ρ' c) ∨
      DensePiece492 (k := k) ((W0of X0) ∩ bohrBox492 Γ ρ' c))

/-- **Box average = discNorm442** under the same normalisation
`γ0 = |W0|/|B|` (`discNorm442 B W X' T` with `X' = T = X0 ∩ Q`). -/
theorem boxAvg492_eq_discNorm442 {N : ℕ} [NeZero N]
    {B X0 Q : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B.card : ℝ)) :
    boxAvg492 X0 γ0 Q =
      discNorm442 B (W0of X0) (X0 ∩ Q) (X0 ∩ Q) := by
  unfold boxAvg492 discNorm442
  rw [hγ0eq]

/-- **Per-box interval at a produced tuple**: modulo `PerBoxKM492`, the
two dense-piece branches are impossible (Meshalkin + halving + evens,
§4), so every Bohr box average at scales in `[ρmin,ρmax]` lies in
`[1-εeq, 1+εeq]`.  Note: this interval alone does **not** imply
`MomentKM492avg` (box×box average vs tuple slices, §2 obstruction);
see the `.md`. -/
theorem boxAvg_interval_of_perBoxKM492 {kf N₀ : ℕ} [NeZero N₀]
    (hNodd : Odd N₀)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {γ0 εeq : ℝ} {Γ : Finset (AddChar (ZMod N₀) ℂ)} {ρmin ρmax : ℝ}
    (hPer : PerBoxKM492 (k := kf) (X''.image f) γ0 εeq Γ ρmin ρmax)
    {ρ' : ℝ} (hρ1 : ρmin ≤ ρ') (hρ2 : ρ' ≤ ρmax) (c : ZMod N₀)
    (hne : ((X''.image f) ∩ bohrBox492 Γ ρ' c).Nonempty) :
    1 - εeq ≤ boxAvg492 (X''.image f) γ0 (bohrBox492 Γ ρ' c) ∧
      boxAvg492 (X''.image f) γ0 (bohrBox492 Γ ρ' c) ≤ 1 + εeq := by
  rcases hPer ρ' hρ1 hρ2 c hne with h | h | h
  · exact h
  · exact False.elim (false_of_densePiece492_subset hprod hf
      Finset.inter_subset_left h)
  · exact False.elim (false_of_densePieceW0of492_subset hNodd hprod hf
      Finset.inter_subset_left h)

/-- **Single-scale form at the produced Bohr radius**
`rho488 kf = ((kf:ℝ)^10)⁻¹` (Sub515 `rho488`): `PerBoxKM492` at
`ρmin = ρmax = rho488 kf` gives the interval at that scale.  In the
intended instantiation `Γ` is the Sub505 `Spec_{1/2}` basis with
`|Γ| ≤ 8000·log k + 24000` (Sub515 `exists_gamma488_produced`). -/
theorem boxAvg_interval_rho488_of_perBoxKM492 {kf N₀ : ℕ} [NeZero N₀]
    (hNodd : Odd N₀)
    {X Y Y0 Xp X'' : Finset ℤ} {d₀ : ℕ} {f : ℤ → ZMod N₀}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N₀)
      X Y Y0 Xp X'' d₀ f)
    (hf : IsAddFreimanIso 2 (↑X'' : Set ℤ) (↑(X''.image f) : Set (ZMod N₀)) f)
    {γ0 εeq : ℝ} {Γ : Finset (AddChar (ZMod N₀) ℂ)}
    (hPer : PerBoxKM492 (k := kf) (X''.image f) γ0 εeq Γ
      (rho488 kf) (rho488 kf)) (c : ZMod N₀)
    (hne : ((X''.image f) ∩ bohrBox492 Γ (rho488 kf) c).Nonempty) :
    1 - εeq ≤ boxAvg492 (X''.image f) γ0 (bohrBox492 Γ (rho488 kf) c) ∧
      boxAvg492 (X''.image f) γ0 (bohrBox492 Γ (rho488 kf) c) ≤ 1 + εeq :=
  boxAvg_interval_of_perBoxKM492 hNodd hprod hf hPer le_rfl le_rfl c hne

end

#print axioms gram492_eq_tupleCount_div
#print axioms momentKM492_iff_tuple492
#print axioms gram492_const_two
#print axioms gamma0_mul_ge_of_momentKM492_row
#print axioms not_momentKM492_of_small_gamma0
#print axioms mom489_of_MomentKM492
#print axioms momentKM492avg_of_momentKM492
#print axioms mom489_of_MomentKM492avg
#print axioms false_of_densePiece492_subset
#print axioms false_of_densePieceW0of492_subset
#print axioms false_of_bohrDenseW0of492
#print axioms boxAvg492_eq_discNorm442
#print axioms boxAvg_interval_of_perBoxKM492
#print axioms boxAvg_interval_rho488_of_perBoxKM492

end Erdos787Analytic.Sub536Moment
