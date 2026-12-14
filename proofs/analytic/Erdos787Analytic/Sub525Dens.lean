import Mathlib

/-!
# Sub490 — Dens490Minimal: the midpoint-averaged fibre statement

Scratch only: `C:\Temp\opencode\sub490_dens.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub525Dens`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub490_dens.lean`. No `sorry`.
Never edit `proofs/`.

There is no `sub490_row.*` in `C:\Temp\opencode` at the time of writing.
This file therefore takes ROW489/Dens489 from the companion Sub489 file
(`sub489_dom2.lean`, read in scratch): ROW489 is the pointwise row-count
bound `rowCount(x) ≥ γ0 (1 - 1/(9216k²)) |X0|`, and Dens489 is the
(marg)+(corr) equidistribution package proved there to imply ROW489.

## What is stated and proved here

* §1 (`Dens490Minimal490`): the weakest fibre decomposition that implies
  the Row count.  With `d` = fibre densities on the fibre-index set `ι`,
  `midFibre` = midpoint on `ι`, `mid` = midpoint on points, `Φ` = fibre map:
  - **FibreAvg490** (the averaged marginal): for every `x ∈ X0`,
    `Σ_{y∈X0} d(midFibre (Φx) (Φy)) ≥ γ0 (1-ε) |X0|`.
    This is `E_{μ_mid}[dens_S(fibre)] ≥ γ0(1-ε)` with
    `μ_mid` the midpoint-fibre distribution of the pairs `(x,y) ∈ {x}×X0`
    weighted by `P_{X0}(b) ∝ d_b`.
  - **WithinL1_490** (averaged within-fibre correlation, *not* per-fibre):
    `Σ_{y∈X0} |1_S(mid x y) - d(midFibre (Φx) (Φy))| ≤ ε₂ |X0|`.
  Theorem `rowCount_of_minimal490`: FibreAvg + WithinL1 give
  `rowCount(x) ≥ γ0(1-ε)|X0| - ε₂|X0|` for every `x ∈ X0` (pure
  triangle-inequality bookkeeping, no Fourier).
  `withinL1_of_l2_490` (Cauchy–Schwarz, `sq_sum_le_card_mul_sum_sq`):
  the `L²` form `Σ_y (1_S(mid x y) - d(midFibre))² ≤ ε₂²|X0|`
  (the sampler-facing form, cf. Sub504 `DefectAvg486`) implies WithinL1.
  `rowCount_ge_489style490`: under `γ0·ε + ε₂ ≤ γ0/(9216k²)` this is
  exactly the ROW489 count bound of Sub489Dom2.  The one-sided
  weakening `WithinPos490` (only `max(d - 1_S, 0)` charged) already
  suffices (`rowCount_of_fibre_oneSided490`), and WithinL1⇒WithinPos;
  `WithinPos490` is the weakest within clause used here.

* §2 (digit / fat-Cantor refutation): FibreAvg is **false** from the
  fibre densities alone.  On `Fin m → Fin 3` let `d` be the indicator of
  the digit set `∀ i, c i ≠ 1` (the fat-Cantor pattern `{0,2}^m`), and
  `midDigit` the digitwise average.  Then `γ0 = (2/3)^m`, while for
  `a0 = 0`: `E_{μ_mid} = 1/2^m`, ratio `E/γ0 = (3/4)^m → 0`.
  Theorem `not_dens490AvgAll_digit` (`m ≥ 2`, `ε = 1/4`): Dens490AvgAll
  fails.  Pointwise Dens490 also fails (`not_dens490Pointwise_digit`):
  a digit-`1` fibre has density `0 < γ0(1-ε)`.
  So any proof of Dens490Avg must use more than `d ∈ [0,1]` and its mean:
  Γ-adaptivity / the choice of the piece (centre and radius) / a
  sampler defect at the piece scale / hno-type inputs.  See the `.md`.

* §3 (within-fibre clause refutation): the *per-fibre* within clause
  `∀ x ∈ X0, ∀ b, #{y ∈ X0∩fibre_b : mid x y ∈ S}
     ≥ (1-ε) · dens_S(fibre_{midFibre(Φx)b}) · |X0∩fibre_b|`
  is false already on `ZMod 9` with `Φ = (val cast to ZMod 3)`,
  `S = X0 = {0,1,2}`, `mid x y = 5(x+y)`: at `x = 1`, `b = 2` the count
  is `0` (the only `y` is `2`, `mid 1 2 = 6 ∉ S`) but the predicted
  density is `1/3` (§3 theorem `withinFibre490_false_zmod9`).
  Averaged over `b` (WithinL1) the same example is harmless:
  row count `1`, predicted sum `1` (Python check recorded in the `.md`).

* §4 (sampler budget necessity, arithmetic form): the relative-`L²`
  sampler route needs `epsp² ≤ εeq² · α · αB'` (relative error
  `epsp²/(α αB') ≤ εeq²`), while the sampler lower bound is of the form
  `c ≤ epsp² · Dexp` with `Dexp ≤ L` forced by nonemptiness of the
  sample.  `sampler_necessary490` packages the necessary condition
  `c ≤ εeq² α αB' L`; at the produced scales of Sub471/Sub515
  (`α ≍ kf^{-724}` at the density floor, `αB'` exponentially small in
  `log²kf`, `L ≍ log|Bohr| ≍ kf^{13}`, `εeq ≍ kf^{-2}`) this fails by a
  huge margin — the sampler-L² route cannot supply Dens490Avg at the
  floor scale.  The scale arithmetic is in the `.md`; the lemma here is
  the exact conditional implication.

Pointwise Dens490 (all fibres) is also false in the tree's own ZMod 8
example (Sub510Fibre, `pointwise_fiber_lower_false487`): with
`γ = zmodChar 8 (-1)`, `S = {0,1,3,5,7}`, the even fibre has density
`1/4 < 5/16 = α/2` at `α = 5/8`, although `‖rel_S γ‖ = 3/5 ≥ 1/2`.
Note the correction recorded in the `.md`: the sets `{0,4}`, `{2,6}`
quoted in the assignment are fibres of the order-4 character `1 ↦ i`
(whose relative coefficient is `√2/5 < 1/2`, so it is not in
`Spec_{1/2}(S)`), not fibres of `γ = (-1)^·`; and relative to
`γ0 = dens_S(ker γ) = 1/4` the pointwise bound over `Φ(B0)` in that
example is not violated — the violation is against the global `α/2`,
i.e. it is the Sub507 `Equip486(i)` pointwise form that fails.
-/

open Finset

namespace Erdos787Analytic.Sub525Dens

noncomputable section
set_option maxHeartbeats 1000000

/-! ## §1. Dens490Minimal: FibreAvg + within-fibre correlation ⇒ Row count -/

variable {G ι : Type*} [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {Φ : G → ι} {midFibre : ι → ι → ι} {mid : G → G → G} {d : ι → ℝ}

/-- Indicator of `S`, as a real. -/
def ind490 (S : Finset G) (z : G) : ℝ := if z ∈ S then 1 else 0

/-- Row count (real form): `#{y ∈ X0 : mid x y ∈ S}`.  For the halving
midpoint on an odd-order group this is Sub489's
`rowCount489 X0 (2·X0) x` when `mid x y ∈ S ↔ mid x y ∈ X0`
(see `rowCount490_congr_target490`). -/
def rowCount490 (X0 S : Finset G) (mid : G → G → G) (x : G) : ℝ :=
  ∑ y ∈ X0, ind490 S (mid x y)

/-- The row count is the cast of the filtered cardinality. -/
theorem rowCount490_eq_card490 (X0 S : Finset G) (mid : G → G → G) (x : G) :
    rowCount490 X0 S mid x =
      (((X0.filter (fun y => mid x y ∈ S)).card : ℕ) : ℝ) := by
  unfold rowCount490 ind490
  rw [Finset.sum_boole]

/-- Changing the target `S` to `X0` does not change the row count when
the midpoint lands in `S` iff it lands in `X0` (the piece-coverage case:
`x, y ∈ x0 + Bohr(Γ,ρ)` forces `mid x y ∈ x0 + Bohr(Γ,ρ/2) ⊆ x0+Bohr(Γ,ρ)`,
so `mid x y ∈ S ↔ mid x y ∈ X0`). -/
theorem rowCount490_congr_target490 {X0 S : Finset G} {x : G}
    (h : ∀ y ∈ X0, mid x y ∈ S ↔ mid x y ∈ X0) :
    rowCount490 X0 S mid x = rowCount490 X0 X0 mid x := by
  unfold rowCount490 ind490
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hm : mid x y ∈ S
  · have hm2 : mid x y ∈ X0 := (h y hy).mp hm
    simp [hm, hm2]
  · have hm2 : mid x y ∉ X0 := fun hu => hm ((h y hy).mpr hu)
    simp [hm, hm2]

/-- Predicted row count from fibre densities: `Σ_{y∈X0} d(midFibre (Φx) (Φy))`. -/
def predSum490 (d : ι → ℝ) (Φ : G → ι) (midFibre : ι → ι → ι)
    (X0 : Finset G) (x : G) : ℝ :=
  ∑ y ∈ X0, d (midFibre (Φ x) (Φ y))

/-- **FibreAvg490** (averaged marginal clause of Dens490): for every
`x ∈ X0`, the predicted count `Σ_{y∈X0} dens_S(fibre_{(Φx+Φy)/2})`
is at least `γ0 (1-ε) |X0|`.  This is the midpoint-averaged form
`E_{μ_mid}[dens_S(fibre)] ≥ γ0 (1-ε)`, `μ_mid` being the distribution
of `midFibre (Φx) (Φy)` for `y ∈ X0` uniform
(equivalently `b ∼ P_{X0}`, `P_{X0}(b) ∝ d_b`, when `X0` is
fibre-equidistributed with weights `d`). -/
def FibreAvg490 (d : ι → ℝ) (Φ : G → ι) (midFibre : ι → ι → ι)
    (X0 : Finset G) (γ0 ε : ℝ) : Prop :=
  ∀ x ∈ X0, γ0 * (1 - ε) * (X0.card : ℝ) ≤ predSum490 d Φ midFibre X0 x

/-- **WithinL1_490** (averaged within-fibre correlation, L¹ form):
the actual midpoint indicators deviate from the fibre-density
predictions by at most `ε₂|X0|` in total over `y ∈ X0`.
This is the `b`-summed (averaged) form; the per-`b` form is false (§3). -/
def WithinL1_490 (d : ι → ℝ) (Φ : G → ι) (midFibre : ι → ι → ι)
    (mid : G → G → G) (X0 S : Finset G) (ε₂ : ℝ) : Prop :=
  ∀ x ∈ X0, ∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|
    ≤ ε₂ * (X0.card : ℝ)

/-- **WithinL2_490** (sampler-facing L² form of the within-fibre clause):
`Σ_{y∈X0} (1_S(mid x y) - dens_S(mid-fibre))² ≤ ε₂² |X0|`. -/
def WithinL2_490 (d : ι → ℝ) (Φ : G → ι) (midFibre : ι → ι → ι)
    (mid : G → G → G) (X0 S : Finset G) (ε₂ : ℝ) : Prop :=
  ∀ x ∈ X0, ∑ y ∈ X0, (ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))) ^ 2
    ≤ ε₂ ^ 2 * (X0.card : ℝ)

/-- **Dens490Minimal490**: FibreAvg490 at relative error `ε` plus
WithinL1_490 at error `ε₂`.  This is the weakest fibre decomposition
implying the Row count (theorem `rowCount_of_minimal490`); the two
clauses are exactly the fibre-scale analogues of Dens489's (marg) and
(corr) in Sub489Dom2. -/
def Dens490Minimal490 (d : ι → ℝ) (Φ : G → ι) (midFibre : ι → ι → ι)
    (mid : G → G → G) (X0 S : Finset G) (γ0 ε ε₂ : ℝ) : Prop :=
  FibreAvg490 d Φ midFibre X0 γ0 ε ∧ WithinL1_490 d Φ midFibre mid X0 S ε₂

/-- **Row count from Dens490Minimal** (triangle bookkeeping):
`γ0(1-ε)|X0| - ε₂|X0| ≤ rowCount(x)` for every `x ∈ X0`. -/
theorem rowCount_of_minimal490 {X0 S : Finset G} {γ0 ε ε₂ : ℝ}
    (hF : FibreAvg490 d Φ midFibre X0 γ0 ε)
    (hW : WithinL1_490 d Φ midFibre mid X0 S ε₂) :
    ∀ x ∈ X0, γ0 * (1 - ε) * (X0.card : ℝ) - ε₂ * (X0.card : ℝ)
      ≤ rowCount490 X0 S mid x := by
  intro x hx
  have hterm : predSum490 d Φ midFibre X0 x
      - ∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|
      ≤ rowCount490 X0 S mid x := by
    have h1 : predSum490 d Φ midFibre X0 x
        - ∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|
        = ∑ y ∈ X0, (d (midFibre (Φ x) (Φ y))
            - |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|) := by
      rw [Finset.sum_sub_distrib]
      rfl
    rw [h1]
    unfold rowCount490
    apply Finset.sum_le_sum
    intro y _
    have hneg := neg_le_abs (ind490 S (mid x y) - d (midFibre (Φ x) (Φ y)))
    linarith
  have hFx := hF x hx
  have hWx := hW x hx
  linarith

/-- **WithinL2 ⇒ WithinL1** (Cauchy–Schwarz): the sampler-facing L²
within-fibre clause implies the averaged L¹ clause, same constant. -/
theorem withinL1_of_l2_490 {X0 S : Finset G} {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hL2 : WithinL2_490 d Φ midFibre mid X0 S ε₂) :
    WithinL1_490 d Φ midFibre mid X0 S ε₂ := by
  intro x hx
  have hcs := sq_sum_le_card_mul_sum_sq (s := X0)
    (f := fun y => |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|)
  have hsq2 : (∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|) ^ 2
      ≤ (#X0 : ℝ) * ∑ y ∈ X0,
          (ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))) ^ 2 := by
    have heq : (∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|) ^ 2
        = (∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|) ^ 2 := rfl
    refine le_trans hcs ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro y _
    rw [sq_abs]
  have hsq : (∑ y ∈ X0, |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))|) ^ 2
      ≤ (ε₂ * (X0.card : ℝ)) ^ 2 := by
    refine le_trans hsq2 ?_
    have hle := mul_le_mul_of_nonneg_left (hL2 x hx)
      (Nat.cast_nonneg ((X0.card : ℕ)))
    have heq : (ε₂ * (X0.card : ℝ)) ^ 2
        = (X0.card : ℝ) * (ε₂ ^ 2 * (X0.card : ℝ)) := by ring
    rw [heq]
    exact hle
  have habs := abs_le_of_sq_le_sq hsq
    (mul_nonneg hε₂ (Nat.cast_nonneg _))
  have hnn : 0 ≤ ∑ y ∈ X0,
      |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))| :=
    Finset.sum_nonneg fun y _ => abs_nonneg _
  rw [abs_of_nonneg hnn] at habs
  exact habs

/-- **Row count from FibreAvg + WithinL2** (the sampler-facing package):
`γ0(1-ε)|X0| - ε₂|X0| ≤ rowCount(x)` for every `x ∈ X0`. -/
theorem rowCount_of_fibre_l2_490 {X0 S : Finset G} {γ0 ε ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hF : FibreAvg490 d Φ midFibre X0 γ0 ε)
    (hL2 : WithinL2_490 d Φ midFibre mid X0 S ε₂) :
    ∀ x ∈ X0, γ0 * (1 - ε) * (X0.card : ℝ) - ε₂ * (X0.card : ℝ)
      ≤ rowCount490 X0 S mid x :=
  rowCount_of_minimal490 hF (withinL1_of_l2_490 hε₂ hL2)

/-- **ROW489-style count**: under `γ0·ε + ε₂ ≤ γ0/(9216k²)` the
Dens490Minimal bound is at least the Sub489 ROW489 count
`γ0 (1 - 1/(9216k²)) |X0|`. -/
theorem rowCount_ge_489style490 {X0 S : Finset G} {γ0 ε ε₂ : ℝ} {k : ℕ}
    (hF : FibreAvg490 d Φ midFibre X0 γ0 ε)
    (hW : WithinL1_490 d Φ midFibre mid X0 S ε₂)
    (hε : γ0 * ε + ε₂ ≤ γ0 / (9216 * (k : ℝ) ^ 2)) :
    ∀ x ∈ X0, γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ)
      ≤ rowCount490 X0 S mid x := by
  intro x hx
  have hmain := rowCount_of_minimal490 hF hW x hx
  have hmul := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (X0.card))
  have heq : γ0 * (X0.card : ℝ)
        - γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ)
      = (γ0 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by ring
  have heq2 : γ0 * (1 - ε) * (X0.card : ℝ) - ε₂ * (X0.card : ℝ)
      = γ0 * (X0.card : ℝ) - (γ0 * ε + ε₂) * (X0.card : ℝ) := by ring
  linarith [hmain, hmul, heq, heq2]

/-- **WithinPos490** (one-sided averaged within-fibre clause, the
weakest form needed): only the *positive* deviation of the fibre
prediction above the actual indicator is charged,
`Σ_{y∈X0} max(d(mid-fibre) - 1_S(mid x y), 0) ≤ ε₂|X0|`.
WithinL1 (hence WithinL2, hence a sampler L² defect) implies it;
Row needs no more: the prediction can only lose `ε₂|X0|` against
the actual row count. -/
def WithinPos490 (d : ι → ℝ) (Φ : G → ι) (midFibre : ι → ι → ι)
    (mid : G → G → G) (X0 S : Finset G) (ε₂ : ℝ) : Prop :=
  ∀ x ∈ X0, ∑ y ∈ X0,
      max (d (midFibre (Φ x) (Φ y)) - ind490 S (mid x y)) 0
    ≤ ε₂ * (X0.card : ℝ)

/-- WithinL1 implies the one-sided clause (termwise, `max (d-ind) 0 ≤ |ind-d|`). -/
theorem withinPos_of_L1_490 {X0 S : Finset G} {ε₂ : ℝ}
    (hW : WithinL1_490 d Φ midFibre mid X0 S ε₂) :
    WithinPos490 d Φ midFibre mid X0 S ε₂ := by
  intro x hx
  refine le_trans ?_ (hW x hx)
  apply Finset.sum_le_sum
  intro y _
  have hneg := neg_le_abs (ind490 S (mid x y) - d (midFibre (Φ x) (Φ y)))
  have hnn : (0 : ℝ) ≤ |ind490 S (mid x y) - d (midFibre (Φ x) (Φ y))| :=
    abs_nonneg _
  apply max_le _ hnn
  linarith

/-- **Row count from FibreAvg + one-sided within clause** (minimal package):
`γ0(1-ε)|X0| - ε₂|X0| ≤ rowCount(x)` for every `x ∈ X0`. -/
theorem rowCount_of_fibre_oneSided490 {X0 S : Finset G} {γ0 ε ε₂ : ℝ}
    (hF : FibreAvg490 d Φ midFibre X0 γ0 ε)
    (hW : WithinPos490 d Φ midFibre mid X0 S ε₂) :
    ∀ x ∈ X0, γ0 * (1 - ε) * (X0.card : ℝ) - ε₂ * (X0.card : ℝ)
      ≤ rowCount490 X0 S mid x := by
  intro x hx
  have hterm : predSum490 d Φ midFibre X0 x
      - ∑ y ∈ X0, max (d (midFibre (Φ x) (Φ y)) - ind490 S (mid x y)) 0
      ≤ rowCount490 X0 S mid x := by
    have h1 : predSum490 d Φ midFibre X0 x
        - ∑ y ∈ X0, max (d (midFibre (Φ x) (Φ y)) - ind490 S (mid x y)) 0
        = ∑ y ∈ X0, (d (midFibre (Φ x) (Φ y))
            - max (d (midFibre (Φ x) (Φ y)) - ind490 S (mid x y)) 0) := by
      rw [Finset.sum_sub_distrib]
      rfl
    rw [h1]
    unfold rowCount490
    apply Finset.sum_le_sum
    intro y _
    have hmax := le_max_left (d (midFibre (Φ x) (Φ y)) - ind490 S (mid x y)) (0 : ℝ)
    linarith
  have hFx := hF x hx
  have hWx := hW x hx
  linarith

/-! ## §2. Digit (fat-Cantor) refutation of Dens490Avg from densities alone -/

/-- Pointwise Dens490 (all fibres): `∀ a, γ0 (1-ε) ≤ d a`. -/
def Dens490Pointwise490 {κ : Type*} [Fintype κ] (d : κ → ℝ) (γ0 ε : ℝ) : Prop :=
  ∀ a, γ0 * (1 - ε) ≤ d a

/-- Averaged Dens490 over all fixed base fibres `a0`
(the `E_{μ_mid}` form with `P(b) ∝ d_b`):
`∀ a0, γ0 (1-ε) ≤ (Σ_b d b · d (mid a0 b)) / (Σ_b d b)`. -/
def Dens490AvgAll490 {κ : Type*} [Fintype κ] (d : κ → ℝ) (mid : κ → κ → κ)
    (γ0 ε : ℝ) : Prop :=
  ∀ a0, γ0 * (1 - ε) ≤ (∑ b, d b * d (mid a0 b)) / (∑ b, d b)

/-- Digitwise midpoint on `(Fin 3)^m` (values in `{0,1,2}`, natural
division; exact on pairs from the support `{0,2}`). -/
def midDigit490 {m : ℕ} (a b : Fin m → Fin 3) : Fin m → Fin 3 :=
  fun i => ⟨((a i).val + (b i).val) / 2, by
    have ha := (a i).isLt
    have hb := (b i).isLt
    omega⟩

/-- Fat-Cantor fibre density: `1` iff no digit equals `1` (support `{0,2}^m`). -/
def densDigit490 {m : ℕ} (c : Fin m → Fin 3) : ℝ :=
  if ∀ i, c i ≠ 1 then 1 else 0

/-- Mean of the digit densities: `γ0 = (2/3)^m`. -/
def gammaDigit490 (m : ℕ) : ℝ :=
  (∑ c : Fin m → Fin 3, densDigit490 c)
    / ((Fintype.card (Fin m → Fin 3) : ℕ) : ℝ)

theorem densDigit490_nonneg {m : ℕ} (c : Fin m → Fin 3) : 0 ≤ densDigit490 c := by
  unfold densDigit490
  split_ifs <;> norm_num

theorem densDigit490_le_one {m : ℕ} (c : Fin m → Fin 3) : densDigit490 c ≤ 1 := by
  unfold densDigit490
  split_ifs <;> norm_num

theorem densDigit490_eq_prod {m : ℕ} (c : Fin m → Fin 3) :
    densDigit490 c = ∏ i, (if c i ≠ 1 then (1 : ℝ) else 0) := by
  unfold densDigit490
  by_cases hall : ∀ i, c i ≠ 1
  · rw [if_pos hall]
    exact (Finset.prod_eq_one fun i _ => if_pos (hall i)).symm
  · rw [if_neg hall]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

theorem sum_densDigit490 (m : ℕ) :
    ∑ c : Fin m → Fin 3, densDigit490 c = (2 : ℝ) ^ m := by
  have hinner : ∀ _i : Fin m,
      ∑ v : Fin 3, (if v ≠ 1 then (1 : ℝ) else 0) = 2 := by
    intro _
    rw [Fin.sum_univ_three]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [h01, h21]
  have huniv : (Finset.univ : Finset (Fin m → Fin 3))
      = Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin 3))) :=
    Fintype.piFinset_univ.symm
  calc ∑ c : Fin m → Fin 3, densDigit490 c
      = ∑ c ∈ Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin 3))),
          ∏ i, (if c i ≠ 1 then (1 : ℝ) else 0) := by
        rw [← huniv]
        exact Finset.sum_congr rfl fun c _ => densDigit490_eq_prod c
    _ = ∏ _i : Fin m, ∑ v : Fin 3, (if v ≠ 1 then (1 : ℝ) else 0) :=
        Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 3))
          (fun _ v => if v ≠ 1 then (1 : ℝ) else 0)
    _ = ∏ _i : Fin m, (2 : ℝ) := Finset.prod_congr rfl fun i _ => hinner i
    _ = (2 : ℝ) ^ m := by simp

theorem card_digit490 (m : ℕ) :
    Fintype.card (Fin m → Fin 3) = 3 ^ m := by simp

theorem gammaDigit490_eq (m : ℕ) :
    gammaDigit490 m = (2 : ℝ) ^ m / (3 : ℝ) ^ m := by
  unfold gammaDigit490
  rw [sum_densDigit490, card_digit490]
  push_cast
  rfl

theorem gammaDigit490_pos (m : ℕ) : 0 < gammaDigit490 m := by
  rw [gammaDigit490_eq]
  positivity

theorem midDigit490_zero_zero {m : ℕ} :
    midDigit490 (0 : Fin m → Fin 3) (0 : Fin m → Fin 3) = 0 := by
  funext i
  apply Fin.ext
  simp [midDigit490]

theorem densDigit490_zero {m : ℕ} : densDigit490 (0 : Fin m → Fin 3) = 1 := by
  unfold densDigit490
  rw [if_pos]
  intro i
  simp only [Pi.zero_apply]
  decide

/-- The numerator of the midpoint average at `a0 = 0` is `1`: only
`b = 0` contributes, since for `b ∈ {0,2}^m` nonzero some digit of
`midDigit 0 b` equals `1`, hence has density `0`. -/
theorem sum_densDigit_mid_zero490 (m : ℕ) :
    ∑ b : Fin m → Fin 3,
      densDigit490 b * densDigit490 (midDigit490 (0 : Fin m → Fin 3) b) = 1 := by
  have hterm : ∀ b : Fin m → Fin 3,
      densDigit490 b * densDigit490 (midDigit490 (0 : Fin m → Fin 3) b)
        = if b = 0 then (1 : ℝ) else 0 := by
    intro b
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl, midDigit490_zero_zero, densDigit490_zero]
      norm_num
    · rw [if_neg hb]
      have hex : ∃ i, b i ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hb
        funext i
        simpa using hcon i
      obtain ⟨i, hi⟩ := hex
      by_cases h1 : b i = 1
      · have hnot : ¬ ∀ j, b j ≠ 1 := fun hall => hall i h1
        have hd0 : densDigit490 b = 0 := by
          unfold densDigit490
          rw [if_neg hnot]
        rw [hd0, zero_mul]
      · have hval : (b i).val = 2 := by
          have hlt := (b i).isLt
          have hv0 : (b i).val ≠ 0 := by
            intro hv
            apply hi
            apply Fin.ext
            simp [hv]
          have hv1 : (b i).val ≠ 1 := by
            intro hv
            apply h1
            apply Fin.ext
            simp [hv]
          omega
        have hmid : midDigit490 (0 : Fin m → Fin 3) b i = 1 := by
          apply Fin.ext
          show ((midDigit490 (0 : Fin m → Fin 3) b i).val) = (1 : Fin 3).val
          simp [midDigit490, hval]
        have hnot : ¬ ∀ j, midDigit490 (0 : Fin m → Fin 3) b j ≠ 1 :=
          fun hall => hall i hmid
        have hd0 : densDigit490 (midDigit490 (0 : Fin m → Fin 3) b) = 0 := by
          unfold densDigit490
          rw [if_neg hnot]
        rw [hd0, mul_zero]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  simp

theorem midAvgDigit490_zero (m : ℕ) :
    (∑ b : Fin m → Fin 3,
        densDigit490 b * densDigit490 (midDigit490 (0 : Fin m → Fin 3) b))
      / (∑ b : Fin m → Fin 3, densDigit490 b) = 1 / (2 : ℝ) ^ m := by
  rw [sum_densDigit_mid_zero490, sum_densDigit490]

/-- **Dens490Avg is false from densities alone.**  For the fat-Cantor
densities on `(Fin 3)^m`, `m ≥ 2`, at `a0 = 0`:
`E_{μ_mid} = 1/2^m < (3/4)·(2/3)^m = γ0 (1 - 1/4)`,
since `E/γ0 = (3/4)^m ≤ 9/16 < 3/4`. -/
theorem not_dens490AvgAll_digit {m : ℕ} (hm : 2 ≤ m) :
    ¬ Dens490AvgAll490 (@densDigit490 m) (@midDigit490 m)
      (gammaDigit490 m) (1 / 4) := by
  intro h
  have h0 := h 0
  rw [gammaDigit490_eq, midAvgDigit490_zero] at h0
  have hpow : (16 : ℝ) / 9 ≤ (4 / 3) ^ m := by
    calc (16 : ℝ) / 9 = (4 / 3) ^ 2 := by norm_num
      _ ≤ (4 / 3) ^ m :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) hm
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ m := pow_pos (by norm_num) m
  have heq : ((2 : ℝ) ^ m / (3 : ℝ) ^ m) * (1 - 1 / 4)
      = (1 / (2 : ℝ) ^ m) * ((3 / 4) * (4 / 3) ^ m) := by
    rw [div_pow]
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    field_simp
    ring
  have hge : (4 : ℝ) / 3 ≤ (3 / 4) * (4 / 3) ^ m := by
    have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3 / 4)
    norm_num at hmul ⊢
    linarith
  have hposinv : (0 : ℝ) < 1 / (2 : ℝ) ^ m := one_div_pos.mpr hpos2
  have hkey : (1 : ℝ) / (2 : ℝ) ^ m
      < ((2 : ℝ) ^ m / (3 : ℝ) ^ m) * (1 - 1 / 4) := by
    rw [heq]
    calc (1 : ℝ) / (2 : ℝ) ^ m = (1 / (2 : ℝ) ^ m) * 1 := by ring
      _ < (1 / (2 : ℝ) ^ m) * (4 / 3) :=
          mul_lt_mul_of_pos_left (by norm_num) hposinv
      _ ≤ (1 / (2 : ℝ) ^ m) * ((3 / 4) * (4 / 3) ^ m) :=
          mul_le_mul_of_nonneg_left hge hposinv.le
  linarith [h0, hkey]

/-- **Pointwise Dens490 is false** for the same densities: the
constant-`1` digit fibre has density `0 < γ0 (1 - 1/4)`. -/
theorem not_dens490Pointwise_digit {m : ℕ} (hm : 1 ≤ m) :
    ¬ Dens490Pointwise490 (@densDigit490 m) (gammaDigit490 m) (1 / 4) := by
  intro h
  have hdens : densDigit490 (fun _ : Fin m => (1 : Fin 3)) = 0 := by
    unfold densDigit490
    rw [if_neg]
    intro hall
    exact hall ⟨0, by omega⟩ rfl
  have hspec := h (fun _ : Fin m => (1 : Fin 3))
  rw [hdens] at hspec
  have hmul : 0 < gammaDigit490 m * (1 - 1 / 4 : ℝ) :=
    mul_pos (gammaDigit490_pos m) (by norm_num)
  linarith

/-! ## §3. Per-fibre within clause is false (ZMod 9) -/

/-- Fibre of `Φ` at the index `a`. -/
def fibre490 (Φ : G → ι) (a : ι) : Finset G :=
  Finset.univ.filter (fun t => Φ t = a)

/-- Density of `S` in the fibre at `a`. -/
noncomputable def fibreDens490 (Φ : G → ι) (S : Finset G) (a : ι) : ℝ :=
  (((fibre490 Φ a).filter (fun t => t ∈ S)).card : ℝ)
    / ((fibre490 Φ a).card : ℝ)

/-- Count of `y ∈ X0` in fibre `b` with midpoint in `S`. -/
def withinCount490 (Φ : G → ι) (mid : G → G → G) (X0 S : Finset G)
    (x : G) (b : ι) : ℕ :=
  (X0.filter (fun y => Φ y = b ∧ mid x y ∈ S)).card

/-- **Per-fibre within clause** (the false strengthening):
for every `x ∈ X0` and every fibre `b`,
`#{y ∈ X0∩fibre_b : mid x y ∈ S} ≥ (1-ε) · dens_S(fibre_{midFibre (Φx) b}) · |X0∩fibre_b|`. -/
noncomputable def WithinFibre490 (Φ : G → ι) (mid : G → G → G)
    (midFibre : ι → ι → ι) (X0 S : Finset G) (ε : ℝ) : Prop :=
  ∀ x ∈ X0, ∀ b, (1 - ε) * fibreDens490 Φ S (midFibre (Φ x) b)
      * ((X0.filter (fun y => Φ y = b)).card : ℝ)
    ≤ (withinCount490 Φ mid X0 S x b : ℝ)

/-- The mod-3 fibre map on `ZMod 9`. -/
def phi9 (t : ZMod 9) : ZMod 3 := (t.val : ZMod 3)

/-- Halving midpoint on `ZMod 9` (`2⁻¹ = 5`). -/
def mid9 (x y : ZMod 9) : ZMod 9 := 5 * (x + y)

/-- Induced midpoint on `ZMod 3` fibres. -/
def midFibre9 (a b : ZMod 3) : ZMod 3 := 5 * (a + b)

theorem phi9_mid9_compat490 :
    ∀ x y : ZMod 9, phi9 (mid9 x y) = midFibre9 (phi9 x) (phi9 y) := by
  decide

/-- **The per-fibre within clause is false.**  On `ZMod 9` with
`S = X0 = {0,1,2}`, at `x = 1`, `b = 2`: `X0 ∩ fibre_2 = {2}`,
`mid9 1 2 = 6 ∉ S`, so the count is `0`; but the midpoint fibre is
`fibre_0 = {0,3,6}` with `dens_S = 1/3`, so the clause predicts
`(1-1/2)·(1/3)·1 = 1/6 > 0`. -/
theorem withinFibre490_false_zmod9 :
    ¬ WithinFibre490 phi9 mid9 midFibre9 ({0, 1, 2} : Finset (ZMod 9))
      ({0, 1, 2} : Finset (ZMod 9)) (1 / 2) := by
  intro h
  have hspec := h 1 (by decide) 2
  have cfib : (fibre490 phi9 (midFibre9 (phi9 1) 2)).card = 3 := by decide
  have cS : ((fibre490 phi9 (midFibre9 (phi9 1) 2)).filter
      (fun t => t ∈ ({0, 1, 2} : Finset (ZMod 9)))).card = 1 := by decide
  have cX : (({0, 1, 2} : Finset (ZMod 9)).filter
      (fun y => phi9 y = 2)).card = 1 := by decide
  have ccount : withinCount490 phi9 mid9 ({0, 1, 2} : Finset (ZMod 9))
      ({0, 1, 2} : Finset (ZMod 9)) 1 2 = 0 := by decide
  have hdens : fibreDens490 phi9 ({0, 1, 2} : Finset (ZMod 9))
      (midFibre9 (phi9 1) 2) = 1 / 3 := by
    unfold fibreDens490
    rw [cS, cfib]
    norm_num
  rw [hdens, cX, ccount] at hspec
  norm_num at hspec

/-! ## §4. Sampler budget necessity (arithmetic form) -/

/-- **Sampler necessity.**  If a relative-`L²` sampler argument needs
`epsp² ≤ εeq² · α · αB'` (relative error `epsp²/(α αB') ≤ εeq²`) and
the sampler lower bound is `c ≤ epsp² · Dexp` with `0 < Dexp ≤ L`
(`Dexp ≤ L` is forced by nonemptiness of a sample of density
`exp(-Dexp)` inside a region of log-size `L`), then necessarily
`c ≤ εeq² · α · αB' · L`.  At produced scales with `α` at its floor
`≍ kf^{-724}`, `αB'` exponentially small in `log² kf`, `L ≍ kf^{13}`
and `εeq ≍ kf^{-2}`, the right side is `≪ c` (any fixed polynomial
constant): the pure sampler-L² route to Dens490Avg is over budget.
See the `.md` for the scale computation and its hypotheses. -/
theorem sampler_necessary490 {c D L epsp2 ε α αB : ℝ}
    (hDpos : 0 < D) (hDL : D ≤ L) (hα : 0 ≤ α) (hαB : 0 ≤ αB)
    (hsampler : c ≤ epsp2 * D) (hneed : epsp2 ≤ ε ^ 2 * α * αB) :
    c ≤ ε ^ 2 * α * αB * L := by
  have hnn : 0 ≤ ε ^ 2 * α * αB :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) hα) hαB
  calc c ≤ epsp2 * D := hsampler
    _ ≤ (ε ^ 2 * α * αB) * D := mul_le_mul_of_nonneg_right hneed hDpos.le
    _ ≤ (ε ^ 2 * α * αB) * L := mul_le_mul_of_nonneg_left hDL hnn
    _ = ε ^ 2 * α * αB * L := by ring

#print axioms rowCount_of_minimal490
#print axioms withinL1_of_l2_490
#print axioms rowCount_of_fibre_l2_490
#print axioms rowCount_ge_489style490
#print axioms withinPos_of_L1_490
#print axioms rowCount_of_fibre_oneSided490
#print axioms not_dens490AvgAll_digit
#print axioms not_dens490Pointwise_digit
#print axioms withinFibre490_false_zmod9
#print axioms sampler_necessary490

end

end Erdos787Analytic.Sub525Dens
