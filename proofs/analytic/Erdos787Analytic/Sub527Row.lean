import Erdos787Analytic.Sub519Dom2
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub438Trim
import Erdos787Analytic.CoordinateFibers
import Erdos787Analytic.GraphCount

/-!
# Sub490 — Row489 + Moment489 from fibre equidistribution (`Dens490`)

Scratch only: `C:\Temp\opencode\sub490_row.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub527Row`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub490_row.lean` (retry once). No `sorry`.
Never edit `proofs/`.

## Setup (verbatim in-tree objects)

Same-centre setup of Sub519Dom2 (`Sub519Dom2.lean`): one centre `x0`,
`B0 = Bohr(Γ,ρ)`, `X0 = S ∩ B0` (`piece488`), `W0 = 2·X0`
(`W0of X0`, doubles image), `γ0 = |W0|/|B0|` (`gamma0of B0 X0`; for odd
`N`, `|W0| = |X0|`, so `γ0 = |X0|/|B0|`).  The Sub519 kernel is
`f0kernel489 X0 W0 γ0 x y = 1_{W0}(x+y)/γ0`, `Row489` is its pointwise
row test `∀ x ∈ X0, 𝔼_y f0 x y ≥ 1 - 1/(9216k²)`, and `Mom489` is the
C2/G2k pair of `uniformGridRawMoment` bounds of Sub441 `two_sided438`.

Fix a character family `γ : Fin r → AddChar (ZMod N) ℂ` and
`Φ = coordMap γ`.  Fibres are `F_a = Φ⁻¹(a)`
(`fibre490 γ a = univ.filter (Φ · = a)`), `fibreIn490 γ X0 a = X0 ∩ F_a`,
and `densS490 γ S a = |S ∩ F_a| / |F_a|`.  Since `B0` is a Bohr set for
`Γ = univ.image γ`, `B0` is `Φ`-measurable (a union of fibres), so for
`a ∈ Φ(B0)`, `X0 ∩ F_a = S ∩ F_a` and `dens_{X0}(a) = dens_S(a) =: d_a`;
`γ0` is the average of `d_a` over `Φ(B0)` (all fibres have the same
cardinality, `card_fiber_eq_card_ker`).  Midpoints use the unique
halving in `ZMod N` for odd `N`: `midZ490 hNodd x y` is the unique `z`
with `z + z = x + y` (doubling is bijective, `injective_add_self_of_odd`),
and `Φ(mid x y)` is the `(a+b)/2` fibre of the brief (the unique element
of the odd-order subgroup `Im Φ ⊆ (S¹)^r` whose double is `a+b`).

## The hypothesis `Dens490` (named, not derived here)

`Dens490` is the conjunction of exactly the three clauses the proofs
below consume, with relative error `εeq`:

1. **Fibre densities** (`dens`): for every `a ∈ Φ(B0)`,
   `γ0(1-εeq) ≤ d_a ≤ γ0(1+εeq)`.
2. **Within-fibre midpoint correlation** (`corr`): for every `x ∈ X0`
   and every fibre `b` meeting `X0`, there is a midpoint fibre `c`
   (constant `Φ(mid x y) = c` over `y ∈ X0 ∩ F_b`, with `c ∈ Φ(B0)`,
   `d_c ≥ γ0(1-εeq)`) such that
   `#{y ∈ X0 ∩ F_b : mid x y ∈ X0} ≥ (1-εeq) · d_c · |X0 ∩ F_b|`.
   This is the brief's within-fibre clause; substituting the fibre
   density lower bound `d_c ≥ γ0(1-εeq)` gives the collapsed form used
   in the fibre sum of §2.  (Deriving `corr` from sampler equidistribution
   is the separate agent's task; Sub520 shows marginal densities alone
   do **not** give it — the `√N` obstruction — so it is kept as the
   correlation hypothesis, exactly as Dens489's (corr) clause in Sub519.)
3. **Tuple midpoint correlation** (`tuple`): for `m = 2` and `m = 2k`,
   every tuple `xs : Fin m → X0` has
   `#{y ∈ X0 : ∀ i, mid (xs i) y ∈ X0} ≤ (1+εeq) γ0^m |X0|`.
   Equivalently the Gram quantities `𝔼_y ∏_{i<m} f0 (xs i) y ≤ 1+εeq`.
   This joint (order-`m`) form is what the grid-moment Fubini in §4
   consumes; clause 2 is its order-1 lower-bound analogue.  Pairwise
   (order-1) information alone does **not** bound the order-`2k` grid
   product (see the `.md`), so the tuple clause is stated explicitly
   rather than hidden.

Explicit error budget used throughout:
`0 ≤ εeq ≤ 1/(10000 · 9216k²)` (`eps_budget490`), whence
`εeq ≤ 1`, `2εeq ≤ 1/(9216k²)` and `(9216k²)·εeq ≤ 1/10000 ≤ log 2`.

## What is proved

* §1 (`midZ490`): unique halving for odd `N`;
  `x + y ∈ W0of X0 ↔ midZ490 hNodd x y ∈ X0`.
* §2 (Row): `rowCount490_ge_of_dens490` — physical double counting over
  fibres: `rowCount(x) = Σ_b #{y ∈ X0∩F_b : mid x y ∈ X0}` and clause 2
  plus the fibre-density lower bound give each summand
  `≥ γ0(1-εeq)²|X0∩F_b|`; summing over the fibre partition of `X0`,
  `rowCount(x) ≥ γ0(1-εeq)²|X0|` for **every** `x ∈ X0`.  Hence
  `row489_of_dens490490`: pointwise Sub519 `Row489` (via
  `row489_of_count489`).  This is stronger than the kept-mass form.
* §3 (kept mass / trim / discNorm): `kept490` is all of `X0` under
  Row489 (`kept490_eq_of_row489`, card `≥ (1-η)|X0|` with
  `η = 1/(10000·9216k²)`); the `rowMean438` form for `kernel455` on
  constant families (`rowMean438_const490`); the kept branch of
  Sub438Trim `trim438_spec438` (`trim_kept490` — correction: there is
  no `trim488_of_row488` in Sub519; the trim interface is
  `Sub438Trim.trim438_spec438`); and the averaged form
  `discNorm442 B0 (2X0) X0 X0 ≥ 1 - 1/(9216k²)`
  (`discNorm490_ge_of_dens490`, via the exact identity
  `discNorm442 = average row mean`, `discNorm442_eq_avg490`), plus the
  Sub446 Fourier identity wrapper (`discNorm442_fourier490`, quoting
  `discNorm442_eq442`).  Flag: `discNorm ≥ 1-1/d` is the *average* row
  statement; it is implied by, but not equivalent to, pointwise Row489.
* §4 (Moments): `gram490_le` rewrites the Gram expectation
  `𝔼_y ∏_{i<m} f0 (xs i) y` as the tuple midpoint count divided by
  `γ0^m|X0|`, so clause 3 gives `≤ 1+εeq`.  Then
  `uniformGridRawMoment_le490`: by transposition
  (`uniformGridRawMoment_transpose`) and the source-block form
  (`uniformGridRawMoment_eq_source_block`),
  `uniformGridRawMoment r p' f0 = 𝔼_{xs} (Gram(xs))^{p'} ≤ (1+εeq)^{p'}`
  for `r = m ∈ {2, 2k}`.  With the budget, `(1+εeq)^{9216k²(p+1)} ≤ 2^{p+1}`
  (via `1+ε ≤ e^ε`) and `(1+εeq)^{kp} ≤ 2^{kp}`; choosing any even
  `p ≥ 2` with `((4·(2/α))^k)^3 ≤ 2^p` gives Sub519 `Mom489`
  (`mom489_of_dens490490`).
* §5: `sameCentre_dom490_of_dens490` feeds Row489+Mom489 into Sub519
  `sameCentre_dom489`, producing the full same-centre `Dom438` bundle
  modulo `Dens490` only.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales

namespace Erdos787Analytic.Sub527Row

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Error budget -/

/-- **Budget consequences.** From
`0 ≤ ε ≤ 1/(10000·9216k²)` (`k ≥ 1`): `ε ≤ 1`, `2ε ≤ 1/(9216k²)`, and
`(9216k²)·ε ≤ 1/10000`.  These are the only numerics used below. -/
theorem eps_budget490 {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2))) :
    ε ≤ 1 ∧ 2 * ε ≤ 1 / (9216 * (k : ℝ) ^ 2) ∧
      (9216 * (k : ℝ) ^ 2) * ε ≤ 1 / 10000 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdpos : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  have hmul : ε * (9216 * (k : ℝ) ^ 2) ≤ 1 / 10000 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10000) hdpos)).mp hε
    have e : ε * (10000 * (9216 * (k : ℝ) ^ 2)) ≤ 1 := h
    have e2 : ε * (10000 * (9216 * (k : ℝ) ^ 2)) =
        10000 * (ε * (9216 * (k : ℝ) ^ 2)) := by ring
    rw [e2] at e
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hd1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
      nlinarith
    have hεle : ε ≤ ε * (9216 * (k : ℝ) ^ 2) := by
      calc ε = ε * 1 := by ring
        _ ≤ ε * (9216 * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hd1 hε0
    linarith
  · rw [le_div_iff₀ hdpos]
    have e : (2 * ε) * (9216 * (k : ℝ) ^ 2) =
        2 * (ε * (9216 * (k : ℝ) ^ 2)) := by ring
    rw [e]
    linarith
  · have e : (9216 * (k : ℝ) ^ 2) * ε = ε * (9216 * (k : ℝ) ^ 2) := by ring
    rw [e]
    exact hmul

/-! ## §1. Halving in `ZMod N` for odd `N`, and the midpoint characterisation -/

/-- Existence of a halving: doubling `z ↦ z+z` is surjective for odd `N`
(injective on a finite type, hence bijective). -/
theorem exists_add_self490 {N : ℕ} [NeZero N] (hNodd : Odd N) (s : ZMod N) :
    ∃ z : ZMod N, z + z = s := by
  have hbij := (injective_add_self_of_odd hNodd).bijective_of_finite
  obtain ⟨z, hz⟩ := hbij.2 s
  exact ⟨z, hz⟩

/-- **The midpoint** `(x+y)/2` in `ZMod N`, `N` odd: the unique `z` with
`z + z = x + y` (choice from `exists_add_self490`). -/
noncomputable def midZ490 {N : ℕ} [NeZero N] (hNodd : Odd N) (x y : ZMod N) : ZMod N :=
  Classical.choose (exists_add_self490 hNodd (x + y))

theorem midZ490_add_self {N : ℕ} [NeZero N] (hNodd : Odd N) (x y : ZMod N) :
    midZ490 hNodd x y + midZ490 hNodd x y = x + y :=
  Classical.choose_spec (exists_add_self490 hNodd (x + y))

theorem eq_midZ490_of_add_self {N : ℕ} [NeZero N] (hNodd : Odd N) {x y z : ZMod N}
    (hz : z + z = x + y) : z = midZ490 hNodd x y := by
  apply injective_add_self_of_odd hNodd
  show z + z = midZ490 hNodd x y + midZ490 hNodd x y
  rw [hz, midZ490_add_self]

/-- **Midpoint characterisation of the doubles:** `x + y ∈ 2·X0` iff the
(group) midpoint `(x+y)/2` lies in `X0`.  This is the physical identity
behind every count below: `1_{2X0}(x+y) = 1_{X0}(mid x y)`. -/
theorem mem_W0of_iff_mid490 {N : ℕ} [NeZero N] (hNodd : Odd N) (X0 : Finset (ZMod N))
    (x y : ZMod N) :
    x + y ∈ W0of X0 ↔ midZ490 hNodd x y ∈ X0 := by
  constructor
  · intro h
    obtain ⟨z, hzX0, hz⟩ := Finset.mem_image.mp h
    have hzz : z + z = x + y := hz
    rw [eq_midZ490_of_add_self hNodd hzz] at hzX0
    exact hzX0
  · intro h
    exact Finset.mem_image.mpr ⟨midZ490 hNodd x y, h, midZ490_add_self hNodd x y⟩

/-! ## §2. Fibres, fibre densities, and `Dens490` -/

/-- The `Φ = coordMap γ` fibre over `a`. -/
noncomputable def fibre490 {r N : ℕ} [NeZero N] (γ : Fin r → AddChar (ZMod N) ℂ)
    (a : Fin r → ℂ) : Finset (ZMod N) :=
  Finset.univ.filter (fun z => coordMap γ z = a)

/-- The part of `X0` in the fibre over `a`. -/
noncomputable def fibreIn490 {r N : ℕ} (γ : Fin r → AddChar (ZMod N) ℂ)
    (X0 : Finset (ZMod N)) (a : Fin r → ℂ) : Finset (ZMod N) :=
  X0.filter (fun z => coordMap γ z = a)

/-- Density of `S` in the fibre over `a`: `d_a = |S ∩ F_a| / |F_a|`. -/
noncomputable def densS490 {r N : ℕ} [NeZero N] (γ : Fin r → AddChar (ZMod N) ℂ)
    (S : Finset (ZMod N)) (a : Fin r → ℂ) : ℝ :=
  ((S.filter (fun z => coordMap γ z = a)).card : ℝ) /
    ((fibre490 γ a).card : ℝ)

/-- **Dens490** (hypothesis package, relative error `εeq`): fibre
densities (`dens`), within-fibre midpoint correlation (`corr`), and
tuple midpoint correlation at orders `m = 2, 2k` (`tuple`).  See the
header for the intended derivation (sampler/fibre equidistribution,
separate task) and for why the tuple clause cannot be dropped. -/
def Dens490 {k r N : ℕ} [NeZero N] (hNodd : Odd N) (γ : Fin r → AddChar (ZMod N) ℂ)
    (S B0 X0 : Finset (ZMod N)) (γ0 εeq : ℝ) : Prop :=
  (∀ a ∈ B0.image (coordMap γ),
      γ0 * (1 - εeq) ≤ densS490 γ S a ∧ densS490 γ S a ≤ γ0 * (1 + εeq)) ∧
  (∀ x ∈ X0, ∀ b : Fin r → ℂ, (fibreIn490 γ X0 b).Nonempty →
      ∃ c : Fin r → ℂ,
        (∀ y ∈ fibreIn490 γ X0 b, coordMap γ (midZ490 hNodd x y) = c) ∧
        c ∈ B0.image (coordMap γ) ∧
        γ0 * (1 - εeq) ≤ densS490 γ S c ∧
        (1 - εeq) * (densS490 γ S c) *
            ((fibreIn490 γ X0 b).card : ℝ) ≤
          (((fibreIn490 γ X0 b).filter
            (fun y => midZ490 hNodd x y ∈ X0)).card : ℝ)) ∧
  (∀ (m : ℕ), m = 2 ∨ m = 2 * k → ∀ xs : Fin m → ZMod N,
      (∀ i, xs i ∈ X0) →
        (((X0.filter (fun y => ∀ i, midZ490 hNodd (xs i) y ∈ X0)).card : ℝ)) ≤
          (1 + εeq) * γ0 ^ m * (X0.card : ℝ))

/-! ## §3. Row from Dens490 by fibre double counting -/

/-- **Row count lower bound from Dens490 (physical double counting).**
For every `x ∈ X0`,
`γ0 (1-εeq)² |X0| ≤ rowCount(x) = #{y ∈ X0 : x+y ∈ 2X0}`.
Proof: partition `X0` by `Φ`-fibres; on fibre `b` the count is
`#{y ∈ X0∩F_b : mid x y ∈ X0}` (midpoint characterisation, §1), bounded
below by `(1-εeq)·d_c·|X0∩F_b| ≥ γ0(1-εeq)²|X0∩F_b|` by Dens490.corr
and the fibre-density lower bound; sum over `b`. -/
theorem rowCount490_ge_of_dens490 {k r N : ℕ} [NeZero N] (hNodd : Odd N)
    {γ : Fin r → AddChar (ZMod N) ℂ} {S B0 X0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} (hε1 : εeq ≤ 1)
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    ∀ x ∈ X0, γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) ≤
      (rowCount489 X0 (W0of X0) x : ℝ) := by
  classical
  intro x hx
  obtain ⟨_, hcorr, _⟩ := hDens
  set Im : Finset (Fin r → ℂ) := Finset.univ.image (coordMap γ) with hImdef
  set Aset : Finset (ZMod N) :=
    X0.filter (fun y => x + y ∈ W0of X0) with hAdef
  have hpartA : Aset.card =
      ∑ b ∈ Im, (Aset.filter (fun y => coordMap γ y = b)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
  have hpartX0 : X0.card =
      ∑ b ∈ Im, (fibreIn490 γ X0 b).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun y _ => Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
  have htermEq : ∀ b : Fin r → ℂ,
      Aset.filter (fun y => coordMap γ y = b) =
        (fibreIn490 γ X0 b).filter (fun y => midZ490 hNodd x y ∈ X0) := by
    intro b
    ext y
    simp only [hAdef, Finset.mem_filter, fibreIn490]
    constructor
    · rintro ⟨⟨hyX0, hymid⟩, hyb⟩
      exact ⟨⟨hyX0, hyb⟩, (mem_W0of_iff_mid490 hNodd X0 x y).mp hymid⟩
    · rintro ⟨⟨hyX0, hyb⟩, hymid⟩
      exact ⟨⟨hyX0, (mem_W0of_iff_mid490 hNodd X0 x y).mpr hymid⟩, hyb⟩
  have htermLB : ∀ b : Fin r → ℂ,
      γ0 * (1 - εeq) ^ 2 * ((fibreIn490 γ X0 b).card : ℝ) ≤
        (((fibreIn490 γ X0 b).filter
          (fun y => midZ490 hNodd x y ∈ X0)).card : ℝ) := by
    intro b
    by_cases hne : (fibreIn490 γ X0 b).Nonempty
    · obtain ⟨c, _hcconst, _hcB, hclow, hcorrbc⟩ := hcorr x hx b hne
      have h1εnn : (0 : ℝ) ≤ 1 - εeq := by linarith
      calc γ0 * (1 - εeq) ^ 2 * ((fibreIn490 γ X0 b).card : ℝ)
          = (1 - εeq) * (γ0 * (1 - εeq)) *
              ((fibreIn490 γ X0 b).card : ℝ) := by ring
        _ ≤ (1 - εeq) * (densS490 γ S c) *
              ((fibreIn490 γ X0 b).card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hclow h1εnn) (Nat.cast_nonneg _)
        _ ≤ (((fibreIn490 γ X0 b).filter
              (fun y => midZ490 hNodd x y ∈ X0)).card : ℝ) := hcorrbc
    · have hempty : fibreIn490 γ X0 b = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty]
  have hsumNat : (∑ b ∈ Im, ((fibreIn490 γ X0 b).card : ℝ)) =
      (X0.card : ℝ) := by
    exact_mod_cast hpartX0.symm
  calc γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ)
      = ∑ b ∈ Im, γ0 * (1 - εeq) ^ 2 *
          ((fibreIn490 γ X0 b).card : ℝ) := by
        rw [← hsumNat, Finset.mul_sum]
    _ ≤ ∑ b ∈ Im, (((fibreIn490 γ X0 b).filter
          (fun y => midZ490 hNodd x y ∈ X0)).card : ℝ) :=
        Finset.sum_le_sum fun b _ => htermLB b
    _ = ∑ b ∈ Im, ((Aset.filter (fun y => coordMap γ y = b)).card : ℝ) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [htermEq b]
    _ = (Aset.card : ℝ) := by
        exact_mod_cast hpartA.symm
    _ = (rowCount489 X0 (W0of X0) x : ℝ) := rfl

/-- **Pointwise Row489 from Dens490** (Sub519 form): under the budget
`εeq ≤ 1/(10000·9216k²)`, `(1-εeq)² ≥ 1 - 1/(9216k²)`, so the count
bound of `rowCount490_ge_of_dens490` feeds Sub519 `row489_of_count489`.
No trimming is needed: the bound holds for every `x ∈ X0`. -/
theorem row489_of_dens490490 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    Row489 k X0 (W0of X0) γ0 := by
  obtain ⟨hε1, h2ε, _⟩ := eps_budget490 hk hε0 hεbudget
  apply row489_of_count489 hX0 hγ0
  intro x hx
  have hcount := rowCount490_ge_of_dens490 hNodd hε1 hDens x hx
  have hfac : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ (1 - εeq) ^ 2 := by
    nlinarith [sq_nonneg εeq, h2ε]
  have hGnn : (0 : ℝ) ≤ γ0 * (X0.card : ℝ) :=
    mul_nonneg hγ0.le (Nat.cast_nonneg _)
  have hle : γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) ≤
      γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) := by
    have e1 : γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) =
        (γ0 * (X0.card : ℝ)) * (1 - 1 / (9216 * (k : ℝ) ^ 2)) := by ring
    have e2 : γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) =
        (γ0 * (X0.card : ℝ)) * (1 - εeq) ^ 2 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hfac hGnn
  exact le_trans hle hcount

/-! ## §4. Kept mass, `rowMean438`, trim kept branch, and `discNorm442` -/

/-- Kept rows at the Sub519 single-kernel level: row mean
`rowCount(x)/(|X0|γ0) ≥ 1 - 1/(9216k²)`. -/
noncomputable def kept490 {k N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) :
    Finset (ZMod N) :=
  X0.filter (fun x => 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
    (rowCount489 X0 W0 x : ℝ) / ((X0.card : ℝ) * γ0))

/-- **Pointwise Row489 ⇒ kept set is everything** (no carrier branch):
the kept-mass card is `|X0| ≥ (1-η)|X0|` for
`η = 1/(10000·9216k²)`. -/
theorem kept490_eq_of_row489 {k N : ℕ} [NeZero N]
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hRow : Row489 k X0 W0 γ0) :
    kept490 (k := k) X0 W0 γ0 = X0 := by
  classical
  unfold kept490
  apply Finset.filter_true_of_mem
  intro x hx
  have h := hRow ⟨x, hx⟩
  rwa [weightedExpect_f0kernel489 ⟨x, hx⟩] at h

theorem kept490_card_ge {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hRow : Row489 k X0 W0 γ0) :
    (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) * (X0.card : ℝ) ≤
      ((kept490 (k := k) X0 W0 γ0).card : ℝ) := by
  rw [kept490_eq_of_row489 hRow]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hη : (0 : ℝ) ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)) := by positivity
  have hle1 : 1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2)) ≤ 1 := by linarith
  calc (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) * (X0.card : ℝ)
      ≤ 1 * (X0.card : ℝ) :=
        mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
    _ = (X0.card : ℝ) := one_mul _

/-- `weightedExpect` of `kernel455` on constant families is the
`rowMean438` against the full frozen target (Sub520 unfolding check,
reproved here to avoid importing Sub520). -/
theorem weightedExpect_kernel455_const490 {k N : ℕ}
    (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) (i j : Fin k) (x : ↥X0) :
    weightedExpect uniformWeight
        (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x) =
      rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
        (fun _ : Fin k => γ0)) (fun _ => Finset.univ) i j x := by
  unfold weightedExpect uniformWeight rowMean438
  simp only [Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [one_div, div_eq_mul_inv, mul_comm]

/-- **Row489 ⇒ `rowMean438 ≥ 1 - 1/(9216k²)`** for every pair `i < j`
against the full frozen target, on constant families (the Sub520
`rowMean_of_row489` form, at the Sub519 kernel). -/
theorem rowMean438_const490 {k N : ℕ} [NeZero N]
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hRow : Row489 k X0 W0 γ0) (i j : Fin k) (x : ↥X0) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
      rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
        (fun _ : Fin k => γ0)) (fun _ => Finset.univ) i j x := by
  rw [← weightedExpect_kernel455_const490]
  exact hRow x

/-- **Trim kept branch from pointwise Row489.** Applying Sub438Trim
`trim438_spec438` (`η = 1/(10000d)`, `d = 9216k²`) to the constant
families, the second (bad-carrier) alternative is impossible under
Row489 (every carrier row would be bad against the full target,
contradicting `rowMean438_const490`), so the kept branch
`|X'' i| ≥ (1-η)|X'_i|` holds with good rows.  (Correction to the
brief: the trim interface is `Sub438Trim.trim438_spec438`; Sub519 has
no `trim488_of_row488` — checked in source.) -/
theorem trim_kept490 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ} (hX0 : X0.Nonempty)
    (hRow : Row489 k X0 W0 γ0) :
    ∃ X'' : Fin k → Finset (↥X0),
      (∀ i, ∀ x ∈ X'' i, ∀ j, i < j →
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
            (fun _ : Fin k => γ0)) (fun _ => Finset.univ) i j x) ∧
      ∀ i, (1 - 1 / (10000 * (9216 * (k : ℝ) ^ 2))) * (X0.card : ℝ) ≤
        ((X'' i).card : ℝ) := by
  classical
  obtain ⟨x0, hx0⟩ := hX0
  haveI : Nonempty (↥X0) := ⟨⟨x0, hx0⟩⟩
  haveI : ∀ _i : Fin k, Nonempty (↥X0) := fun _ => ⟨⟨x0, hx0⟩⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdpos : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  obtain ⟨X'', T, _hsub, hrowgood, hdich⟩ :=
    trim438_spec438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
        (fun _ : Fin k => γ0))
      (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty) hdpos hk
  refine ⟨X'', hrowgood, fun i => ?_⟩
  rcases hdich i with hleft | ⟨j, _hij, hcardT, _havg, hrowsbad⟩
  · have hcard : Fintype.card (↥X0) = X0.card := Fintype.card_coe X0
    rwa [hcard] at hleft
  · exfalso
    have hpos : (0 : ℝ) <
        (1 / (10000 * (9216 * (k : ℝ) ^ 2) * (k : ℝ))) *
          ((Fintype.card (↥X0) : ℝ)) :=
      mul_pos (by positivity) (by exact_mod_cast Fintype.card_pos)
    have hTposR : (0 : ℝ) < ((T i).card : ℝ) := lt_of_lt_of_le hpos hcardT
    have hTpos : 0 < (T i).card := by exact_mod_cast hTposR
    obtain ⟨x, hxT⟩ := Finset.card_pos.mp hTpos
    have hbad := hrowsbad x hxT
    have hgood := rowMean438_const490 hRow i j x
    linarith

/-- `discNorm442` at the same-centre data is the average row mean:
`discNorm = (Σ_{x∈X0} rowCount x) / (γ0 |X0|²)`
(when `γ0 = |W0|/|B0|`). -/
theorem discNorm442_eq_avg490 {N : ℕ} [NeZero N]
    {B0 X0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) :
    discNorm442 B0 (W0of X0) X0 X0 =
      (∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ)) /
        (γ0 * (X0.card : ℝ) * (X0.card : ℝ)) := by
  classical
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hinner : ∀ x ∈ X0,
      (∑ y ∈ X0, (if x + y ∈ W0of X0 then
          (((W0of X0).card : ℝ) / (B0.card : ℝ))⁻¹ else 0)) =
        (rowCount489 X0 (W0of X0) x : ℝ) * γ0⁻¹ := by
    intro x _
    rw [hγ0eq]
    unfold rowCount489
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc discNorm442 B0 (W0of X0) X0 X0
      = (∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) * γ0⁻¹) /
          ((X0.card : ℝ) * (X0.card : ℝ)) := by
        unfold discNorm442
        congr 1
        exact Finset.sum_congr rfl hinner
    _ = (∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ)) /
          (γ0 * (X0.card : ℝ) * (X0.card : ℝ)) := by
        rw [← Finset.sum_mul]
        field_simp [hγ0.ne', hcardposR.ne']

/-- **Averaged Row from Dens490:** `discNorm442 B0 (2X0) X0 X0 ≥
1 - 1/(9216k²)`.  This is the average of the pointwise row bound of
`rowCount490_ge_of_dens490`; flag: it is *not* equivalent to pointwise
Row489 (average ⇐ pointwise, not conversely). -/
theorem discNorm490_ge_of_dens490 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hγ0eq : γ0 = ((W0of X0).card : ℝ) / (B0.card : ℝ))
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
    1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ discNorm442 B0 (W0of X0) X0 X0 := by
  classical
  obtain ⟨hε1, h2ε, _⟩ := eps_budget490 hk hε0 hεbudget
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hfac : 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤ (1 - εeq) ^ 2 := by
    nlinarith [sq_nonneg εeq, h2ε]
  have hsumLB : (X0.card : ℝ) * (γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ)) ≤
      ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) := by
    calc (X0.card : ℝ) * (γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ))
        = ∑ _x ∈ X0, γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) :=
          Finset.sum_le_sum fun x hx =>
            rowCount490_ge_of_dens490 hNodd hε1 hDens x hx
  rw [discNorm442_eq_avg490 hγ0eq hγ0 hX0,
    le_div_iff₀ (by positivity : (0 : ℝ) < γ0 * (X0.card : ℝ) * (X0.card : ℝ))]
  calc (1 - 1 / (9216 * (k : ℝ) ^ 2)) *
        (γ0 * (X0.card : ℝ) * (X0.card : ℝ))
      = (γ0 * (X0.card : ℝ) * (X0.card : ℝ)) *
          (1 - 1 / (9216 * (k : ℝ) ^ 2)) := by ring
    _ ≤ (γ0 * (X0.card : ℝ) * (X0.card : ℝ)) * (1 - εeq) ^ 2 :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (X0.card : ℝ) * (γ0 * (1 - εeq) ^ 2 * (X0.card : ℝ)) := by ring
    _ ≤ ∑ x ∈ X0, (rowCount489 X0 (W0of X0) x : ℝ) := hsumLB

/-- Fourier form of `discNorm442` (wrapper quoting Sub446
`discNorm442_eq442` verbatim): the `discNorm − α_B` decomposition of
the brief, `D = (|B|/|G|) Σ_χ rel_W(χ) conj(rel_T χ) conj(rel_{X'} χ)`.
The physical proof above does not use it; it is recorded as the bridge
to the span/out-of-span Fourier route. -/
theorem discNorm442_fourier490 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) :
    ((discNorm442 B W X' T : ℝ) : ℂ) =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        ∑ χ, relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 T χ) *
          (starRingEnd ℂ) (relCoeff264 X' χ) :=
  discNorm442_eq442 hB hW hX' hT

/-! ## §5. Gram bound and grid moments from the tuple clause -/

theorem f0kernel489_nonneg490 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (x y : ↥X0) :
    0 ≤ f0kernel489 X0 W0 γ0 x y := by
  unfold f0kernel489
  split_ifs
  · exact inv_nonneg.mpr hγ0.le
  · exact le_refl 0

theorem gram490_nonneg {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) {m : ℕ} (xs : Fin m → ↥X0) :
    0 ≤ weightedExpect uniformWeight
      (fun y : ↥X0 => ∏ i, f0kernel489 X0 W0 γ0 (xs i) y) := by
  unfold weightedExpect
  refine Finset.sum_nonneg fun y _ => ?_
  exact mul_nonneg (uniformWeight_nonneg y)
    (Finset.prod_nonneg fun i _ => f0kernel489_nonneg490 hγ0 (xs i) y)

/-- **Gram bound from Dens490.tuple:** for `m = 2` or `m = 2k`,
`𝔼_y ∏_{i<m} f0 (xs i) y = #{y : ∀ i, mid (xs i) y ∈ X0} / (γ0^m |X0|)
≤ 1 + εeq`.
Proof: the product is `(γ0⁻¹)^m` iff every midpoint lies in `X0`
(midpoint characterisation), else `0`; sum over `y ∈ X0`. -/
theorem gram490_le {k r N : ℕ} [NeZero N] (hNodd : Odd N)
    {γ : Fin r → AddChar (ZMod N) ℂ} {S B0 X0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} (hγ0 : 0 < γ0) (hX0 : X0.Nonempty)
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq)
    {m : ℕ} (hm : m = 2 ∨ m = 2 * k) (xs : Fin m → ↥X0) :
    weightedExpect uniformWeight
        (fun y : ↥X0 => ∏ i, f0kernel489 X0 (W0of X0) γ0 (xs i) y) ≤
      1 + εeq := by
  classical
  have hcardposR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  set cnt : Finset (ZMod N) :=
    X0.filter (fun y => ∀ i, midZ490 hNodd ((xs i) : ZMod N) y ∈ X0) with hcntdef
  have htup : (cnt.card : ℝ) ≤ (1 + εeq) * γ0 ^ m * (X0.card : ℝ) :=
    hDens.2.2 m hm (fun i => ((xs i) : ZMod N)) (fun i => (xs i).2)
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
  rw [hexp, div_le_iff₀ (mul_pos (pow_pos hγ0 m) hcardposR)]
  have ering : (1 + εeq) * (γ0 ^ m * (X0.card : ℝ)) =
      (1 + εeq) * γ0 ^ m * (X0.card : ℝ) := by ring
  rw [ering]
  exact htup

/-- **Grid moment from a Gram bound:** if every Gram value
`𝔼_y ∏_{i<r} f (xs i) y` lies in `[0, 1+εeq]`, then
`uniformGridRawMoment r p' f ≤ (1+εeq)^{p'}`.
Proof: transpose the grid (`uniformGridRawMoment_transpose`), write it
in source-block form (`uniformGridRawMoment_eq_source_block`) as
`𝔼_{xs} (Gram xs)^{p'}`, bound pointwise, and use `∑ uniformWeight = 1`. -/
theorem uniformGridRawMoment_le490 {N : ℕ} {X0 W0 : Finset (ZMod N)}
    {γ0 εeq : ℝ} (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    {r p' : ℕ}
    (hgram : ∀ xs : Fin r → ↥X0,
      weightedExpect uniformWeight
          (fun y : ↥X0 => ∏ i, f0kernel489 X0 W0 γ0 (xs i) y) ≤ 1 + εeq) :
    uniformGridRawMoment r p' (f0kernel489 X0 W0 γ0) ≤ (1 + εeq) ^ p' := by
  classical
  obtain ⟨x0, hx0⟩ := hX0
  haveI : Nonempty (↥X0) := ⟨⟨x0, hx0⟩⟩
  rw [uniformGridRawMoment_transpose r p' (f0kernel489 X0 W0 γ0),
    uniformGridRawMoment_eq_source_block p' r
      (fun y x => f0kernel489 X0 W0 γ0 x y)]
  calc (∑ ys : Fin r → ↥X0, uniformWeight (Ω := Fin r → ↥X0) ys *
        (centeredKernelBlock (uniformWeight (Ω := ↥X0))
          (fun y x => f0kernel489 X0 W0 γ0 x y) ys) ^ p')
      ≤ ∑ ys : Fin r → ↥X0, uniformWeight (Ω := Fin r → ↥X0) ys *
          (1 + εeq) ^ p' := by
        refine Finset.sum_le_sum fun ys _ => ?_
        have hblocknn : 0 ≤ centeredKernelBlock (uniformWeight (Ω := ↥X0))
            (fun y x => f0kernel489 X0 W0 γ0 x y) ys :=
          gram490_nonneg hγ0 ys
        have hblockle : centeredKernelBlock (uniformWeight (Ω := ↥X0))
            (fun y x => f0kernel489 X0 W0 γ0 x y) ys ≤ 1 + εeq :=
          hgram ys
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hblocknn hblockle p') (uniformWeight_nonneg ys)
    _ = (1 + εeq) ^ p' := by
        rw [← Finset.sum_mul, uniformWeight_sum_eq_one, one_mul]

/-- **Numeric budget:** `(1+εeq)^{9216k²·q} ≤ 2^q` under
`εeq ≤ 1/(10000·9216k²)` (via `1+ε ≤ e^ε` and `(9216k²)ε ≤ 1/10000 ≤ log 2`). -/
theorem one_add_eps_pow_le490 {k : ℕ} (hk : 0 < k) {εeq : ℝ}
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (q : ℕ) :
    (1 + εeq) ^ ((9216 * k ^ 2) * q) ≤ (2 : ℝ) ^ q := by
  obtain ⟨_, _, hmepsR⟩ := eps_budget490 hk hε0 hεbudget
  have hcast : (((9216 * k ^ 2 : ℕ)) : ℝ) = 9216 * (k : ℝ) ^ 2 := by
    push_cast
    ring
  have hmeps : (((9216 * k ^ 2 : ℕ)) : ℝ) * εeq ≤ Real.log 2 := by
    rw [hcast]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith
    linarith
  have hbase : (1 + εeq) ^ (9216 * k ^ 2) ≤ 2 := by
    calc (1 + εeq) ^ (9216 * k ^ 2)
        ≤ (Real.exp εeq) ^ (9216 * k ^ 2) :=
          pow_le_pow_left₀ (by linarith)
            (by have h := Real.add_one_le_exp εeq; linarith) _
      _ = Real.exp ((((9216 * k ^ 2 : ℕ)) : ℝ) * εeq) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hmeps
      _ = 2 := Real.exp_log (by norm_num)
  calc (1 + εeq) ^ ((9216 * k ^ 2) * q)
      = ((1 + εeq) ^ (9216 * k ^ 2)) ^ q := by rw [pow_mul]
    _ ≤ (2 : ℝ) ^ q :=
        pow_le_pow_left₀ (pow_nonneg (by linarith) _) hbase q

/-- **Mom489 from Dens490.** Choose any even `p ≥ 2` with
`((4·(2/α))^k)^3 ≤ 2^p` (Archimedean).  C2 (`r = 2`): Gram bound at
order 2 + numeric budget gives
`uniformGridRawMoment 2 (9216k²(p+1)) ≤ (1+εeq)^{9216k²(p+1)} ≤ 2^{p+1}`.
G2k (`r = 2k`): Gram bound at order `2k` gives
`uniformGridRawMoment (2k) (kp) ≤ (1+εeq)^{kp} ≤ 2^{kp}` (as `εeq ≤ 1`). -/
theorem mom489_of_dens490490 {k r N : ℕ} [NeZero N] (hk : 0 < k)
    (hNodd : Odd N) {γ : Fin r → AddChar (ZMod N) ℂ}
    {S B0 X0 : Finset (ZMod N)} {γ0 α εeq : ℝ}
    (hγ0 : 0 < γ0) (hX0 : X0.Nonempty) (_hα : 0 < α)
    (hε0 : 0 ≤ εeq) (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hDens : Dens490 (k := k) hNodd γ S B0 X0 γ0 εeq) :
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
        (fun xs => gram490_le hNodd hγ0 hX0 hDens (Or.inl rfl) xs)
    exact le_trans hgrid
      (one_add_eps_pow_le490 hk hε0 hεbudget (2 * p0 + 2 + 1))
  · have hgrid : uniformGridRawMoment (2 * k) (k * (2 * p0 + 2))
        (f0kernel489 X0 (W0of X0) γ0) ≤
        (1 + εeq) ^ (k * (2 * p0 + 2)) :=
      uniformGridRawMoment_le490 hX0 hγ0
        (fun xs => gram490_le hNodd hγ0 hX0 hDens (Or.inr rfl) xs)
    refine le_trans hgrid ?_
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-! ## §6. Same-centre Dom438 modulo Dens490 only -/

/-- **Same-centre Dom438 from Dens490 (only):** at a good shift `x0`
(Sub515 `dens488 ≥ α/2`, unconditional), with
`B0 = Bohr(univ.image γ, ρ488 k)`, `X0 = piece488 S B0 x0`,
`γ0 = gamma0of B0 X0`, Row489 (`row489_of_dens490490`) and Mom489
(`mom489_of_dens490490`) are supplied from `Dens490`; the conclusion is
Sub519 `sameCentre_dom489` verbatim. -/
theorem sameCentre_dom490_of_dens490 {k r N : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {γ : Fin r → AddChar (ZMod N) ℂ}
    (hΓcard : ((Finset.univ.image γ).card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : alpha488 S / 2 ≤
      dens488 S (bohrSet (Finset.univ.image γ) (rho488 k)) x0)
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hDens : Dens490 (k := k) hNodd γ S
      (bohrSet (Finset.univ.image γ) (rho488 k))
      (piece488 S (bohrSet (Finset.univ.image γ) (rho488 k)) x0)
      (gamma0of (bohrSet (Finset.univ.image γ) (rho488 k))
        (piece488 S (bohrSet (Finset.univ.image γ) (rho488 k)) x0)) εeq) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γv : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γv j) ∧ (∀ j, γv j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γv j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γv j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γv ∧ Dom438 X' γv m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γv j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤ (m : ℝ) ∧
      (∀ j, X' j = piece488 S (bohrSet (Finset.univ.image γ) (rho488 k)) x0) ∧
      (∀ j, W j = W0of (piece488 S (bohrSet (Finset.univ.image γ) (rho488 k)) x0)) ∧
      (∀ j, γv j = gamma0of (bohrSet (Finset.univ.image γ) (rho488 k))
        (piece488 S (bohrSet (Finset.univ.image γ) (rho488 k)) x0)) := by
  classical
  set B : Finset (ZMod N) := bohrSet (Finset.univ.image γ) (rho488 k) with hBdef
  set X0 : Finset (ZMod N) := piece488 S B x0 with hX0def
  have hk : 0 < k := by omega
  have hαpos : 0 < alpha488 S := alpha488_pos hSne
  have hρpos : 0 < rho488 k := rho488_pos (by omega)
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hdens0' : alpha488 S / 2 ≤ ((X0.card : ℝ)) / (B.card : ℝ) := hdens0
  have hX0card_ge : alpha488 S * (B.card : ℝ) / 2 ≤ (X0.card : ℝ) := by
    have hmul := (le_div_iff₀ hBcardpos).mp hdens0'
    have e : alpha488 S * (B.card : ℝ) / 2 = (alpha488 S / 2) * (B.card : ℝ) := by
      ring
    rw [e]
    exact hmul
  have hmpos : 0 < X0.card := by
    have hposR : (0 : ℝ) < (X0.card : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < alpha488 S * (B.card : ℝ) / 2)
        hX0card_ge
    exact_mod_cast hposR
  have hγ0pos : 0 < gamma0of B X0 := by
    have hγ0eq : gamma0of B X0 = ((X0.card : ℝ)) / (B.card : ℝ) := by
      unfold gamma0of
      rw [W0of_card489 hNodd X0]
    rw [hγ0eq]
    exact div_pos (by exact_mod_cast hmpos) hBcardpos
  have hRow : Row489 k X0 (W0of X0) (gamma0of B X0) :=
    row489_of_dens490490 hk hNodd (Finset.card_pos.mp hmpos) hγ0pos hε0
      hεbudget hDens
  have hMom : Mom489 k X0 (W0of X0) (gamma0of B X0) (alpha488 S) :=
    mom489_of_dens490490 hk hNodd hγ0pos (Finset.card_pos.mp hmpos) hαpos
      hε0 hεbudget hDens
  exact sameCentre_dom489 hk2 hNodd hSne hαlow hthr hΓcard hdens0 hRow hMom

#print axioms eps_budget490
#print axioms rowCount490_ge_of_dens490
#print axioms row489_of_dens490490
#print axioms kept490_card_ge
#print axioms trim_kept490
#print axioms discNorm442_eq_avg490
#print axioms discNorm490_ge_of_dens490
#print axioms gram490_le
#print axioms uniformGridRawMoment_le490
#print axioms mom489_of_dens490490
#print axioms sameCentre_dom490_of_dens490

end
end Erdos787Analytic.Sub527Row

