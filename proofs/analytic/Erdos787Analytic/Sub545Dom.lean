import Erdos787Analytic.Sub519Dom2
import Erdos787Analytic.Sub536Moment
import Erdos787Analytic.Sub537Km492
import Erdos787Analytic.Sub438Trim

/-!
# Sub494 — same-centre Dom438 from the SURVIVING interfaces

Scratch only: `C:\Temp\opencode\sub494_dom.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub545Dom`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub494_dom.lean`. No `sorry`.
Never edit `proofs/`.

## What this is

Assembly of Config-ready `Dom438` data at one produced good shift,
modulo exactly two named interfaces, replacing the refuted pointwise
`Row489`/`Mom489`-via-`Dens489`/`Dens490` route of Sub519
(`sameCentre_dom489`, Sub519Dom2:330; `sameCentre_dom489_of_dens489`,
Sub519Dom2:582; both refuted as universal statements, Sub538):

* **RowKept494** (§1): the Sub438 reverse-trim kept-branch form for the
  single-centre kernel.  There is a family `X' i ⊆ X0` with
  `|X' i| ≥ (1-η)|X0|`, `η = 1/(10000·9216k²)`, and for every `i < j`
  and `x ∈ X' i` the row mean over the *trimmed target* `X' j` is
  `≥ 1 - 1/(9216k²)` (stated as `rowMean438` against the frozen target
  finset `Xp494 X' j = {y : ↥X0 | y.val ∈ X' j}`, i.e. Sub438Trim
  `kept438` with `Xp j = X' j`; conversion to the `weightedExpect` form
  over `↥(X' j)` is `weightedExpect_kernel455_of_rowMean494`).
  This is what `two_sided438` (Sub441:871-873) actually consumes once
  the parts are trimmed: Row is pointwise in the *left* variable over
  the trimmed parts, with the *right* variable ranging over the
  trimmed target `X' j`.
* **MomentKM492avg** (Sub536Moment:144-148 verbatim): the averaged Gram
  moments over the *full* `X0`.  Only the two instances at orders
  `r = 2, 2k` and exponents `s = (9216k²)(p+1), kp` are consumed
  (via Sub436 `grid`, as in Sub536 `mom489_of_MomentKM492avg`:392).

## What changes relative to Sub519 `sameCentre_dom489`

Sub519: `X' ≡ const X0`, `W ≡ const (W0of X0)`, `γ ≡ const γ0`,
`m = |X0|`, Row pointwise over all of `X0`.
Here: `W, γ` still constant, but `X'` is the trimmed family above,
`X' i ⊆ X0`, `m = min_i |X' i|`.  The three places Row/Mom enter
Sub519's proof change as follows (details in `.md`):

1. Row test for `terminal_Z455`: supplied by RowKept494 after the
   `rowMean438 ↔ weightedExpect over ↥(X' j)` conversion.  Pointwise
   Row over all of `X0` is *not* used and is *not* implied by kept
   mass over `X0` (Sub537 `kept491`) — see §5 and the `.md` flag.
2. C2/G2k grid moments over `↥(X' i) × ↥(X' j)`: obtained from the
   full-`X0` grid moments by subset restriction
   (`grid_restrict494`), costing `((X0.card)/(X' i).card)^r ·
   ((X0.card)/(X' j).card)^s ≤ (1-η)^{-(r+s)}`, absorbed against the
   slack in `(1+εeq)^s ≤ 2^q` (`budget494`, using
   `εeq·9216k² ≤ 1/10000` and `η·9216k² = 1/10000`).
3. Volume floor for `m = min |X' i|`: `Vol438 1000000` needs the
   stronger exponential bound `exp494_le` (factor `(1-η)/2` in front
   of `(ρ/10)^|Γ|`, from the slack
   `608000·H² + 2 ≤ 10^6·k^10·H^7` in Sub515 `exp_bound488`), since
   `Vol438 ≤ |X0|` alone does not give `Vol438 ≤ (1-η)|X0| ≤ m`.

`Dom438` itself is then Sub440 `dom438_arith` at `m` (its `X'`
argument is dummy in the definition; only `m ≤ |X' i|`, `Vol438`,
`γ_j ≥ α²/2` and the threshold are consumed).

## Remaining named interfaces (exact list)

* **RowKept494** above.  Sub537 `kept492_of_variance492` /
  `kept_mass_produced_of_variance492` discharge the *full-target*
  kept mass (`kept491` over `X0`, `rowMeanZ491`) modulo the `L²`
  variance budget `Σ_x (rowMean x - 1)² ≤ V|X0|`,
  `V ≤ 1/(20000·(9216k²)^3)` (§5 `kept491494_of_variance492`).
  RowKept494 needs the same kept-mass conclusion at every reverse-trim
  step with targets `X' j` (`j > i`) frozen — i.e. the variance budget
  for row means over trimmed targets.  That step is *not* discharged
  here and does not follow from Sub537 as stated (see `.md`).
* **MomentKM492avg** over `X0 = piece488 S (bohrSet Γ (rho488 k)) x0`
  with `W0 = W0of X0`, `γ0 = gamma0of B0 X0`, and `εeq` satisfying
  `0 ≤ εeq ≤ 1/(10000·9216k²)`.  Warning flag (proved in Sub540 §6 and
  by the one-line `∀p'` argument in the `.md`): the literal `∀p'`
  form implies the pointwise Gram bound, hence is false in the
  small-`γ0` regime under any Row lower bound; this assembly uses
  only the two specific exponents above, so the interface can be
  weakened to those instances without changing any proof below.

No other analytic input is used.  All other fields (good shift,
`γ0 ∈ [α/2,1]`, `γ0 ≥ α²/2`, `γ0 ≥ exp(-C442g·H)`, Bohr volume) are
the unconditional Sub515/Sub519 fields at the good shift.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub519Dom2
open Erdos787Analytic.Sub536Moment
open Erdos787Analytic.Sub527Row
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub529Dens490
open Erdos787Analytic.Sub537Km492

namespace Erdos787Analytic.Sub545Dom

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. The kept-mass loss and the RowKept494 interface -/

/-- Discard fraction `η = 1/(10000·9216k²)` (Sub535 `eta492`, Sub438
`trim438_spec438` at `d = 9216k²`). -/
noncomputable def eta494 (k : ℕ) : ℝ := 1 / (10000 * (9216 * (k : ℝ) ^ 2))

theorem eta494_pos {k : ℕ} (hk : 0 < k) : 0 < eta494 k := by
  unfold eta494
  positivity

theorem eta494_le_half {k : ℕ} (hk : 1 ≤ k) : eta494 k ≤ 1 / 2 := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
    calc (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
      _ ≤ 9216 * (k : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
  unfold eta494
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10000 * (9216 * (k : ℝ) ^ 2))]
  calc (1 : ℝ) ≤ (10000 * (9216 * (k : ℝ) ^ 2)) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hd]
    _ = 1 / 2 * (10000 * (9216 * (k : ℝ) ^ 2)) := by ring

theorem one_sub_eta494_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 1 - eta494 k := by
  have h := eta494_le_half hk
  linarith

/-- Frozen trimmed target at `j`, as a finset of the full subtype
`↥X0`: `{y : ↥X0 | y.val ∈ X' j}` (the Sub438 `Xp j` for the family
`X'`). -/
def Xp494 {k N : ℕ} {X0 : Finset (ZMod N)} (X' : Fin k → Finset (ZMod N)) :
    ∀ j : Fin k, Finset ↥X0 :=
  fun j => Finset.univ.filter (fun y : ↥X0 => (y : ZMod N) ∈ X' j)

/-- **RowKept494** (interface): reverse-trim kept branch for the
single-centre kernel.  A family `X' i ⊆ X0` of mass
`≥ (1-η)|X0|`, `η = eta494 k`, such that every kept row `x ∈ X' i`
has `rowMean438 ≥ 1 - 1/(9216k²)` against every later frozen trimmed
target `Xp494 X' j`, `j > i` — exactly Sub438Trim `kept438` at
`Xp = Xp494 X'`, `d = 9216k²`, for the constant kernel
`kernel455 (const X0) (const W0) (const γ0)`. -/
def RowKept494 (k : ℕ) {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) : Prop :=
  ∃ X' : Fin k → Finset (ZMod N),
    (∀ i, X' i ⊆ X0) ∧
    (∀ i, (1 - eta494 k) * ((X0.card : ℝ)) ≤ ((X' i).card : ℝ)) ∧
    (∀ i j, i < j → ∀ x : ↥X0, ∀ _hx : (x : ZMod N) ∈ X' i,
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0)) (Xp494 X') i j x)

/-! ## §1. `rowMean438` over a frozen trimmed target = `weightedExpect`
over the trimmed subtype -/

/-- Conversion: the Sub438 row mean over the frozen target
`Xp494 X' j` is the uniform expectation over `↥(X' j)` of the same
kernel (values read through the full subtype `↥X0`). -/
theorem weightedExpect_kernel455_of_rowMean494 {k N : ℕ}
    {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    {X' : Fin k → Finset (ZMod N)} (hX'sub : ∀ i, X' i ⊆ X0)
    {i j : Fin k} (x : ↥X0) :
    weightedExpect uniformWeight
        (fun y : ↥(X' j) => kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x ⟨(y : ZMod N), hX'sub j y.2⟩) =
      rowMean438 (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
        (fun _ : Fin k => γ0)) (Xp494 X') i j x := by
  classical
  have hXp_eq : Xp494 X' j = (X' j).attach.image
      (fun z : ↥(X' j) => (⟨(z : ZMod N), hX'sub j z.2⟩ : ↥X0)) := by
    ext y
    simp only [Xp494, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · intro hy
      exact ⟨⟨(y : ZMod N), hy⟩, Subtype.ext rfl⟩
    · rintro ⟨z, hz⟩
      have h1 : (((⟨(z : ZMod N), hX'sub j z.2⟩ : ↥X0) : ZMod N)) = (z : ZMod N) := rfl
      rw [← hz]
      exact z.2
  have hinj : ∀ a ∈ (X' j).attach, ∀ b ∈ (X' j).attach,
      (fun z : ↥(X' j) => (⟨(z : ZMod N), hX'sub j z.2⟩ : ↥X0)) a =
        (fun z : ↥(X' j) => (⟨(z : ZMod N), hX'sub j z.2⟩ : ↥X0)) b → a = b := by
    intro a _ b _ hab
    exact Subtype.ext (congrArg (fun z : ↥X0 => (z : ZMod N)) hab)
  have hcard : (Xp494 (X0 := X0) X' j).card = (X' j).card := by
    rw [hXp_eq, Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hsum : (∑ y ∈ Xp494 (X0 := X0) X' j,
        kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x y) =
      ∑ y : ↥(X' j), kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x ⟨(y : ZMod N), hX'sub j y.2⟩ := by
    rw [hXp_eq, Finset.sum_image hinj]
    rfl
  unfold rowMean438
  simp only [weightedExpect, uniformWeight]
  rw [Fintype.card_coe, ← Finset.mul_sum, hsum, hcard]
  ring

/-! ## §2. Subset restriction of grid moments -/

theorem f0kernel489_nonneg494 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hγ0 : 0 < γ0) (x y : ↥X0) :
    0 ≤ f0kernel489 X0 W0 γ0 x y := by
  unfold f0kernel489
  split_ifs
  · exact inv_nonneg.mpr hγ0.le
  · exact le_rfl

/-- Sum over a subtype `↥Xi` of a nonnegative function on `↥X0` is at
most the sum over `↥X0` (image + subset). -/
theorem sum_coe_le_sum494 {N : ℕ} {X0 Xi : Finset (ZMod N)} (h : Xi ⊆ X0)
    (g : ↥X0 → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ x : ↥Xi, g ⟨(x : ZMod N), h x.2⟩) ≤ ∑ x : ↥X0, g x := by
  classical
  have hinj : ∀ x ∈ (Finset.univ : Finset ↥Xi), ∀ y ∈ (Finset.univ : Finset ↥Xi),
      (fun z : ↥Xi => (⟨(z : ZMod N), h z.2⟩ : ↥X0)) x =
        (fun z : ↥Xi => (⟨(z : ZMod N), h z.2⟩ : ↥X0)) y → x = y := by
    intro x _ y _ hxy
    exact Subtype.ext (congrArg (fun z : ↥X0 => (z : ZMod N)) hxy)
  have himg : (∑ x : ↥Xi, g ⟨(x : ZMod N), h x.2⟩) =
      ∑ x ∈ Finset.univ.image (fun z : ↥Xi => (⟨(z : ZMod N), h z.2⟩ : ↥X0)), g x := by
    rw [Finset.sum_image hinj]
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => hg x)

/-- Pi-type version: sum over `Fin r → ↥Xi` of `g ∘ coe` is at most the
sum over `Fin r → ↥X0`. -/
theorem sum_pi_coe_le_sum494 {N : ℕ} {r : ℕ} {X0 Xi : Finset (ZMod N)}
    (h : Xi ⊆ X0) (g : (Fin r → ↥X0) → ℝ) (hg : ∀ xs, 0 ≤ g xs) :
    (∑ xs : Fin r → ↥Xi, g (fun a => ⟨((xs a : ↥Xi) : ZMod N), h (xs a).2⟩)) ≤
      ∑ xs : Fin r → ↥X0, g xs := by
  classical
  have hinj : ∀ xs ∈ (Finset.univ : Finset (Fin r → ↥Xi)),
      ∀ ys ∈ (Finset.univ : Finset (Fin r → ↥Xi)),
      (fun zs : Fin r → ↥Xi => fun a => (⟨((zs a : ↥Xi) : ZMod N), h (zs a).2⟩ : ↥X0)) xs =
        (fun zs : Fin r → ↥Xi => fun a => (⟨((zs a : ↥Xi) : ZMod N), h (zs a).2⟩ : ↥X0)) ys →
      xs = ys := by
    intro xs _ ys _ hxy
    funext a
    exact Subtype.ext (congrArg (fun z : ↥X0 => (z : ZMod N)) (congrFun hxy a))
  have himg : (∑ xs : Fin r → ↥Xi, g (fun a => ⟨((xs a : ↥Xi) : ZMod N), h (xs a).2⟩)) =
      ∑ xs ∈ Finset.univ.image
        (fun zs : Fin r → ↥Xi => fun a => (⟨((zs a : ↥Xi) : ZMod N), h (zs a).2⟩ : ↥X0)),
        g xs := by
    rw [Finset.sum_image hinj]
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => hg x)

/-- Common-neighbourhood mean over a trimmed target `Xj` is at most
`(|X0|/|Xj|)` times the mean over the full `X0`. -/
theorem common_le494 {N : ℕ} {X0 Xi Xj W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hXi : Xi ⊆ X0) (hXj : Xj ⊆ X0) (hXj_ne : Xj.Nonempty) (hX0_ne : X0.Nonempty)
    (hγ0 : 0 < γ0) {r : ℕ} (xs : Fin r → ↥Xi) :
    Sub436Prefix435.common
        (fun x : ↥Xi => fun y : ↥Xj =>
          if (x : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0) xs ≤
      ((X0.card : ℝ) / (Xj.card : ℝ)) *
        Sub436Prefix435.common (f0kernel489 X0 W0 γ0)
          (fun a => ⟨((xs a : ↥Xi) : ZMod N), hXi (xs a).2⟩) := by
  classical
  have hXjposR : (0 : ℝ) < (Xj.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXj_ne
  have hX0posR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0_ne
  have hterm : ∀ y : ↥X0,
      (∏ i, f0kernel489 X0 W0 γ0
          ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y) =
        ∏ i, (if ((xs i : ↥Xi) : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0) := by
    intro y
    rfl
  have hsumle : (∑ y : ↥Xj, ∏ i, (if ((xs i : ↥Xi) : ZMod N) + (y : ZMod N) ∈ W0
        then γ0⁻¹ else 0)) ≤
      ∑ y : ↥X0, ∏ i, f0kernel489 X0 W0 γ0
        ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y := by
    have h := sum_coe_le_sum494 hXj
      (fun y : ↥X0 => ∏ i, f0kernel489 X0 W0 γ0
        ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y)
      (fun y => Finset.prod_nonneg fun i _ => f0kernel489_nonneg494 hγ0 _ _)
    exact h
  unfold Sub436Prefix435.common
  simp only [weightedExpect, uniformWeight]
  rw [Fintype.card_coe, Fintype.card_coe, ← Finset.mul_sum, ← Finset.mul_sum]
  have eR : ((X0.card : ℝ) / (Xj.card : ℝ)) *
      ((1 / (X0.card : ℝ)) * ∑ y : ↥X0, ∏ i, f0kernel489 X0 W0 γ0
        ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y) =
      (1 / (Xj.card : ℝ)) * ∑ y : ↥X0, ∏ i, f0kernel489 X0 W0 γ0
        ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y := by
    have h1 : ((X0.card : ℝ) / (Xj.card : ℝ)) * (1 / (X0.card : ℝ)) =
        1 / (Xj.card : ℝ) := by
      field_simp [hX0posR.ne', hXjposR.ne']
    calc ((X0.card : ℝ) / (Xj.card : ℝ)) *
          ((1 / (X0.card : ℝ)) * ∑ y : ↥X0, ∏ i, f0kernel489 X0 W0 γ0
            ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y)
        = (((X0.card : ℝ) / (Xj.card : ℝ)) * (1 / (X0.card : ℝ))) *
            ∑ y : ↥X0, ∏ i, f0kernel489 X0 W0 γ0
              ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y := by ring
      _ = (1 / (Xj.card : ℝ)) * ∑ y : ↥X0, ∏ i, f0kernel489 X0 W0 γ0
            ⟨((xs i : ↥Xi) : ZMod N), hXi (xs i).2⟩ y := by rw [h1]
  rw [eR]
  exact mul_le_mul_of_nonneg_left hsumle (by positivity)

/-- Expectation over pi-tuples in `Xi` of a nonnegative function lifted
from `X0` is at most `(|X0|/|Xi|)^r` times the full expectation. -/
theorem expect_pi_coe_le494 {N : ℕ} {r : ℕ} {X0 Xi : Finset (ZMod N)}
    (h : Xi ⊆ X0) (hXi_ne : Xi.Nonempty) (hX0_ne : X0.Nonempty)
    (g : (Fin r → ↥X0) → ℝ) (hg : ∀ xs, 0 ≤ g xs) :
    weightedExpect uniformWeight
        (fun xs : Fin r → ↥Xi => g (fun a => ⟨((xs a : ↥Xi) : ZMod N), h (xs a).2⟩)) ≤
      ((X0.card : ℝ) / (Xi.card : ℝ)) ^ r * weightedExpect uniformWeight g := by
  classical
  have hXiposR : (0 : ℝ) < (Xi.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hXi_ne
  have hX0posR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0_ne
  have hcardXi : Fintype.card (Fin r → ↥Xi) = Xi.card ^ r := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hcardX0 : Fintype.card (Fin r → ↥X0) = X0.card ^ r := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  simp only [weightedExpect, uniformWeight]
  rw [hcardXi, hcardX0]
  push_cast
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsumle := sum_pi_coe_le_sum494 h g hg
  have eR : (((X0.card : ℝ) / (Xi.card : ℝ)) ^ r) *
      ((1 / ((X0.card : ℝ) ^ r)) * ∑ xs : Fin r → ↥X0, g xs) =
      (1 / ((Xi.card : ℝ) ^ r)) * ∑ xs : Fin r → ↥X0, g xs := by
    have h1 : ((X0.card : ℝ) / (Xi.card : ℝ)) ^ r * (1 / ((X0.card : ℝ) ^ r)) =
        1 / ((Xi.card : ℝ) ^ r) := by
      rw [div_pow]
      field_simp [pow_ne_zero r hX0posR.ne', pow_ne_zero r hXiposR.ne']
    calc (((X0.card : ℝ) / (Xi.card : ℝ)) ^ r) *
          ((1 / ((X0.card : ℝ) ^ r)) * ∑ xs : Fin r → ↥X0, g xs)
        = (((X0.card : ℝ) / (Xi.card : ℝ)) ^ r * (1 / ((X0.card : ℝ) ^ r))) *
            ∑ xs : Fin r → ↥X0, g xs := by ring
      _ = (1 / ((Xi.card : ℝ) ^ r)) * ∑ xs : Fin r → ↥X0, g xs := by rw [h1]
  rw [eR]
  exact mul_le_mul_of_nonneg_left hsumle (by positivity)

/-- **Grid-moment restriction**: the `r × s` grid moment over trimmed
parts `Xi × Xj` is at most `(|X0|/|Xi|)^r (|X0|/|Xj|)^s` times the
full-`X0` grid moment. -/
theorem grid_restrict494 {N : ℕ} {X0 Xi Xj W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hXi : Xi ⊆ X0) (hXj : Xj ⊆ X0) (hXi_ne : Xi.Nonempty) (hXj_ne : Xj.Nonempty)
    (hX0_ne : X0.Nonempty) (hγ0 : 0 < γ0) {r s : ℕ} :
    uniformGridRawMoment r s
        (fun x : ↥Xi => fun y : ↥Xj =>
          if (x : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0) ≤
      ((X0.card : ℝ) / (Xi.card : ℝ)) ^ r * ((X0.card : ℝ) / (Xj.card : ℝ)) ^ s *
        uniformGridRawMoment r s (f0kernel489 X0 W0 γ0) := by
  classical
  set Fi : ↥Xi → ↥Xj → ℝ := fun x y =>
    if (x : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0 with hFidef
  set F0 : ↥X0 → ↥X0 → ℝ := f0kernel489 X0 W0 γ0 with hF0def
  have hF0nn : ∀ x y : ↥X0, 0 ≤ F0 x y := fun x y => f0kernel489_nonneg494 hγ0 x y
  have hcommon_nn : ∀ xs : Fin r → ↥X0, 0 ≤ Sub436Prefix435.common F0 xs := by
    intro xs
    unfold Sub436Prefix435.common weightedExpect
    exact Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg y)
      (Finset.prod_nonneg fun i _ => hF0nn _ _)
  have hcommonK_nn : ∀ xs : Fin r → ↥Xi, 0 ≤ Sub436Prefix435.common Fi xs := by
    intro xs
    unfold Sub436Prefix435.common weightedExpect
    refine Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg y) ?_
    exact Finset.prod_nonneg fun i _ => by
      show (0 : ℝ) ≤ (if ((xs i : ↥Xi) : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0)
      split_ifs
      · exact inv_nonneg.mpr hγ0.le
      · exact le_rfl
  have hstep1 : ∀ xs : Fin r → ↥Xi,
      (Sub436Prefix435.common Fi xs) ^ s ≤
        ((X0.card : ℝ) / (Xj.card : ℝ)) ^ s *
          (Sub436Prefix435.common F0
            (fun a => ⟨((xs a : ↥Xi) : ZMod N), hXi (xs a).2⟩)) ^ s := by
    intro xs
    have hle : Sub436Prefix435.common Fi xs ≤
        ((X0.card : ℝ) / (Xj.card : ℝ)) *
          Sub436Prefix435.common F0
            (fun a => ⟨((xs a : ↥Xi) : ZMod N), hXi (xs a).2⟩) :=
      common_le494 (W0 := W0) hXi hXj hXj_ne hX0_ne hγ0 xs
    have hpow := pow_le_pow_left₀ (hcommonK_nn xs) hle s
    rwa [mul_pow] at hpow
  have hgridXi : uniformGridRawMoment r s Fi =
      weightedExpect uniformWeight (fun xs : Fin r → ↥Xi =>
        (Sub436Prefix435.common Fi xs) ^ s) :=
    Sub436Prefix435.grid s r Fi
  have hgridX0 : uniformGridRawMoment r s F0 =
      weightedExpect uniformWeight (fun xs : Fin r → ↥X0 =>
        (Sub436Prefix435.common F0 xs) ^ s) :=
    Sub436Prefix435.grid s r F0
  rw [hgridXi]
  calc weightedExpect uniformWeight (fun xs : Fin r → ↥Xi =>
          (Sub436Prefix435.common Fi xs) ^ s)
      ≤ weightedExpect uniformWeight (fun xs : Fin r → ↥Xi =>
          ((X0.card : ℝ) / (Xj.card : ℝ)) ^ s *
            (Sub436Prefix435.common F0
              (fun a => ⟨((xs a : ↥Xi) : ZMod N), hXi (xs a).2⟩)) ^ s) := by
        unfold weightedExpect
        exact Finset.sum_le_sum fun xs _ =>
          mul_le_mul_of_nonneg_left (hstep1 xs) (uniformWeight_nonneg xs)
    _ = ((X0.card : ℝ) / (Xj.card : ℝ)) ^ s *
          weightedExpect uniformWeight (fun xs : Fin r → ↥Xi =>
            (Sub436Prefix435.common F0
              (fun a => ⟨((xs a : ↥Xi) : ZMod N), hXi (xs a).2⟩)) ^ s) :=
        weightedExpect_mul_left _ _ _
    _ ≤ ((X0.card : ℝ) / (Xj.card : ℝ)) ^ s *
          (((X0.card : ℝ) / (Xi.card : ℝ)) ^ r *
            weightedExpect uniformWeight (fun xs : Fin r → ↥X0 =>
              (Sub436Prefix435.common F0 xs) ^ s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact expect_pi_coe_le494 hXi hXi_ne hX0_ne
          (fun xs => (Sub436Prefix435.common F0 xs) ^ s)
          (fun xs => pow_nonneg (hcommon_nn xs) s)
    _ = ((X0.card : ℝ) / (Xi.card : ℝ)) ^ r *
          ((X0.card : ℝ) / (Xj.card : ℝ)) ^ s *
          uniformGridRawMoment r s F0 := by
        rw [← hgridX0]
        ring

/-- Full-`X0` grid moment from `MomentKM492avg` at one exponent
(Sub536 `mom489_of_MomentKM492avg` grid step). -/
theorem grid_le_of_avg494 {k N : ℕ} {X0 : Finset (ZMod N)} {γ0 εeq : ℝ}
    (hAvg : MomentKM492avg (k := k) X0 (W0of X0) γ0 εeq)
    {r s : ℕ} (hr : r = 2 ∨ r = 2 * k) :
    uniformGridRawMoment r s (f0kernel489 X0 (W0of X0) γ0) ≤ (1 + εeq) ^ s := by
  rw [Sub436Prefix435.grid]
  show weightedExpect uniformWeight
      (fun xs : Fin r → ↥X0 => (gram492 X0 (W0of X0) γ0 xs) ^ s) ≤ (1 + εeq) ^ s
  exact hAvg r hr s

/-! ## §3. Numeric budget: restriction cost absorbed -/

theorem eta494_mul_d {k : ℕ} (hk : 0 < k) :
    eta494 k * (9216 * (k : ℝ) ^ 2) = 1 / 10000 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold eta494
  field_simp

/-- **Restriction budget**: `((1-η)⁻¹)^r ((1-η)⁻¹)^s (1+εeq)^s ≤ 2^q`
whenever `r ≤ q`, `s ≤ (9216k²)·q`.  Via `(1-η)⁻¹ ≤ exp(2η)`,
`1+εeq ≤ exp(εeq)`, and `(εeq + 2η)(9216k²) ≤ 3/10000 ≤ log 2`. -/
theorem budget494 {k : ℕ} (hk : 0 < k) {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    {r s q : ℕ} (hr : (r : ℝ) ≤ (q : ℝ)) (hs : (s : ℝ) ≤ (9216 * (k : ℝ) ^ 2) * (q : ℝ)) :
    ((1 - eta494 k)⁻¹) ^ r * ((1 - eta494 k)⁻¹) ^ s * (1 + εeq) ^ s ≤
      (2 : ℝ) ^ q := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ k := hk
  have hdpos : (0 : ℝ) < 9216 * (k : ℝ) ^ 2 := by positivity
  obtain ⟨-, -, hεd⟩ := eps_budget490 hk hε0 hεbudget
  have hηd : eta494 k * (9216 * (k : ℝ) ^ 2) = 1 / 10000 := eta494_mul_d hk
  have hηpos : 0 < eta494 k := eta494_pos hk
  have hηhalf : eta494 k ≤ 1 / 2 := eta494_le_half hk1
  have hηle : eta494 k ≤ 1 / 10000 := by
    have hd1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [one_le_pow₀ hk1R (n := 2)]
    calc eta494 k = eta494 k * 1 := by ring
      _ ≤ eta494 k * (9216 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hd1 hηpos.le
      _ = 1 / 10000 := hηd
  have hbaseη : (1 - eta494 k)⁻¹ ≤ Real.exp (2 * eta494 k) := by
    have h1 : (1 - eta494 k)⁻¹ ≤ 1 + 2 * eta494 k := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < 1 - eta494 k)]
      nlinarith [hηpos.le, hηhalf]
    have h2 : 1 + 2 * eta494 k ≤ Real.exp (2 * eta494 k) := by
      have h := Real.add_one_le_exp (2 * eta494 k)
      linarith
    exact le_trans h1 h2
  have hbaseε : (1 + εeq) ≤ Real.exp εeq := by
    have h := Real.add_one_le_exp εeq
    linarith
  have hnnη : (0 : ℝ) ≤ (1 - eta494 k)⁻¹ :=
    inv_nonneg.mpr (by linarith [eta494_le_half hk1])
  have hexp_le : ((1 - eta494 k)⁻¹) ^ r * ((1 - eta494 k)⁻¹) ^ s * (1 + εeq) ^ s ≤
      Real.exp (2 * eta494 k * (r : ℝ) + 2 * eta494 k * (s : ℝ) + εeq * (s : ℝ)) := by
    have h1 : ((1 - eta494 k)⁻¹) ^ r ≤ Real.exp (2 * eta494 k * (r : ℝ)) := by
      calc ((1 - eta494 k)⁻¹) ^ r ≤ (Real.exp (2 * eta494 k)) ^ r :=
            pow_le_pow_left₀ hnnη hbaseη r
        _ = Real.exp (2 * eta494 k * (r : ℝ)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
    have h2 : ((1 - eta494 k)⁻¹) ^ s ≤ Real.exp (2 * eta494 k * (s : ℝ)) := by
      calc ((1 - eta494 k)⁻¹) ^ s ≤ (Real.exp (2 * eta494 k)) ^ s :=
            pow_le_pow_left₀ hnnη hbaseη s
        _ = Real.exp (2 * eta494 k * (s : ℝ)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
    have h3 : (1 + εeq) ^ s ≤ Real.exp (εeq * (s : ℝ)) := by
      calc (1 + εeq) ^ s ≤ (Real.exp εeq) ^ s :=
            pow_le_pow_left₀ (by linarith) hbaseε s
        _ = Real.exp (εeq * (s : ℝ)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
    calc ((1 - eta494 k)⁻¹) ^ r * ((1 - eta494 k)⁻¹) ^ s * (1 + εeq) ^ s
        ≤ Real.exp (2 * eta494 k * (r : ℝ)) * Real.exp (2 * eta494 k * (s : ℝ)) *
            Real.exp (εeq * (s : ℝ)) := by
          apply mul_le_mul _ h3 (pow_nonneg (by linarith) s)
            (by positivity)
          exact mul_le_mul h1 h2 (pow_nonneg hnnη s) (by positivity)
      _ = Real.exp (2 * eta494 k * (r : ℝ) + 2 * eta494 k * (s : ℝ) +
            εeq * (s : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hεs : εeq * (s : ℝ) ≤ (q : ℝ) / 10000 := by
    calc εeq * (s : ℝ) ≤ εeq * ((9216 * (k : ℝ) ^ 2) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hs hε0
      _ = (εeq * (9216 * (k : ℝ) ^ 2)) * (q : ℝ) := by ring
      _ ≤ (1 / 10000) * (q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hqnn
          rw [mul_comm] at hεd
          exact hεd
      _ = (q : ℝ) / 10000 := by ring
  have hηrs : 2 * eta494 k * ((r : ℝ) + (s : ℝ)) ≤ (q : ℝ) / 2500 := by
    have hsum : (r : ℝ) + (s : ℝ) ≤ (q : ℝ) + (9216 * (k : ℝ) ^ 2) * (q : ℝ) :=
      add_le_add hr hs
    calc 2 * eta494 k * ((r : ℝ) + (s : ℝ))
        ≤ 2 * eta494 k * ((q : ℝ) + (9216 * (k : ℝ) ^ 2) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * (q : ℝ) * (eta494 k + eta494 k * (9216 * (k : ℝ) ^ 2)) := by ring
      _ ≤ 2 * (q : ℝ) * (1 / 10000 + 1 / 10000) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hηd]
          exact add_le_add hηle le_rfl
      _ = (q : ℝ) / 2500 := by ring
  have hexp_arg : 2 * eta494 k * (r : ℝ) + 2 * eta494 k * (s : ℝ) +
        εeq * (s : ℝ) ≤ (q : ℝ) * Real.log 2 := by
    have e : 2 * eta494 k * (r : ℝ) + 2 * eta494 k * (s : ℝ) =
        2 * eta494 k * ((r : ℝ) + (s : ℝ)) := by ring
    rw [e]
    have h1 : (q : ℝ) / 2500 + (q : ℝ) / 10000 = (q : ℝ) * (1 / 2000) := by ring
    have h2 : (q : ℝ) * (1 / 2000) ≤ (q : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hlog2]) hqnn
    linarith [hηrs, hεs]
  calc ((1 - eta494 k)⁻¹) ^ r * ((1 - eta494 k)⁻¹) ^ s * (1 + εeq) ^ s
      ≤ Real.exp (2 * eta494 k * (r : ℝ) + 2 * eta494 k * (s : ℝ) +
          εeq * (s : ℝ)) := hexp_le
    _ ≤ Real.exp ((q : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_arg
    _ = (2 : ℝ) ^ q := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-! ## §4. Stronger Bohr volume bound with the `(1-η)` factor -/

/-- `exp(-(10^6 k^10 H^7)) ≤ ((1-η)/2)·(ρ/10)^|Γ|`: Sub515
`exp_bound488` with the extra `(1-η)` from the slack
`608000 H² + 2 ≤ 10^6 k^10 H^7`. -/
theorem exp494_le {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000) :
    Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) ≤
      ((1 - eta494 k) / 2) * ((rho488 k / 10) ^ Γ.card) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨-, hexp608⟩ := exp_bound488 (N := N) hk1 hΓcard
  have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
  have hHnn : (0 : ℝ) ≤ H442 k := (H442_pos k).le
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk10 : (1024 : ℝ) ≤ (k : ℝ) ^ 10 := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ (k : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hk2R 10
  have hH72 : (H442 k) ^ 2 ≤ (H442 k) ^ 7 := pow_le_pow_right₀ hH1 (by norm_num)
  have hH2ge1 : (1 : ℝ) ≤ (H442 k) ^ 2 := one_le_pow₀ hH1
  have hexp_arg : 608000 * (H442 k) ^ 2 + 2 ≤
      1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7 := by
    have hmul : (1024 : ℝ) * (H442 k) ^ 2 ≤ (k : ℝ) ^ 10 * (H442 k) ^ 7 :=
      mul_le_mul hk10 hH72 (pow_nonneg hHnn 2) (by norm_num)
    nlinarith [hmul, hH2ge1, sq_nonneg (H442 k)]
  have hηhalf : eta494 k ≤ 1 / 2 := eta494_le_half hk1
  have hfactor : Real.exp (-2) ≤ (1 - eta494 k) / 2 := by
    have hlog14 : (-2 : ℝ) ≤ Real.log (1 / 4) := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hlog2le : Real.log 2 ≤ 1 := log_two_le_one442
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog4]
      simp
      linarith
    have h1 : Real.exp (-2) ≤ 1 / 4 := by
      calc Real.exp (-2) ≤ Real.exp (Real.log (1 / 4)) :=
            Real.exp_le_exp.mpr hlog14
        _ = 1 / 4 := Real.exp_log (by norm_num)
    linarith
  calc Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7))
      ≤ Real.exp (-(608000 * (H442 k) ^ 2) + (-2)) := by
        apply Real.exp_le_exp.mpr
        linarith [hexp_arg]
    _ = Real.exp (-(608000 * (H442 k) ^ 2)) * Real.exp (-2) := by
        rw [Real.exp_add]
    _ ≤ Real.exp (-(608000 * (H442 k) ^ 2)) * ((1 - eta494 k) / 2) :=
        mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
    _ = ((1 - eta494 k) / 2) * Real.exp (-(608000 * (H442 k) ^ 2)) := by ring
    _ ≤ ((1 - eta494 k) / 2) * ((rho488 k / 10) ^ Γ.card) := by
        have hηnn : (0 : ℝ) ≤ (1 - eta494 k) / 2 := by
          have h := eta494_pos (show 0 < k by omega)
          linarith [eta494_le_half hk1]
        exact mul_le_mul_of_nonneg_left hexp608 hηnn

/-! ## §5. What the variance budget discharges (Sub537 form, full target) -/

/-- **Kept mass over the full target from the `L²` variance budget**
(Sub537 `kept492_of_variance492`, i.e. `KM492_of_variance492` fed into
`kept_mass492_of_KM492` at a produced tuple): `∃ K ⊆ X0` of mass
`≥ (1-η)|X0|` with `rowMeanZ491 ≥ 1 - 1/(9216k²)` on `K`, where the
row mean is over the *full* `X0`.  This is the kept set of Sub529
`kept491`.  It is *not* RowKept494: RowKept494 needs row means over
the trimmed targets `X' j`, and the variance budget for those is the
remaining analytic input (see `.md`). -/
theorem kept491494_of_variance492 {k N : ℕ} [NeZero N] (hk : 0 < k)
    {X0 : Finset (ZMod N)} {γ0 V : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hvar : (∑ x ∈ X0, (rowMeanZ491 X0 (W0of X0) γ0 x - 1) ^ 2) ≤
      V * (X0.card : ℝ))
    (hV : V ≤ 1 / (20000 * (9216 * (k : ℝ) ^ 2) ^ 3)) :
    ∃ K : Finset (ZMod N), K ⊆ X0 ∧
      (1 - eta494 k) * ((X0.card : ℝ)) ≤ ((K.card : ℝ)) ∧
      ∀ x ∈ K, 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        rowMeanZ491 X0 (W0of X0) γ0 x := by
  obtain ⟨hmass, -⟩ := kept492_of_variance492 hk hX0 hγ0 hvar hV
  refine ⟨kept491 (k := k) X0 (W0of X0) γ0, Finset.filter_subset _ _, ?_, ?_⟩
  · exact hmass
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-! ## §6. Main assembly: `sameCentre_dom494` -/

/-- **Same-centre Dom438 modulo RowKept494 + MomentKM492avg.**
Adaptation of Sub519 `sameCentre_dom489` (Sub519Dom2:330) with the
pointwise Row over `X0` replaced by the trimmed family of
RowKept494 and Mom489 over `X0` replaced by MomentKM492avg over
`X0` + restriction (§2–§3).  Conclusion mirrors Sub519's Dom438
package, with `X'` the trimmed family, `m = min_i |X' i|` (existentially),
the `608000·H²` floor stated against `|X0|` (not `m`), and the
trimmed-mass / trimmed-Row fields appended. -/
theorem sameCentre_dom494 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0)
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hRowKept : RowKept494 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)))
    (hAvg : MomentKM492avg (k := k) (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
      εeq) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤
        ((piece488 S (bohrSet Γ (rho488 k)) x0).card : ℝ) ∧
      (∀ i, X' i ⊆ piece488 S (bohrSet Γ (rho488 k)) x0) ∧
      (∀ i, (1 - eta494 k) *
        ((piece488 S (bohrSet Γ (rho488 k)) x0).card : ℝ) ≤ ((X' i).card : ℝ)) ∧
      (∀ i j, i < j → ∀ x : ↥(X' i),
        1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
          weightedExpect uniformWeight (kernel455 X' W γ i j x)) ∧
      (∀ j, W j = W0of (piece488 S (bohrSet Γ (rho488 k)) x0)) ∧
      (∀ j, γ j = gamma0of (bohrSet Γ (rho488 k))
        (piece488 S (bohrSet Γ (rho488 k)) x0)) := by
  classical
  set B : Finset (ZMod N) := bohrSet Γ (rho488 k) with hBdef
  set α : ℝ := alpha488 S with hαdef
  set X0 : Finset (ZMod N) := piece488 S B x0 with hX0def
  set W0 : Finset (ZMod N) := W0of X0 with hW0def
  set γ0 : ℝ := gamma0of B X0 with hγ0def
  have hk1 : 1 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hαpos : 0 < α := alpha488_pos hSne
  have hαle1 : α ≤ 1 := alpha488_le_one S
  have hρpos : 0 < rho488 k := rho488_pos hk0
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hdens0' : α / 2 ≤ ((X0.card : ℝ)) / (B.card : ℝ) := hdens0
  have hX0card_ge : α * (B.card : ℝ) / 2 ≤ (X0.card : ℝ) := by
    have hmul := (le_div_iff₀ hBcardpos).mp hdens0'
    have e : α * (B.card : ℝ) / 2 = (α / 2) * (B.card : ℝ) := by ring
    rw [e]
    exact hmul
  have hmposX0 : 0 < X0.card := by
    have hposR : (0 : ℝ) < (X0.card : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < α * (B.card : ℝ) / 2) hX0card_ge
    exact_mod_cast hposR
  have hX0ne : X0.Nonempty := Finset.card_pos.mp hmposX0
  have hγ0eq : γ0 = ((X0.card : ℝ)) / (B.card : ℝ) := by
    rw [hγ0def]
    unfold gamma0of
    rw [W0of_card489 hNodd X0]
  have hγ_ge : α / 2 ≤ γ0 := by rw [hγ0eq]; exact hdens0'
  have hγpos : 0 < γ0 := lt_of_lt_of_le (half_pos hαpos) hγ_ge
  have hγle1 : γ0 ≤ 1 := by
    rw [hγ0eq]
    exact div_le_one_of_le₀ (by exact_mod_cast piece488_card_le) (Nat.cast_nonneg _)
  have hγsq : α ^ 2 / 2 ≤ γ0 := by
    have hα2le : α ^ 2 ≤ α := by
      have h := mul_le_mul_of_nonneg_left hαle1 hαpos.le
      rw [pow_two]
      simpa using h
    have h1 : α ^ 2 / 2 ≤ α / 2 := by linarith [hα2le]
    exact le_trans h1 hγ_ge
  have hγexp : Real.exp (-(C442g * H442 k)) ≤ γ0 := by
    have hlogαinv : Real.log α⁻¹ ≤ 4000 * H442 k :=
      log_alpha_inv_le442 hk2 hαlow
    rw [Real.log_inv] at hlogαinv
    have hexp4000 : Real.exp (-(4000 * H442 k)) ≤ α := by
      have h1 : -(4000 * H442 k) ≤ Real.log α := by linarith [hlogαinv]
      calc Real.exp (-(4000 * H442 k)) ≤ Real.exp (Real.log α) :=
            Real.exp_le_exp.mpr h1
        _ = α := Real.exp_log hαpos
    have h5000 : Real.exp (-(5000 * H442 k)) ≤ α / 2 := by
      have e : Real.exp (-(5000 * H442 k)) =
          Real.exp (-(4000 * H442 k)) * Real.exp (-(1000 * H442 k)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h1000 : Real.exp (-(1000 * H442 k)) ≤ 1 / 2 := by
        have hle : -(1000 * H442 k) ≤ -Real.log 2 := by
          have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
          linarith [log_two_le_one442, hH1]
        calc Real.exp (-(1000 * H442 k)) ≤ Real.exp (-Real.log 2) :=
              Real.exp_le_exp.mpr hle
          _ = 1 / 2 := by
              rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              norm_num
      calc Real.exp (-(5000 * H442 k))
          = Real.exp (-(4000 * H442 k)) * Real.exp (-(1000 * H442 k)) := e
        _ ≤ α * (1 / 2) :=
            mul_le_mul hexp4000 h1000 (Real.exp_pos _).le hαpos.le
        _ = α / 2 := by ring
    have hC : C442g * H442 k = 5000 * H442 k := by unfold C442g; ring
    rw [hC]
    exact le_trans h5000 hγ_ge
  have hXS : X0 ⊆ S := piece488_subset
  have hWS : ∀ w ∈ W0, ∃ z ∈ S, w = z + z := by
    intro w hw
    rw [hW0def] at hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
    exact ⟨z, hXS hz, hzw.symm⟩
  have hBcard_ge : ((rho488 k / 10) ^ Γ.card) * (N : ℝ) ≤ (B.card : ℝ) :=
    bohr488_card_ge hk1
  obtain ⟨hexpBnd, hexp608⟩ := exp_bound488 (N := N) hk1 hΓcard
  have hVol608 : (N : ℝ) * α * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤
      (X0.card : ℝ) := by
    have h2 : (N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2)) ≤ (B.card : ℝ) := by
      have hle1 : (N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2)) ≤
          (N : ℝ) * ((rho488 k / 10) ^ Γ.card) :=
        mul_le_mul_of_nonneg_left hexp608 (Nat.cast_nonneg _)
      have hle2 : (N : ℝ) * ((rho488 k / 10) ^ Γ.card) =
          ((rho488 k / 10) ^ Γ.card) * (N : ℝ) := by ring
      exact le_trans hle1 (hle2 ▸ hBcard_ge)
    have hle3 : α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) ≤
        α * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_left h2 hαpos.le
    have e : (N : ℝ) * α * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 =
        α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) / 2 := by ring
    rw [e]
    calc α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) / 2
        ≤ α * (B.card : ℝ) / 2 :=
          div_le_div_of_nonneg_right hle3 (by norm_num)
      _ ≤ (X0.card : ℝ) := hX0card_ge
  -- Trimmed family from RowKept494.
  obtain ⟨X', hX'sub, hmass, hRowK⟩ := hRowKept
  have hηpos1 : (0 : ℝ) < 1 - eta494 k := one_sub_eta494_pos hk1
  have hX'ne : ∀ i, (X' i).Nonempty := by
    intro i
    have hposR : (0 : ℝ) < ((X' i).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hηpos1 (by exact_mod_cast hmposX0)) (hmass i)
    exact Finset.card_pos.mp (by exact_mod_cast hposR)
  have hX'cardpos : ∀ i, (0 : ℝ) < ((X' i).card : ℝ) := fun i =>
    by exact_mod_cast Finset.card_pos.mpr (hX'ne i)
  -- `m = min_i |X' i|`.
  have himgne : (Finset.univ.image (fun i => (X' i).card)).Nonempty := by
    refine ⟨(X' ⟨0, hk0⟩).card, Finset.mem_image.mpr ⟨⟨0, hk0⟩, Finset.mem_univ _, rfl⟩⟩
  set m : ℕ := (Finset.univ.image (fun i => (X' i).card)).min' himgne with hmdef
  have hm_mem : m ∈ Finset.univ.image (fun i => (X' i).card) :=
    Finset.min'_mem _ _
  obtain ⟨i0, -, hi0card⟩ := Finset.mem_image.mp hm_mem
  have hmle : ∀ i, m ≤ (X' i).card := by
    intro i
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hmass_m : (1 - eta494 k) * ((X0.card : ℝ)) ≤ (m : ℝ) := by
    have h := hmass i0
    rw [hi0card] at h
    exact h
  have hmpos : 0 < m := by
    have hposR : (0 : ℝ) < (m : ℝ) :=
      lt_of_lt_of_le (mul_pos hηpos1 (by exact_mod_cast hmposX0)) hmass_m
    exact_mod_cast hposR
  -- Volume floor at `m` via the stronger exponential bound.
  have hVol_m : Vol438 1000000 α k N m := by
    have hexp494 := exp494_le (N := N) hk2 hΓcard
    have hvol_exp : (N : ℝ) * α *
        Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7)) ≤ (m : ℝ) := by
      calc (N : ℝ) * α * Real.exp (-(1000000 * (k : ℝ) ^ 10 * (H442 k) ^ 7))
          ≤ (N : ℝ) * α * (((1 - eta494 k) / 2) * ((rho488 k / 10) ^ Γ.card)) :=
            mul_le_mul_of_nonneg_left hexp494
              (mul_nonneg (Nat.cast_nonneg _) hαpos.le)
        _ = α * (((rho488 k / 10) ^ Γ.card) * (N : ℝ)) * ((1 - eta494 k) / 2) := by
            ring
        _ ≤ α * (B.card : ℝ) * ((1 - eta494 k) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith [hηpos1, eta494_pos hk0])
            exact mul_le_mul_of_nonneg_left hBcard_ge hαpos.le
        _ = (1 - eta494 k) * (α * (B.card : ℝ) / 2) := by ring
        _ ≤ (1 - eta494 k) * ((X0.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hX0card_ge hηpos1.le
        _ ≤ (m : ℝ) := hmass_m
    unfold Vol438
    exact hvol_exp
  have hDom : Dom438 X' (fun _ : Fin k => γ0) m :=
    dom438_arith 1000000 (by norm_num) hk2 hmpos hmle hVol_m
      hαlow hαle1 (fun j => hγsq) hthr
  have hXS' : ∀ i, X' i ⊆ S := fun i => (hX'sub i).trans hXS
  -- Kernel bound `Bnd = 2/α`.
  have hBnd1 : (1 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]
    linarith [hαle1, hαpos]
  have hγB : (γ0)⁻¹ ≤ 2 / α := by
    have h := inv_anti₀ (half_pos hαpos) hγ_ge
    rwa [inv_div] at h
  have hFB : ∀ i j, i < j → ∀ (x_1 : ↥((X') i)) (y : ↥((X') j)),
      0 ≤ kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j x_1 y ∧
        kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j x_1 y ≤ 2 / α :=
    kernel455_bounds455 (X' := X') (W := fun _ : Fin k => W0)
      (N := N) hBnd1 (fun j => hγB) (fun j => hγpos)
  -- Row test from RowKept494 via the conversion lemma.
  have hrow : ∀ i j, i < j → ∀ x : ↥(X' i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight
          (kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j x) := by
    intro i j hij x
    have h := hRowK i j hij ⟨(x : ZMod N), hX'sub i x.2⟩ x.2
    have heq : weightedExpect uniformWeight
          (kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j x) =
        weightedExpect uniformWeight
          (fun y : ↥(X' j) => kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
            (fun _ : Fin k => γ0) i j ⟨(x : ZMod N), hX'sub i x.2⟩
            ⟨(y : ZMod N), hX'sub j y.2⟩) := rfl
    rw [heq, weightedExpect_kernel455_of_rowMean494 hX'sub]
    exact h
  -- Restriction factors `|X0|/|X' i| ≤ (1-η)⁻¹`.
  have hfactor : ∀ i, ((X0.card : ℝ)) / ((X' i).card : ℝ) ≤ (1 - eta494 k)⁻¹ := by
    intro i
    rw [div_le_iff₀ (hX'cardpos i), le_inv_mul_iff₀ hηpos1]
    exact hmass i
  -- Moment tests over trimmed parts.
  obtain ⟨p0, hp0⟩ := pow_unbounded_of_one_lt (((4 * (2 / α)) ^ k) ^ 3)
    (show (1 : ℝ) < 2 by norm_num)
  have hpL : ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ (2 * p0 + 2) :=
    le_trans hp0.le
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : p0 ≤ 2 * p0 + 2))
  have hgrid_trim : ∀ (r s q : ℕ), r = 2 ∨ r = 2 * k →
      ((r : ℝ) ≤ (q : ℝ)) → ((s : ℝ) ≤ (9216 * (k : ℝ) ^ 2) * (q : ℝ)) →
      ∀ i j, i < j →
        uniformGridRawMoment r s
            (kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j) ≤
          (2 : ℝ) ^ q := by
    intro r s q hr hrq hsq i j _
    have hrestr := grid_restrict494 (hX'sub i) (hX'sub j) (hX'ne i) (hX'ne j)
      hX0ne hγpos (r := r) (s := s) (Xi := X' i) (Xj := X' j) (X0 := X0)
      (W0 := W0) (γ0 := γ0)
    have hgrid0 := grid_le_of_avg494 hAvg hr (r := r) (s := s)
    have hbudget := budget494 hk0 hε0 hεbudget hrq hsq (r := r) (s := s) (q := q)
    have hfi : ((X0.card : ℝ) / ((X' i).card : ℝ)) ^ r ≤ ((1 - eta494 k)⁻¹) ^ r :=
      pow_le_pow_left₀ (by positivity) (hfactor i) r
    have hfj : ((X0.card : ℝ) / ((X' j).card : ℝ)) ^ s ≤ ((1 - eta494 k)⁻¹) ^ s :=
      pow_le_pow_left₀ (by positivity) (hfactor j) s
    have hgrid0nn : (0 : ℝ) ≤ uniformGridRawMoment r s (f0kernel489 X0 W0 γ0) := by
      rw [Sub436Prefix435.grid]
      unfold weightedExpect
      refine Finset.sum_nonneg fun xs _ => mul_nonneg (uniformWeight_nonneg xs) ?_
      apply pow_nonneg
      unfold Sub436Prefix435.common weightedExpect
      exact Finset.sum_nonneg fun y _ => mul_nonneg (uniformWeight_nonneg y)
        (Finset.prod_nonneg fun a _ => f0kernel489_nonneg494 hγpos _ _)
    calc uniformGridRawMoment r s
            (kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j)
        ≤ ((X0.card : ℝ) / ((X' i).card : ℝ)) ^ r *
            ((X0.card : ℝ) / ((X' j).card : ℝ)) ^ s *
            uniformGridRawMoment r s (f0kernel489 X0 W0 γ0) := hrestr
      _ ≤ ((1 - eta494 k)⁻¹) ^ r * ((1 - eta494 k)⁻¹) ^ s * (1 + εeq) ^ s := by
          have hnnη : (0 : ℝ) ≤ (1 - eta494 k)⁻¹ := inv_nonneg.mpr hηpos1.le
          apply mul_le_mul _ hgrid0 hgrid0nn
            (mul_nonneg (pow_nonneg hnnη r) (pow_nonneg hnnη s))
          exact mul_le_mul hfi hfj
            (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) s)
            (pow_nonneg hnnη r)
      _ ≤ (2 : ℝ) ^ q := hbudget
  have hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (2 * p0 + 2 + 1))
        (kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j) ≤
        (2 : ℝ) ^ (2 * p0 + 2 + 1) := by
    intro i j hij
    apply hgrid_trim 2 ((9216 * k ^ 2) * (2 * p0 + 2 + 1)) (2 * p0 + 2 + 1)
      (Or.inl rfl) _ _ i j hij
    · have hcast : ((2 : ℕ) : ℝ) ≤ ((2 * p0 + 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ 2 * p0 + 2 + 1)
      exact hcast
    · have hcast : (((9216 * k ^ 2) * (2 * p0 + 2 + 1) : ℕ) : ℝ) =
          (9216 * (k : ℝ) ^ 2) * ((2 * p0 + 2 + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
  have hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * (2 * p0 + 2))
        (kernel455 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) i j) ≤
        (2 : ℝ) ^ (k * (2 * p0 + 2)) := by
    intro i j hij
    apply hgrid_trim (2 * k) (k * (2 * p0 + 2)) (k * (2 * p0 + 2))
      (Or.inr rfl) _ _ i j hij
    · have hcast : ((2 * k : ℕ) : ℝ) ≤ ((k * (2 * p0 + 2) : ℕ) : ℝ) := by
        have hle : 2 * k ≤ k * (2 * p0 + 2) := by
          rw [Nat.mul_comm 2 k]
          exact Nat.mul_le_mul_left k (by omega)
        exact_mod_cast hle
      exact hcast
    · have h1 : ((k * (2 * p0 + 2) : ℕ) : ℝ) ≤
          (9216 * (k : ℝ) ^ 2) * ((k * (2 * p0 + 2) : ℕ) : ℝ) := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hd1 : (1 : ℝ) ≤ 9216 * (k : ℝ) ^ 2 := by
          nlinarith [one_le_pow₀ hk1R (n := 2), hk1R]
        calc ((k * (2 * p0 + 2) : ℕ) : ℝ)
            = 1 * ((k * (2 * p0 + 2) : ℕ) : ℝ) := by ring
          _ ≤ (9216 * (k : ℝ) ^ 2) * ((k * (2 * p0 + 2) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hd1 (by positivity)
      exact h1
  have hZ : 1 / (2 : ℝ) ^ k ≤ Z438 X' (fun _ : Fin k => W0) (fun _ : Fin k => γ0) :=
    terminal_Z455 (fun i => hX'ne i) hBnd1 (by omega : 2 ≤ 2 * p0 + 2)
      ⟨p0 + 1, by ring⟩ hpL hFB hrow hC2 hG2k
  refine ⟨X', fun _ : Fin k => W0, fun _ : Fin k => γ0, m, hmpos, hmle,
    fun j => hγpos, fun j => hγle1, fun j => hγexp, fun j => hγsq, hXS',
    fun j w hw => hWS w hw, hZ, hDom, hVol_m, fun j => hγ_ge, hVol608,
    hX'sub, hmass, hrow, fun j => rfl, fun j => rfl⟩

/-- Configuration from the same-centre Dom494 package: Sub440
`config438_of_count` applied to `sameCentre_dom494`. -/
theorem config494_of_sameCentre {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0)
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hRowKept : RowKept494 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)))
    (hAvg : MomentKM492avg (k := k) (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
      εeq) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j : Fin k, i < j → ∃ z ∈ S, a i + a j = z + z := by
  obtain ⟨X', W, γ, m, hmpos, hmle, hγpos, -, -, -, hXS, hWS, hZ, hDom, -,
    -, -, -, -, -, -, -⟩ :=
    sameCentre_dom494 hk2 hNodd hSne hαlow hthr hΓcard hdens0 hε0 hεbudget
      hRowKept hAvg
  exact config438_of_count hmpos hmle hγpos hXS hWS hZ hDom

/-- **Existence form:** the good shift `x0` is chosen unconditionally
(Sub519 `exists_good_shift489`, first moment); RowKept494 +
MomentKM492avg are required at every good shift. -/
theorem exists_sameCentre_dom494 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {εeq : ℝ} (hε0 : 0 ≤ εeq)
    (hεbudget : εeq ≤ 1 / (10000 * (9216 * (k : ℝ) ^ 2)))
    (hInterfaces : ∀ x0 : ZMod N,
      alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0 →
      RowKept494 k (piece488 S (bohrSet Γ (rho488 k)) x0)
        (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
        (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)) ∧
      MomentKM492avg (k := k) (piece488 S (bohrSet Γ (rho488 k)) x0)
        (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
        (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
        εeq) :
    ∃ x0 : ZMod N, ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) := by
  have hBne : (bohrSet Γ (rho488 k)).Nonempty :=
    ⟨0, zero_mem_bohrSet (rho488_pos (by omega)).le⟩
  obtain ⟨x0, hdens0, -⟩ := exists_good_shift489 hSne hBne
  obtain ⟨hRowKept, hAvg⟩ := hInterfaces x0 hdens0
  obtain ⟨X', W, γ, m, hmpos, hmle, hγpos, hγle1, hγexp, hγsq, hXS, hWS, hZ,
    hDom, hVol, hγge, -, -, -, -, -, -⟩ :=
    sameCentre_dom494 hk2 hNodd hSne hαlow hthr hΓcard hdens0 hε0 hεbudget
      hRowKept hAvg
  exact ⟨x0, X', W, γ, m, hmpos, hmle, hγpos, hγle1, hγexp, hγsq, hXS, hWS,
    hZ, hDom, hVol, hγge⟩

#print axioms sameCentre_dom494
#print axioms config494_of_sameCentre
#print axioms exists_sameCentre_dom494
#print axioms kept491494_of_variance492
#print axioms grid_restrict494
#print axioms budget494

end
end Erdos787Analytic.Sub545Dom
