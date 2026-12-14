import Erdos787Analytic.Sub275InitMaxEquid
import Erdos787Analytic.Sub273Retention

/-!
# Sub261 (scratch): salvage of `SummedIntMid251` via a maximising centre?

Scratch only: `C:\Temp\opencode\sub261_z0max.lean`
(+ `sub261_z0max.md`, `sub261_numeric.py`, `sub261_big*.py`).
Built against in-tree oleans (Sub275InitMaxEquid, Sub273Retention,
Sub251SummedEquid, Sub249ReachDense, Sub160AlignedIteration,
Sub161HstepDischarge); no in-tree file edited.
Verify with `lake env lean C:\Temp\opencode\sub261_z0max.lean`
from `C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once).

## Verdict (details in `sub261_z0max.md`; numerics in the `.py` files)

1. **`init160`'s `z₀` is not a maximiser — it is only an
   average-achieving translate, obtained by contradiction.**
   Verbatim (`Sub160AlignedIteration.lean:1534-1603`, the double-count
   block of `init160`'s proof): the comment is
   `-- Double count: Σ_z |T₀ ∩ (z+B₀)| = |T₀|·|B₀|`; `hsum_eq` proves
   that identity; then
   `obtain ⟨z0, hz0⟩ : ∃ z : ZMod p, α0 * (B0.card : ℝ) ≤ ((T0.filter (fun t => t - z ∈ B0)).card : ℝ)`
   is proved `by_contra ... push_neg ... Finset.sum_lt_sum ... linarith`.
   The conclusion package (`Sub160:1484-1503`) retains exactly
   `α0 ≤ |T_init|/|B_init|` (`β_init ≥ α₀`) from this choice — there is
   no `∀ z, |T₀ ∩ (z+B₀)| ≤ |T₀ ∩ B_init|` component, and no
   Fourier-weighted/cubic maximality.  The docstring phrase
   "a maximizing translate `z₀` (double count)" (`Sub160:1477-1478`)
   is not matched by the proof.  Below: `sum_card_TrAt261` (the double
   count, for arbitrary `T0 B0`), `exists_average_linear261` (the
   `by_contra` criterion, restated), `exists_max_linear261` (linear
   argmax does exist by finiteness — but it is *stronger* than what
   `init160` delivers, and still does not maximise any cubic
   quantity), and `init160_average261` (extraction of exactly the
   retained components spec/maximality/`β_init ≥ α₀`).

2. **Step centres are likewise existential, not maximising.**
   `Reach249.stepFilter`/`stepHalf` (`Sub249ReachDense.lean:675-721`)
   take an arbitrary centre `z` subject only to `Inv161`,
   dissociativity and nonemptiness of the filtered trace, with
   inserted radius `radius160 Γ₀ Γ / 2`
   (`radius160 Γ₀ Γ = rho0160 Γ₀ / 2^{|Γ|−|Γ₀|}`, `Sub160:124-126`;
   `rho0160 Γ₀ = 1/(42(|Γ₀|+1))`, `Sub160:119-121`).  The
   `hstep161_discharge` trichotomy (`Sub161HstepDischarge.lean:212-296`)
   supplies such a `z` existentially (sector/spec at
   `r = radius160 Γ₀ Γ / 2`, half with side data `w, sgn`); no density-
   maximising property of `z` is stated.  `Sub162FuelBound` contains
   no centre choice at all (fuel/threshold arithmetic only).
   `base_any_centre261`/`stepFilter_any_centre261`/
   `stepHalf_any_centre261` below record the constructors verbatim in
   this form.

3. **Exact translate-averaging identity (cubic).**  With
   `TrAt261 T0 B0 z = T0 ∩ (z+B0)`, classes pulled back from `B0`
   (centre `z` on `TrAt261` = centre `0` on the `B0`-coordinate),
   `QAt261 Γ T0 B0 z = Σ_C P40((TrAt261 T0 B0 z)_C)` and
   `NT261 T0 x y w = #{z : z+x, z+y, z+w ∈ T0}`:
   `Σ_z QAt261 z = Σ_{x,y,w ∈ B0, x+y=w+w, same classKey249(Γ,0)} NT261 T0 x y w`
   (`cubic_average_identity261`).  In particular the average over `z`
   is `(1/p)·Σ_u A(u)·R_T(u)` with `A(u) = Σ_D #{(x,y)∈B_D² : y−x=u}`
   over refined classes and `R_T(u) = #{t∈T0 : t,t+u,t+u/2∈T0}`.
   The guessed closed forms are **false** in general: numerics give
   `Avg_Q = α·Σ_D|B_D|²·(0.997…)` for aligned intervals but
   `Avg_Q ≈ α³·Σ_D|B_D|²` (plus the diagonal `α|B|`) for random `T0`
   at `p=10000019` — neither `α·Σ_D|B_D|²·|T0|/p`-type nor
   `β³|B|²/16^d` is exact; the identity above is the exact statement.

4. **What averaging gives, conditionally.**  A cubic maximiser
   `z*` exists (`exists_cubic_max261`) and
   `QAt261 z* ≥ (1/p)Σ_z QAt261 z` (`avg_le_cubic_max261`).  Hence
   `SummedIntMid251` at the *specific* centre `z*` follows from the
   single remaining numeric hypothesis
   `NeedAt261 z* ≤ (1/p)Σ_z QAt261 z`
   (`summedIntMid_of_cubic_max261`; this hypothesis itself can fail —
   `T0 = B0` at `p=100003`: `Avg_Q = 56.7 < 70.1 = NeedAt261 z*` — so
   the summed form below is the correct salvage shape), and *some*
   translate `z` with
   `SummedIntMid251 Γ (fun _ => z) γ₁ (z+B0) (T0∩(z+B0))` exists under
   the summed hypothesis `Σ_z NeedAt261 z ≤ Σ_z QAt261 z`
   (`exists_translate261`).  Neither hypothesis is implied by
   `init160`'s conclusion (which has no cubic maximality at all), by
   linear maximality (numerics: at `p=10000019`, `k=7`, periodic
   `T0`, the linear maximiser `z=0` has `Q=8996044 < Avg_Q`
   rigorously `≥ 9251418`), or by spec maximality alone.  The uniform
   `β'` route remains dead regardless (Sub275:
   `no_uniform_d1_beta_three_quarters260`; at `β=0.75,d=1`,
   `β'_need≈0.829>β`).  Numerically `ratio256 = Q/Need ≥ 128` at the
   linear maximiser for every init-spec adversary tested (aligned
   interval/arc, `β=1`, `p=10000019`), and `≥128` for random/plain/
   periodic Reach-level adversaries at `p=10000019` — so no numeric
   counterexample to the *inequality* at linmax was found, but the
   implication linmax ⇒ cubic bound is not proved and is false for
   `Q ≥ Avg_Q` without spec.  Exact remaining gap: a lower bound
   `Σ_{B-triples} NT261 ≥ Σ_z NeedAt261 z` (equivalently
   `Σ_u A(u)R_T(u) ≥ …`) from spec/maximality/Roth input — not in-tree.

No `sorry`/`admit`/`axiom`/`native_decide`.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub40Midpoint
open Erdos787Analytic.Sub108LocalizedGamma
open Erdos787Analytic.Sub196InitCases
open Erdos787Analytic.Sub249ReachDense
open Erdos787Analytic.Sub251SummEquid
open Erdos787Analytic.Sub260CarryLP
open Erdos787Analytic.Sub273Retention
open Erdos787Analytic.Sub160AlignedIteration
open Erdos787Analytic.Sub161HstepDischarge

namespace Erdos787Analytic.Sub283Z0Max

set_option maxHeartbeats 1600000

/-! ## §0. Definitions: traces at a translate, cubic class-sum, need -/

/-- Trace of `T0` in the translate `z+B0` (`init160`'s `T_init` form). -/
noncomputable def TrAt261 {p : ℕ} (T0 B0 : Finset (ZMod p)) (z : ZMod p) :
    Finset (ZMod p) :=
  T0 ∩ B0.image (fun b => z + b)

/-- Summed classwise cubic count at translate `z`, classes with centre
`z` (the RHS of `SummedIntMid251` transported through
`summed_P40_eq_summed_intMid251`). -/
noncomputable def QAt261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (T0 B0 : Finset (ZMod p)) (z : ZMod p) : ℝ :=
  ∑ C : Γ → ZMod 2 × ZMod 2,
    ((P40 ((TrAt261 T0 B0 z).filter
      (fun a => classKey249 Γ (fun _ => z) a = C)) : ℕ) : ℝ)

/-- The `SummedIntMid251` threshold at translate `z` (with `|z+B0|`
replaced by `|B0|`, cf. `card_image_add261`). -/
noncomputable def NeedAt261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (T0 B0 : Finset (ZMod p)) (z : ZMod p) : ℝ :=
  (1 / 256 : ℝ) * (((TrAt261 T0 B0 z).card : ℝ) / (B0.card : ℝ)) *
    ((TrAt261 T0 B0 z).card : ℝ) ^ 2 / (8 : ℝ) ^ Γ.card

/-- Number of translates `z` with `z+x, z+y, z+w ∈ T0` (real form). -/
noncomputable def NT261 {p : ℕ} [Fact p.Prime] (T0 : Finset (ZMod p)) (x y w : ZMod p) : ℝ :=
  ∑ z : ZMod p, (if z + x ∈ T0 ∧ z + y ∈ T0 ∧ z + w ∈ T0 then (1 : ℝ) else 0)

/-- `|(z+·)B0| = |B0|` (init160's `hBinitcard`). -/
theorem card_image_add261 {p : ℕ} (B0 : Finset (ZMod p)) (z : ZMod p) :
    (B0.image (fun b => z + b)).card = B0.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hab
  exact add_left_cancel_iff.mp hab

/-- `a ∈ (z+·)B0 ↔ a−z ∈ B0`. -/
theorem mem_image_add261 {p : ℕ} {B0 : Finset (ZMod p)} (z a : ZMod p) :
    a ∈ B0.image (fun b => z + b) ↔ a - z ∈ B0 := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    rw [add_sub_cancel_left]
    exact hb
  · intro h
    exact Finset.mem_image.mpr ⟨a - z, h, by abel⟩

/-- Class key at centre `z` of `z+x` = class key at centre `0` of `x`. -/
theorem classKey249_add261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (z x : ZMod p) :
    classKey249 Γ (fun _ => z) (z + x) = classKey249 Γ (fun _ => 0) x := by
  funext γ
  simp only [classKey249, add_sub_cancel_left, sub_zero]

/-! ## §1. `init160` verbatim: double count, average criterion, extraction -/

/-- **Linear double count** (`sum_card_TrAt261`): the identity at the
heart of `init160`'s proof (`Sub160:1534-1575`), for arbitrary
`T0 B0 ⊆ ZMod p`: `Σ_z |T0 ∩ (z+B0)| = |T0|·|B0|`. -/
theorem sum_card_TrAt261 {p : ℕ} [Fact p.Prime]
    (T0 B0 : Finset (ZMod p)) :
    (∑ z : ZMod p, ((TrAt261 T0 B0 z).card : ℝ)) =
      (T0.card : ℝ) * (B0.card : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hSeq : ∀ z : ZMod p,
      T0.filter (fun t => t - z ∈ B0) = TrAt261 T0 B0 z := by
    intro z
    ext t
    simp only [TrAt261, Finset.mem_filter, Finset.mem_inter, mem_image_add261]
  have hScard : ∀ z : ZMod p,
      ((T0.filter (fun t => t - z ∈ B0)).card : ℝ)
        = ∑ t ∈ T0, (if t - z ∈ B0 then (1 : ℝ) else 0) := by
    intro z
    rw [Finset.card_filter]
    simp
  have hinner : ∀ t : ZMod p,
      (∑ z ∈ Finset.univ, (if t - z ∈ B0 then (1 : ℝ) else 0)) = (B0.card : ℝ) := by
    intro t
    rw [Finset.sum_boole]
    congr 1
    apply Finset.card_bij (fun z _ => t - z)
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro a _ b _ hab
      calc a = t - (t - a) := by abel
        _ = t - (t - b) := by rw [hab]
        _ = b := by abel
    · intro b hb
      refine ⟨t - b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have e : t - (t - b) = b := by abel
        rw [e]; exact hb
      · have e : t - (t - b) = b := by abel
        exact e
  have hsum_eq : (∑ z ∈ Finset.univ,
        ((T0.filter (fun t => t - z ∈ B0)).card : ℝ))
      = (T0.card : ℝ) * (B0.card : ℝ) := by
    calc (∑ z ∈ Finset.univ, ((T0.filter (fun t => t - z ∈ B0)).card : ℝ))
        = ∑ z ∈ Finset.univ, ∑ t ∈ T0,
            (if t - z ∈ B0 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun z _ => hScard z
      _ = ∑ t ∈ T0, ∑ z ∈ Finset.univ,
            (if t - z ∈ B0 then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ _t ∈ T0, (B0.card : ℝ) :=
          Finset.sum_congr rfl fun t _ => hinner t
      _ = (T0.card : ℝ) * (B0.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum_eq]
  exact Finset.sum_congr rfl fun z _ => by rw [hSeq z]

/-- **Average-achieving translate exists** (`exists_average_linear261`):
the exact criterion produced by `init160`'s `by_contra` block
(`Sub160:1588-1602`): some `z` with `α₀·|B0| ≤ |T0∩(z+B0)|`.  Note
this is *not* linear maximality. -/
theorem exists_average_linear261 {p : ℕ} [Fact p.Prime]
    (T0 B0 : Finset (ZMod p)) (hB0 : (0 : ℝ) < (B0.card : ℝ)) :
    ∃ z : ZMod p, ((T0.card : ℝ) / (p : ℝ)) * (B0.card : ℝ) ≤
      ((TrAt261 T0 B0 z).card : ℝ) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨z0, hz0⟩ : ∃ z : ZMod p, ((T0.card : ℝ) / (p : ℝ)) * (B0.card : ℝ) ≤
      ((TrAt261 T0 B0 z).card : ℝ) := by
    by_contra hcon
    push_neg at hcon
    have hlt : (∑ z ∈ Finset.univ, ((TrAt261 T0 B0 z).card : ℝ))
        < ∑ _z ∈ Finset.univ,
            (((T0.card : ℝ) / (p : ℝ)) * (B0.card : ℝ)) :=
      Finset.sum_lt_sum (fun z _ => (hcon z).le)
        ⟨0, Finset.mem_univ 0, hcon 0⟩
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul] at hlt
    have heq : (p : ℝ) * (((T0.card : ℝ) / (p : ℝ)) * (B0.card : ℝ))
        = (T0.card : ℝ) * (B0.card : ℝ) := by
      field_simp
    rw [heq] at hlt
    have hsum := sum_card_TrAt261 T0 B0
    linarith [hsum, hlt]
  exact ⟨z0, hz0⟩

/-- **Linear maximiser exists** (`exists_max_linear261`): by finiteness
some translate maximises `|T0∩(z+B0)|`.  This strengthening is *not*
in `init160`'s proof or conclusion, and (numerics) it does not
maximise the cubic quantity `QAt261`. -/
theorem exists_max_linear261 {p : ℕ} [Fact p.Prime] (T0 B0 : Finset (ZMod p)) :
    ∃ z0 : ZMod p, ∀ z : ZMod p,
      (TrAt261 T0 B0 z).card ≤ (TrAt261 T0 B0 z0).card := by
  obtain ⟨z0, -, hz0⟩ := Finset.exists_max_image Finset.univ
    (fun z => (TrAt261 T0 B0 z).card) ⟨0, Finset.mem_univ 0⟩
  exact ⟨z0, fun z => hz0 z (Finset.mem_univ z)⟩

/-- **`init160` extraction** (`init160_average261`): exactly the
retained components — dissociated `Γ0`, spec, maximality
(`∀χ, 1/2<‖μ̂χ‖ → χ∈signedSpan108 Γ0`), and the average-linear bound
`α₀·|Binit| ≤ |T_init|` in place of component `β_init ≥ α₀`.  No
maximality in the translate variable `z0` is (or can be) extracted:
it is not a component of the `init160` conclusion
(`Sub160:1484-1503`). -/
theorem init160_average261 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {T0 : Finset (ZMod p)} (hT0ne : T0.Nonempty)
    (hα0le : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2) :
    ∃ (Γ0 : Finset (AddChar (ZMod p) ℂ)) (z0 : ZMod p),
      DissociatedSet Γ0 ∧
      (∀ γ ∈ Γ0, (1 / 2 : ℝ) < ‖fourierCoeff (densityOfSubset T0) γ‖) ∧
      (∀ χ : AddChar (ZMod p) ℂ, (1 / 2 : ℝ) <
        ‖fourierCoeff (densityOfSubset T0) χ‖ → χ ∈ signedSpan108 Γ0) ∧
      (((T0.card : ℝ) / (p : ℝ)) *
        ((bohrSet Γ0 (rho0160 Γ0)).card : ℝ)) ≤
        ((TrAt261 T0 (bohrSet Γ0 (rho0160 Γ0)) z0).card : ℝ) := by
  obtain ⟨Γ0, z0, hdis, hspec, hmax, _hcard, _hAlign, hbeta, _hαinit,
    _hfloor, _hsubB, _hsubT, _hne⟩ := init160 hpodd hT0ne hα0le
  have hB0ne : (bohrSet Γ0 (rho0160 Γ0)).Nonempty :=
    ⟨0, zero_mem_bohrSet (rho0160_nonneg Γ0)⟩
  have hBposR : (0 : ℝ) < ((bohrSet Γ0 (rho0160 Γ0)).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB0ne
  rw [card_image_add261] at hbeta
  have hle : ((T0.card : ℝ) / (p : ℝ)) *
        ((bohrSet Γ0 (rho0160 Γ0)).card : ℝ) ≤
      ((T0 ∩ (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b)).card : ℝ) :=
    (le_div_iff₀ hBposR).mp hbeta
  exact ⟨Γ0, z0, hdis, hspec, hmax, hle⟩

/-! ## §2. `P40` as a triple indicator sum -/

/-- Extending a finset sum to a univ sum with a membership indicator. -/
theorem sum_mem_univ261 {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) = ∑ x, (if x ∈ S then f x else 0) := by
  classical
  have h : Finset.univ.filter (· ∈ S) = S := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun x => x ∈ S) (f := f), h]

/-- **`P40` triple form** (`P40_eq_sum261`):
`(P40 S : ℝ) = Σ_{a,b,m} [a,b,m∈S ∧ a+b=m+m]`. -/
theorem P40_eq_sum261 {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    ((P40 S : ℕ) : ℝ) = ∑ a : ZMod p, ∑ b : ZMod p, ∑ m : ZMod p,
      (if a ∈ S ∧ b ∈ S ∧ m ∈ S ∧ a + b = m + m then (1 : ℝ) else 0) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hrep : ∀ t : ZMod p, ((rep40 S t : ℕ) : ℝ) =
      ∑ a ∈ S, ∑ b ∈ S, (if a + b = t then (1 : ℝ) else 0) := by
    intro t
    unfold rep40
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_product]
  have hP : ((P40 S : ℕ) : ℝ) =
      ∑ m ∈ S, ∑ a ∈ S, ∑ b ∈ S, (if a + b = m + m then (1 : ℝ) else 0) := by
    unfold P40
    push_cast
    exact Finset.sum_congr rfl fun m _ => hrep (m + m)
  have hswap : (∑ m ∈ S, ∑ a ∈ S, ∑ b ∈ S,
        (if a + b = m + m then (1 : ℝ) else 0)) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ S, (if a + b = m + m then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hP, hswap]
  calc (∑ a ∈ S, ∑ b ∈ S, ∑ m ∈ S, (if a + b = m + m then (1 : ℝ) else 0))
      = ∑ a : ZMod p, (if a ∈ S then
          ∑ b ∈ S, ∑ m ∈ S, (if a + b = m + m then (1 : ℝ) else 0) else 0) :=
        sum_mem_univ261 S _
    _ = ∑ a : ZMod p, ∑ b : ZMod p,
          (if a ∈ S ∧ b ∈ S then
            ∑ m ∈ S, (if a + b = m + m then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ S
        · simp only [ha, true_and, ite_true]
          rw [sum_mem_univ261]
        · simp [ha]
    _ = ∑ a : ZMod p, ∑ b : ZMod p, ∑ m : ZMod p,
          (if a ∈ S ∧ b ∈ S ∧ m ∈ S ∧ a + b = m + m then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp only [ha, hb, true_and, ite_true]
          rw [sum_mem_univ261]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : m ∈ S <;> by_cases hc : a + b = m + m <;>
            simp [ha, hb, hm, hc]
        · simp [hb]
        · simp [ha]
        · simp [ha]

/-! ## §3. `QAt261` as a triple indicator sum over all translates -/

/-- **`QAt261` triple form** (`QAt_eq_sum261`): the `C`-sum collapses
to the same-class condition. -/
theorem QAt_eq_sum261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (T0 B0 : Finset (ZMod p)) (z : ZMod p) :
    QAt261 Γ T0 B0 z = ∑ a : ZMod p, ∑ b : ZMod p, ∑ m : ZMod p,
      (if a ∈ TrAt261 T0 B0 z ∧ b ∈ TrAt261 T0 B0 z ∧ m ∈ TrAt261 T0 B0 z ∧
          a + b = m + m ∧
          classKey249 Γ (fun _ => z) a = classKey249 Γ (fun _ => z) b ∧
          classKey249 Γ (fun _ => z) a = classKey249 Γ (fun _ => z) m
        then (1 : ℝ) else 0) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  unfold QAt261
  have stepC : ∀ C : Γ → ZMod 2 × ZMod 2,
      ((P40 ((TrAt261 T0 B0 z).filter
        (fun a => classKey249 Γ (fun _ => z) a = C)) : ℕ) : ℝ) =
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ m : ZMod p,
        (if a ∈ (TrAt261 T0 B0 z).filter (fun a => classKey249 Γ (fun _ => z) a = C) ∧
            b ∈ (TrAt261 T0 B0 z).filter (fun a => classKey249 Γ (fun _ => z) a = C) ∧
            m ∈ (TrAt261 T0 B0 z).filter (fun a => classKey249 Γ (fun _ => z) a = C) ∧
            a + b = m + m then (1 : ℝ) else 0) :=
    fun C => P40_eq_sum261 _
  rw [Finset.sum_congr rfl (fun C _ => stepC C)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.mem_filter]
  by_cases hR : (a ∈ TrAt261 T0 B0 z ∧ b ∈ TrAt261 T0 B0 z ∧
      m ∈ TrAt261 T0 B0 z ∧ a + b = m + m ∧
      classKey249 Γ (fun _ => z) a = classKey249 Γ (fun _ => z) b ∧
      classKey249 Γ (fun _ => z) a = classKey249 Γ (fun _ => z) m)
  · obtain ⟨ha, hb, hm, hsum, hkb, hkm⟩ := hR
    rw [if_pos ⟨ha, hb, hm, hsum, hkb, hkm⟩]
    refine Eq.trans (Finset.sum_eq_single (classKey249 Γ (fun _ => z) a) ?_ ?_) ?_
    · intro C _ hCne
      apply if_neg
      rintro ⟨⟨-, hka⟩, -, -, -⟩
      exact hCne hka.symm
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
    · rw [if_pos ⟨⟨ha, rfl⟩, ⟨hb, hkb.symm⟩, ⟨hm, hkm.symm⟩, hsum⟩]
  · rw [if_neg hR]
    apply Finset.sum_eq_zero
    intro C _
    apply if_neg
    rintro ⟨⟨ha, hka⟩, ⟨hb, hkb⟩, ⟨hm, hkm⟩, hsum⟩
    exact hR ⟨ha, hb, hm, hsum, hka.trans hkb.symm, hka.trans hkm.symm⟩

/-! ## §4. Reindexing to `B0`-coordinates and the cubic averaging identity -/

/-- **`QAt261` in `B0`-coordinates** (`QAt_eq_sum_coord261`):
reindex `a = z+x` etc.; class key at centre `z` of `z+x` is the class
key at centre `0` of `x` (`classKey249_add261`). -/
theorem QAt_eq_sum_coord261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (T0 B0 : Finset (ZMod p)) (z : ZMod p) :
    QAt261 Γ T0 B0 z = ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p,
      (if x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ z + x ∈ T0 ∧ z + y ∈ T0 ∧ z + w ∈ T0 ∧
          x + y = w + w ∧
          classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
          classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w
        then (1 : ℝ) else 0) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have reindex_a : ∀ F : ZMod p → ℝ, (∑ a : ZMod p, F a) = ∑ x : ZMod p, F (z + x) :=
    fun F => (Fintype.sum_equiv (Equiv.addLeft z) (fun x => F (z + x)) F
      (fun x => rfl)).symm
  rw [QAt_eq_sum261, reindex_a]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [reindex_a]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [reindex_a]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hiff : ((z + x) ∈ TrAt261 T0 B0 z ∧ (z + y) ∈ TrAt261 T0 B0 z ∧
        (z + w) ∈ TrAt261 T0 B0 z ∧ (z + x) + (z + y) = (z + w) + (z + w) ∧
        classKey249 Γ (fun _ => z) (z + x) = classKey249 Γ (fun _ => z) (z + y) ∧
        classKey249 Γ (fun _ => z) (z + x) = classKey249 Γ (fun _ => z) (z + w)) ↔
      (x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ z + x ∈ T0 ∧ z + y ∈ T0 ∧ z + w ∈ T0 ∧
        x + y = w + w ∧
        classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
        classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w) := by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      rw [TrAt261, Finset.mem_inter, mem_image_add261, add_sub_cancel_left] at h1 h2 h3
      have hmid : x + y = w + w := by
        have hh : z + (x + y) = z + (w + w) := by linear_combination h4
        exact add_left_cancel hh
      simp only [classKey249_add261] at h5 h6
      exact ⟨h1.2, h2.2, h3.2, h1.1, h2.1, h3.1, hmid, h5, h6⟩
    · rintro ⟨hxB, hyB, hwB, hTx, hTy, hTw, hmid, hk1, hk2⟩
      have e1 : (z + x) ∈ TrAt261 T0 B0 z := by
        rw [TrAt261, Finset.mem_inter, mem_image_add261, add_sub_cancel_left]
        exact ⟨hTx, hxB⟩
      have e2 : (z + y) ∈ TrAt261 T0 B0 z := by
        rw [TrAt261, Finset.mem_inter, mem_image_add261, add_sub_cancel_left]
        exact ⟨hTy, hyB⟩
      have e3 : (z + w) ∈ TrAt261 T0 B0 z := by
        rw [TrAt261, Finset.mem_inter, mem_image_add261, add_sub_cancel_left]
        exact ⟨hTw, hwB⟩
      have hsum : (z + x) + (z + y) = (z + w) + (z + w) := by
        have hh := congrArg (fun t => z + t) hmid
        linear_combination hh
      simp only [classKey249_add261]
      exact ⟨e1, e2, e3, hsum, hk1, hk2⟩
  simp only [hiff]

/-- **Cubic translate-averaging identity** (`cubic_average_identity261`):
`Σ_z QAt261 z = Σ_{x,y,w∈B0, same class, x+y=w+w} NT261 T0 x y w`.
Equivalently `(1/p)Σ_z QAt261 z = (1/p)Σ_u A(u)R_T(u)` over refined
differences (see report §3); no closed form `α·Σ|B_D|²` or
`α³·Σ|B_D|²` holds in general. -/
theorem cubic_average_identity261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (T0 B0 : Finset (ZMod p)) :
    (∑ z : ZMod p, QAt261 Γ T0 B0 z) =
      ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p,
        (if x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ x + y = w + w ∧
            classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
            classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w
          then NT261 T0 x y w else 0) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  calc (∑ z : ZMod p, QAt261 Γ T0 B0 z)
      = ∑ z : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p,
          (if x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ z + x ∈ T0 ∧ z + y ∈ T0 ∧ z + w ∈ T0 ∧
              x + y = w + w ∧
              classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
              classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun z _ => QAt_eq_sum_coord261 Γ T0 B0 z
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p, ∑ z : ZMod p,
          (if x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ z + x ∈ T0 ∧ z + y ∈ T0 ∧ z + w ∈ T0 ∧
              x + y = w + w ∧
              classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
              classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w
            then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ w : ZMod p,
          (if x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ x + y = w + w ∧
              classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
              classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w
            then NT261 T0 x y w else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun w _ => ?_
        by_cases hB : (x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ x + y = w + w ∧
            classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
            classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w)
        · obtain ⟨hx, hy, hw, hmid, hk1, hk2⟩ := hB
          rw [if_pos ⟨hx, hy, hw, hmid, hk1, hk2⟩]
          unfold NT261
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hT : (z + x ∈ T0 ∧ z + y ∈ T0 ∧ z + w ∈ T0)
          · have hf : (x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ z + x ∈ T0 ∧ z + y ∈ T0 ∧
                z + w ∈ T0 ∧ x + y = w + w ∧
                classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
                classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w) :=
              ⟨hx, hy, hw, hT.1, hT.2.1, hT.2.2, hmid, hk1, hk2⟩
            rw [if_pos hf, if_pos hT]
          · have hf : ¬(x ∈ B0 ∧ y ∈ B0 ∧ w ∈ B0 ∧ z + x ∈ T0 ∧ z + y ∈ T0 ∧
                z + w ∈ T0 ∧ x + y = w + w ∧
                classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) y ∧
                classKey249 Γ (fun _ => 0) x = classKey249 Γ (fun _ => 0) w) := by
              rintro ⟨-, -, -, h1, h2, h3, -, -, -⟩
              exact hT ⟨h1, h2, h3⟩
            rw [if_neg hf, if_neg hT]
        · rw [if_neg hB]
          apply Finset.sum_eq_zero
          intro z _
          apply if_neg
          rintro ⟨h1, h2, h3, -, -, -, h7, h8, h9⟩
          exact hB ⟨h1, h2, h3, h7, h8, h9⟩

/-! ## §5. Cubic maximiser, average bound, conditional `SummedIntMid251` -/

/-- **Cubic maximiser exists** (`exists_cubic_max261`). -/
theorem exists_cubic_max261 {p : ℕ} [Fact p.Prime]
    (Γ : Finset (AddChar (ZMod p) ℂ)) (T0 B0 : Finset (ZMod p)) :
    ∃ zstar : ZMod p, ∀ z : ZMod p,
      QAt261 Γ T0 B0 z ≤ QAt261 Γ T0 B0 zstar := by
  obtain ⟨zstar, -, hz⟩ := Finset.exists_max_image Finset.univ
    (fun z => QAt261 Γ T0 B0 z) ⟨0, Finset.mem_univ 0⟩
  exact ⟨zstar, fun z => hz z (Finset.mem_univ z)⟩

/-- **Cubic maximiser beats the average** (`avg_le_cubic_max261`). -/
theorem avg_le_cubic_max261 {p : ℕ} [Fact p.Prime]
    {Γ : Finset (AddChar (ZMod p) ℂ)} {T0 B0 : Finset (ZMod p)} {zstar : ZMod p}
    (hcub : ∀ z : ZMod p, QAt261 Γ T0 B0 z ≤ QAt261 Γ T0 B0 zstar) :
    (∑ z : ZMod p, QAt261 Γ T0 B0 z) / (p : ℝ) ≤ QAt261 Γ T0 B0 zstar := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : (∑ z : ZMod p, QAt261 Γ T0 B0 z) ≤
      (p : ℝ) * QAt261 Γ T0 B0 zstar := by
    calc (∑ z : ZMod p, QAt261 Γ T0 B0 z)
        ≤ ∑ _z : ZMod p, QAt261 Γ T0 B0 zstar :=
          Finset.sum_le_sum fun z _ => hcub z
      _ = (p : ℝ) * QAt261 Γ T0 B0 zstar := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
  rw [div_le_iff₀ hppos]
  linarith [hsum]

/-- **`SummedIntMid251` at a translate centre iff `NeedAt261 ≤ QAt261`**
(`summedIntMid_iff261`), via Sub251's `P40 = intMid251` per class. -/
theorem summedIntMid_iff261 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ)
    (T0 B0 : Finset (ZMod p)) (z : ZMod p) :
    SummedIntMid251 Γ (fun _ => z) γ₁ (B0.image (fun b => z + b))
        (TrAt261 T0 B0 z) ↔
      NeedAt261 Γ T0 B0 z ≤ QAt261 Γ T0 B0 z := by
  have hcast : (∑ C : Γ → ZMod 2 × ZMod 2,
        ((intMid251 ((fun _ => z) γ₁)
          ((TrAt261 T0 B0 z).filter
            (fun a => classKey249 Γ (fun _ => z) a = C)) : ℕ) : ℝ)) =
      ∑ C : Γ → ZMod 2 × ZMod 2,
        ((P40 ((TrAt261 T0 B0 z).filter
          (fun a => classKey249 Γ (fun _ => z) a = C)) : ℕ) : ℝ) := by
    have h := summed_P40_eq_summed_intMid251 (zc := fun _ => z) hpodd hγ₁
      (TrAt261 T0 B0 z)
    have h2 := congrArg (fun n : ℕ => ((n : ℝ))) h
    push_cast at h2
    exact h2.symm
  unfold SummedIntMid251 NeedAt261 QAt261
  rw [card_image_add261, hcast]

/-- **`SummedIntMid251` at the cubic-maximising centre, conditionally**
(`summedIntMid_of_cubic_max261`): the remaining hypothesis is exactly
`NeedAt261 zstar ≤ (1/p)Σ_z QAt261 z`.  This hypothesis is *not*
supplied by `init160` (no cubic maximality), nor by linear
maximality (counterexample in the report), and it can fail outright
(`T0 = B0`: numerics in the report); see `exists_translate261` for
the summed form. -/
theorem summedIntMid_of_cubic_max261 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ)
    (T0 B0 : Finset (ZMod p)) (zstar : ZMod p)
    (hcub : ∀ z : ZMod p, QAt261 Γ T0 B0 z ≤ QAt261 Γ T0 B0 zstar)
    (hAvg : NeedAt261 Γ T0 B0 zstar ≤
      (∑ z : ZMod p, QAt261 Γ T0 B0 z) / (p : ℝ)) :
    SummedIntMid251 Γ (fun _ => zstar) γ₁ (B0.image (fun b => zstar + b))
      (TrAt261 T0 B0 zstar) :=
  (summedIntMid_iff261 hpodd hγ₁ T0 B0 zstar).mpr
    (le_trans hAvg (avg_le_cubic_max261 hcub))

/-- **Some translate achieves `SummedIntMid251`, conditionally**
(`exists_translate261`): under the summed hypothesis
`Σ_z NeedAt261 z ≤ Σ_z QAt261 z` (with `Σ_z QAt261 z` evaluated by
`cubic_average_identity261`), some translate works.  This translate
need not be `init160`'s `z0`, nor a linear maximiser. -/
theorem exists_translate261 {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    {Γ : Finset (AddChar (ZMod p) ℂ)} {γ₁ : AddChar (ZMod p) ℂ} (hγ₁ : γ₁ ∈ Γ)
    (T0 B0 : Finset (ZMod p))
    (hsum : (∑ z : ZMod p, NeedAt261 Γ T0 B0 z) ≤
      ∑ z : ZMod p, QAt261 Γ T0 B0 z) :
    ∃ z : ZMod p, SummedIntMid251 Γ (fun _ => z) γ₁
      (B0.image (fun b => z + b)) (TrAt261 T0 B0 z) := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ z : ZMod p, QAt261 Γ T0 B0 z < NeedAt261 Γ T0 B0 z := by
    intro z
    have hz := hcon z
    rw [summedIntMid_iff261 hpodd hγ₁ T0 B0 z] at hz
    exact not_le.mp hz
  have hsumlt : (∑ z : ZMod p, QAt261 Γ T0 B0 z) <
      ∑ z : ZMod p, NeedAt261 Γ T0 B0 z :=
    Finset.sum_lt_sum (fun z _ => (hlt z).le) ⟨0, Finset.mem_univ 0, hlt 0⟩
  linarith [hsum, hsumlt]

/-! ## §6. Reach249 centres verbatim: existential, not maximising -/

/-- **Base centre arbitrary** (`base_any_centre261`): `Reach249.base`
verbatim — centre `z0` subject only to `hBinit`, `hTinit`,
dissociativity, `Inv161`, `α₀ ≤ 1/2`, nonemptiness.  No maximality. -/
theorem base_any_centre261 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    (z0 : ZMod p)
    (hBinit : Binit = (bohrSet Γ0 (rho0160 Γ0)).image (fun b => z0 + b))
    (hTinit : Tinit = T0 ∩ Binit)
    (hdis : DissociatedSet Γ0)
    (hInv : Inv161 Γ0 Γ0 Binit)
    (hα0 : ((T0.card : ℝ) / (p : ℝ)) ≤ 1 / 2)
    (hTne : Tinit.Nonempty) :
    Reach249 Γ0 T0 Binit Tinit (fun _ => z0) (fun _ => rho0160 Γ0)
      (fun _ => 1) (fun _ => 0) (fun _ => true) ∅ Γ0 Binit Tinit :=
  Reach249.base z0 hBinit hTinit hdis hInv hα0 hTne

/-- **Filter-step centre arbitrary** (`stepFilter_any_centre261`):
`Reach249.stepFilter` verbatim — centre `z` subject only to
`ψ ∉ signedSpan108 Γ`, `Inv161` of the filtered set, dissociativity,
nonemptiness; inserted radius `radius160 Γ₀ Γ / 2`. -/
theorem stepFilter_any_centre261 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (ψ : AddChar (ZMod p) ℂ) (z : ZMod p)
    (hψM : ψ ∉ signedSpan108 Γ)
    (hInv : Inv161 Γ0 (insert ψ Γ)
      (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))))
    (hdis : DissociatedSet (insert ψ Γ))
    (hTne : (Tr.filter
      (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))).Nonempty) :
    Reach249 Γ0 T0 Binit Tinit
      (Function.update zc ψ z) (Function.update rc ψ (radius160 Γ0 Γ / 2))
      wc dv sg H (insert ψ Γ)
      (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2)))
      (Tr.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2))) :=
  Reach249.stepFilter hR ψ z hψM hInv hdis hTne

/-- **Half-step centre arbitrary** (`stepHalf_any_centre261`):
`Reach249.stepHalf` verbatim — centre `z`, side data `w, sgn, dv0`
subject only to `ψ ∉ signedSpan108 Γ`, `ψ+ψ ∈ signedSpan108 Γ`,
`‖w‖=1`, `dv0 ≤ 1/8`, closeness, `Inv161`, dissociativity,
nonemptiness; inserted radius `radius160 Γ₀ Γ / 2`. -/
theorem stepHalf_any_centre261 {p : ℕ} [Fact p.Prime]
    {Γ0 : Finset (AddChar (ZMod p) ℂ)} {T0 Binit Tinit : Finset (ZMod p)}
    {zc : AddChar (ZMod p) ℂ → ZMod p} {rc : AddChar (ZMod p) ℂ → ℝ}
    {wc : AddChar (ZMod p) ℂ → ℂ} {dv : AddChar (ZMod p) ℂ → ℝ}
    {sg : AddChar (ZMod p) ℂ → Bool}
    {H Γ : Finset (AddChar (ZMod p) ℂ)} {B Tr : Finset (ZMod p)}
    (hR : Reach249 Γ0 T0 Binit Tinit zc rc wc dv sg H Γ B Tr)
    (ψ : AddChar (ZMod p) ℂ) (z : ZMod p) (w : ℂ) (sgn : Bool) (dv0 : ℝ)
    (hψM : ψ ∉ signedSpan108 Γ) (h2ψM : ψ + ψ ∈ signedSpan108 Γ)
    (hw1 : ‖w‖ = 1) (hdv0 : dv0 ≤ 1 / 8)
    (hclose : ∀ y ∈ B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
        (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
         else ((starRingEnd ℂ) w * ψ y).re < 0)),
      if sgn then ‖ψ y - w‖ ≤ dv0 else ‖ψ y + w‖ ≤ dv0)
    (hInv : Inv161 Γ0 (insert ψ Γ)
      (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
        (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
         else ((starRingEnd ℂ) w * ψ y).re < 0))))
    (hdis : DissociatedSet (insert ψ Γ))
    (hTne : (Tr.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
        (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
         else ((starRingEnd ℂ) w * ψ y).re < 0))).Nonempty) :
    Reach249 Γ0 T0 Binit Tinit
      (Function.update zc ψ z) (Function.update rc ψ (radius160 Γ0 Γ / 2))
      (Function.update wc ψ w) (Function.update dv ψ dv0)
      (Function.update sg ψ sgn) (insert ψ H) (insert ψ Γ)
      (B.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
        (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
         else ((starRingEnd ℂ) w * ψ y).re < 0)))
      (Tr.filter (fun y => z - y ∈ bohrSet {ψ} (radius160 Γ0 Γ / 2) ∧
        (if sgn then 0 ≤ ((starRingEnd ℂ) w * ψ y).re
         else ((starRingEnd ℂ) w * ψ y).re < 0))) :=
  Reach249.stepHalf hR ψ z w sgn dv0 hψM h2ψM hw1 hdv0 hclose hInv hdis hTne

end Erdos787Analytic.Sub283Z0Max

#print axioms Erdos787Analytic.Sub283Z0Max.sum_card_TrAt261
#print axioms Erdos787Analytic.Sub283Z0Max.exists_average_linear261
#print axioms Erdos787Analytic.Sub283Z0Max.exists_max_linear261
#print axioms Erdos787Analytic.Sub283Z0Max.init160_average261
#print axioms Erdos787Analytic.Sub283Z0Max.P40_eq_sum261
#print axioms Erdos787Analytic.Sub283Z0Max.QAt_eq_sum261
#print axioms Erdos787Analytic.Sub283Z0Max.QAt_eq_sum_coord261
#print axioms Erdos787Analytic.Sub283Z0Max.cubic_average_identity261
#print axioms Erdos787Analytic.Sub283Z0Max.exists_cubic_max261
#print axioms Erdos787Analytic.Sub283Z0Max.avg_le_cubic_max261
#print axioms Erdos787Analytic.Sub283Z0Max.summedIntMid_iff261
#print axioms Erdos787Analytic.Sub283Z0Max.summedIntMid_of_cubic_max261
#print axioms Erdos787Analytic.Sub283Z0Max.exists_translate261
#print axioms Erdos787Analytic.Sub283Z0Max.base_any_centre261
#print axioms Erdos787Analytic.Sub283Z0Max.stepFilter_any_centre261
#print axioms Erdos787Analytic.Sub283Z0Max.stepHalf_any_centre261
