import Erdos787Analytic.Sub447Scales
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.BohrRegular
import Erdos787Analytic.Sub285Km7

/-!
# Sub455 — Init452: verbatim obstruction + density-linked weakening

Scratch only: `C:\Temp\opencode\sub455_init.lean`.
Namespace `Erdos787Analytic.Sub455Init`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub455_init.lean`. No `lake build`.

## Verbatim Init452 (Sub454Final.lean:221-233)

`Init452` is centred at `0` (no translate variable): one common
`Γplus`, widths `σ`, monotone `σ i ≤ σ j` for `i ≤ j`, all
`IsRegularBohr Γplus (σ i)`, `(Γplus.card:ℝ) ≤ C442 * H442 k`,
`exp (-(C442 * H442 k)) ≤ σ i`, and for every `i` the densities of
`S` in `bohrSet Γplus (σ i)` and in `bohrSet Γplus (σ i / 2)` are
`≥ α/2`. `Init452Body455` below is that existential body verbatim
(copied from lines 224-233); `init452_iff_body455` records that
`Init452` is definitionally `∀ k N S α, (lower bound) → α ≤ 1 →
Init452Body455 (k := k) (N := N) S α`.

## Two defects (both proved / computed below)

(D1) **Missing density link — `Init452` is false verbatim.**
Its only hypotheses on `α` are `1/(17·Dd(k)^4) ≤ α` and `α ≤ 1`;
there is no `(N:ℝ)·α ≤ |S|` (contrast Sub454 `Iter452:267`).
Counterexample (`not_init452`): `k = 1`, `N = 1`, `S = ∅`, `α = 1`
(legal since `Dd 1 ≥ 1`). Any admissible witness has `σ 0 > 0`,
hence `0 ∈ bohrSet Γplus (σ 0)`, hence `|bohrSet| ≥ 1`, so the
required density inequality reads `1/2 ≤ (1/2)·|bohrSet| ≤ |S ∩ …|
= 0` — deficit `≥ 1/2`. Obstruction is a missing hypothesis, not
an averaging failure.

(D2) **Missing proper-scale constraints — the density-linked body
is trivial via the whole group.** The body imposes no ambient
Bohr set `Bohr(Γ;ρ)`, no `σ i ≤ λρ` upper scale (luna §1 eq. (5):
`(λ/2)^{2k}ρ ≤ ρ_i ≤ λρ` with `λ = cλ·α·γ/(k·d⁺)`), no properness
of `Γplus`, no translate `x` and re-centred `A' = A - x`
(luna §1 eqs. (2)-(4)). Hence `Γplus = ∅`, `σ ≡ 1` is a legal
witness: `bohrSet ∅ 1 = bohrSet ∅ (1/2) = univ`, regular vacuously
(`100·|∅| = 0` makes the regularity antecedent `δ ≤ 1/0 = 0`
vacuous for `δ > 0`), rank `0 ≤ C442·H442 k`,
`exp(-(C442·H442 k)) ≤ 1`. This is exactly Sub447 `initial442`
(whole-group form), which Sub454's header itself flags as NOT
sufficient for the Row test at a general step. The Fourier /
smallest-to-largest averaging of luna §1 eqs. (2)-(3) (plus
`exists_isRegularBohr_dilate`, BohrRegular.lean:807; regular-dilate
smoothing `hsize`, Sub285Km7 `cor710_counting262`) is therefore
needed for the *intended general-step* statement (ambient regular
`B`, `A ⊆ B` of relative density `α`, dilates of `Bohr(Γ⁺;ρ)` at
widths `≤ λρ`, one common translate `x ∈ B`), which `Init452`
does not formalize. No such averaging is needed, or possible, to
repair (D1); and (D2) shows the literal body cannot be what the
downstream Row/sampler steps consume.

## Proved here

* `init452_proof455`: the density-linked weakening — same
  hypotheses plus `(N:ℝ)·α ≤ |S|` (in particular the task case
  `α = |S|/N`, see `init452_of_alpha_eq455`; `Odd N` is not needed)
  — conclusion `Init452Body455 (k := k) (N := N) S α` **verbatim**, discharged by
  `initial442_of_data`'s witness `Γplus = ∅`, `σ ≡ 1`
  (Sub447Scales.lean:364-382, 390-459).
* `init452_common_translate455`: same data repackaged with the
  common translate `t = 0` (the only translate `Init452`'s
  centred-0 quantifier allows; recentring `S ↦ S - t` would change
  `S`, cf. Sub448Recentre `dens127` identities).
* `not_init452`: `¬ Init452` (obstruction (D1) computed above).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final

namespace Erdos787Analytic.Sub455Init

noncomputable section

set_option maxHeartbeats 1500000

/-! ## §0. The verbatim Init452 body -/

/-- The existential body of Sub454Final `Init452` (lines 224-233),
copied verbatim: one common `Γplus`, monotone regular widths `σ`
with rank/radius bounds, and paired densities `≥ α/2` of `S` in
`bohrSet Γplus (σ i)` and in `bohrSet Γplus (σ i / 2)`, centred
at `0`. -/
def Init452Body455 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) (α : ℝ) :
    Prop :=
  ∃ (Γplus : Finset (AddChar (ZMod N) ℂ)) (σ : Fin k → ℝ),
    (∀ i, 0 < σ i) ∧ (∀ i, σ i ≤ 2) ∧
    (∀ i j : Fin k, i ≤ j → σ i ≤ σ j) ∧
    (∀ i, IsRegularBohr Γplus (σ i)) ∧
    ((Γplus.card : ℝ) ≤ C442 * H442 k) ∧
    (∀ i, Real.exp (-(C442 * H442 k)) ≤ σ i) ∧
    (∀ i, (α / 2) * ((bohrSet Γplus (σ i)).card : ℝ) ≤
      ((S ∩ bohrSet Γplus (σ i)).card : ℝ)) ∧
    (∀ i, (α / 2) * ((bohrSet Γplus (σ i / 2)).card : ℝ) ≤
      ((S ∩ bohrSet Γplus (σ i / 2)).card : ℝ))

/-- `Init452` is definitionally the ∀-form of `Init452Body455`
(the verbatim-body identification). -/
theorem init452_iff_body455 :
    Init452 ↔ ∀ {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ},
      1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α → α ≤ 1 →
      Init452Body455 (k := k) (N := N) S α :=
  Iff.rfl

/-! ## §1. Density-linked weakening: `init452_proof455` -/

/-- **Density-linked `Init452` (precise weakening).** Same
hypotheses as `Init452` plus the missing density link
`(N:ℝ) * α ≤ (S.card : ℝ)` (Sub454 `Iter452:267` form); conclusion
is `Init452Body455 (k := k) (N := N) S α` verbatim. Proved by the whole-group
witness `Γplus = ∅`, `σ ≡ 1` (Sub447 `initial442_of_data` data):
nested (equal) regular sets, densities exactly `α ≥ α/2`. -/
theorem init452_proof455 {k N : ℕ} [NeZero N] (S : Finset (ZMod N)) {α : ℝ}
    (_hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (_hα1 : α ≤ 1)
    (hαS : (N : ℝ) * α ≤ (S.card : ℝ)) :
    Init452Body455 (k := k) (N := N) S α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαS2 : (α / 2) * (N : ℝ) ≤ (S.card : ℝ) := by
    have hcardnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    calc (α / 2) * (N : ℝ) = ((N : ℝ) * α) / 2 := by ring
      _ ≤ (S.card : ℝ) / 2 := by linarith [hαS]
      _ ≤ (S.card : ℝ) := by linarith
  have hB1 : bohrSet (∅ : Finset (AddChar (ZMod N) ℂ)) 1 = Finset.univ := by
    ext x
    simp [mem_bohrSet]
  have hBh : bohrSet (∅ : Finset (AddChar (ZMod N) ℂ)) (1 / 2) =
      Finset.univ := by
    ext x
    simp [mem_bohrSet]
  have hCnn : (0 : ℝ) ≤ C442 * H442 k := by
    unfold C442
    exact mul_nonneg (by norm_num) (H442_pos k).le
  unfold Init452Body455
  refine ⟨∅, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact one_pos
  · intro i
    norm_num
  · intro i j _
    exact le_refl 1
  · intro i δ hδ0 hδle
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero] at hδle
    exact absurd hδle (not_le.mpr hδ0)
  · simpa using hCnn
  · intro i
    have hle : Real.exp (-(C442 * H442 k)) ≤ Real.exp 0 :=
      Real.exp_le_exp.mpr (by linarith [hCnn])
    simpa using hle
  · intro i
    dsimp only
    rw [hB1, Finset.inter_univ, Finset.card_univ, ZMod.card N]
    exact hαS2
  · intro i
    dsimp only
    rw [hBh, Finset.inter_univ, Finset.card_univ, ZMod.card N]
    exact hαS2

/-- Task case `α = |S|/N` (oddness of `N` not needed for the
whole-group witness): the density link `(N:ℝ)·α ≤ |S|` holds with
equality, so `init452_proof455` applies. -/
theorem init452_of_alpha_eq455 {k N : ℕ} [NeZero N] (_hNodd : Odd N)
    (S : Finset (ZMod N)) {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαeq : α = (S.card : ℝ) / (N : ℝ)) :
    Init452Body455 (k := k) (N := N) S α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNe : (N : ℝ) ≠ 0 := hNpos.ne'
  have heq : (N : ℝ) * α = (S.card : ℝ) := by
    rw [hαeq, mul_comm]
    exact div_mul_cancel₀ _ hNe
  exact init452_proof455 S hαlow hα1 (le_of_eq heq)

/-- Common-translate repackaging: the centred-0 witness of
`init452_proof455` is the `t = 0` case of a single common
translate (the only form `Init452`'s quantifier admits, since
recentring would replace `S` by `S - t`). -/
theorem init452_common_translate455 {k N : ℕ} [NeZero N]
    (S : Finset (ZMod N)) {α : ℝ}
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ α) (hα1 : α ≤ 1)
    (hαS : (N : ℝ) * α ≤ (S.card : ℝ)) :
    ∃ (t : ZMod N) (Γplus : Finset (AddChar (ZMod N) ℂ)) (σ : Fin k → ℝ),
      (∀ i, 0 < σ i) ∧ (∀ i, σ i ≤ 2) ∧
      (∀ i j : Fin k, i ≤ j → σ i ≤ σ j) ∧
      (∀ i, IsRegularBohr Γplus (σ i)) ∧
      ((Γplus.card : ℝ) ≤ C442 * H442 k) ∧
      (∀ i, Real.exp (-(C442 * H442 k)) ≤ σ i) ∧
      (∀ i, (α / 2) * ((bohrSet Γplus (σ i)).card : ℝ) ≤
        ((S ∩ (bohrSet Γplus (σ i)).image (fun b => t + b)).card : ℝ)) ∧
      (∀ i, (α / 2) * ((bohrSet Γplus (σ i / 2)).card : ℝ) ≤
        ((S ∩ (bohrSet Γplus (σ i / 2)).image (fun b => t + b)).card : ℝ)) := by
  obtain ⟨Γplus, σ, hσpos, hσ2, hσmono, hreg, hrank, hσlow, hdens,
    hdens_half⟩ := init452_proof455 S hαlow hα1 hαS
  refine ⟨0, Γplus, σ, hσpos, hσ2, hσmono, hreg, hrank, hσlow, fun i => ?_,
    fun i => ?_⟩
  · simpa using hdens i
  · simpa using hdens_half i

/-! ## §2. Obstruction: `Init452` verbatim is false -/

/-- **`Init452` is false as stated.** Missing density link:
`k = 1`, `N = 1`, `S = ∅`, `α = 1` satisfies
`1/(17·Dd(1)^4) ≤ 1` (as `Dd 1 ≥ 1`) and `α ≤ 1`, but every
admissible witness has `σ 0 > 0`, hence `0 ∈ bohrSet Γplus (σ 0)`,
`|bohrSet Γplus (σ 0)| ≥ 1`, and the density inequality would read
`(1/2)·|bohrSet| ≤ |∅ ∩ bohrSet| = 0` with LHS `≥ 1/2`. -/
theorem not_init452 : ¬ Init452 := by
  intro hInit
  haveI : NeZero (1 : ℕ) := ⟨by norm_num⟩
  have hDd1 : (1 : ℝ) ≤ Sub69MdblBound.Dd 1 :=
    Sub69MdblBound.one_le_Dd (by norm_num)
  have hpow1 : (1 : ℝ) ≤ Sub69MdblBound.Dd 1 ^ 4 := by
    calc (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
      _ ≤ Sub69MdblBound.Dd 1 ^ 4 :=
          pow_le_pow_left₀ zero_le_one hDd1 4
  have hge1 : (1 : ℝ) ≤ 17 * Sub69MdblBound.Dd 1 ^ 4 := by linarith [hpow1]
  have hpos : (0 : ℝ) < 17 * Sub69MdblBound.Dd 1 ^ 4 := by linarith [hge1]
  have hlow : 1 / (17 * (Sub69MdblBound.Dd 1) ^ 4) ≤ (1 : ℝ) := by
    rw [div_le_iff₀ hpos]
    linarith [hge1]
  obtain ⟨Γplus, σ, hσpos, _hσ2, _hσmono, _hreg, _hrank, _hσlow, hdens,
    _hdens_half⟩ :=
    hInit (k := 1) (N := 1) (S := (∅ : Finset (ZMod 1))) (α := 1) hlow
      (le_refl 1)
  set i0 : Fin 1 := ⟨0, by norm_num⟩ with hi0
  have hd := hdens i0
  have hmem : (0 : ZMod 1) ∈ bohrSet Γplus (σ i0) :=
    zero_mem_bohrSet (hσpos i0).le
  have hcard1 : (1 : ℝ) ≤ ((bohrSet Γplus (σ i0)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hmem⟩
  simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero] at hd
  linarith [hd, hcard1]

#print axioms init452_proof455
#print axioms init452_of_alpha_eq455
#print axioms init452_common_translate455
#print axioms not_init452

end

end Erdos787Analytic.Sub455Init
