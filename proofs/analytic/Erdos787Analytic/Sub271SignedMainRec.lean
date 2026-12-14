import Erdos787Analytic.Sub263SignedMain
import Erdos787Analytic.Sub219ModelSq
import Erdos787Analytic.Sub223AvgPairEighth

/-!
# Sub259 (scratch): snoc-recursion attempt for `SignedMainInput257`

Scratch only: `C:\Temp\opencode\sub259_signedmain_rec.lean`. No edits to
`proofs/`, `verify_all.py`, `README`, `PROOF_STATUS.md`. Verify with
`lake env lean C:\Temp\opencode\sub259_signedmain_rec.lean` from
`C:\Users\skaya\Desktop\temp\proofs\analytic` (retry once on olean errors).

Target (verbatim, Sub263SignedMain §1): `SignedMainInput257` is
`∀ r, 1 ≤ r → r < kf → -(1/4)·α·τ(r)·#good_r ≤ Re(errSumPart_{M_D∖{0}})`,
`PartLower257` is `(3/8)·α·τ(r)·#good_r ≤ part216`;
`SignedMainInput257 ⇒ PartLower257`
(`partLower257_of_signedMainInput257`), and at the produced `D219`
from Sub219 `tailGain217_at_produced219`,
`SignedMainInput257(D219) ⇒ AvgPairWeak231`
(`avgPairWeak231_of_signedMainInput257_at_produced`).

## What is proved here

* (§1) The **exact univ cross-moment recursion**. With
  `crossUniv259 S r ψ φ = Σ_{y∈univ^r} conj(Ê_y ψ)·conj(Ê_y φ)`
  (unweighted, over all tuples), the snoc Fourier expansion (Sub219
  `fourierCoeff_extSet38_snoc219` — a *convolution* over `χ`, not a
  product `Ê_y(ψ)·Ŝ(ψ)`) plus character orthogonality over the last
  coordinate gives, for every `ψ φ`,
  `cross_{r+1}(ψ,φ) = N Σ_χ conj(T̂(ψ-χ))·conj(T̂(χ-ψ))·cross_r(χ,ψ+φ-χ)`
  (`crossUniv259_succ259_exact259`), `T = 2S`, and for odd `N`
  `‖conj(T̂(ψ-χ))·conj(T̂(χ-ψ))‖ = ‖Ŝ(2ψ-2χ)‖²` (`coeff_norm259`).
  Norm recursion (`norm_crossUniv_succ_le259`) with weights
  `w_χ = ‖Ŝ((ψ-χ)+(ψ-χ))‖²` satisfying `Σ_χ w_χ = α`
  (`sum_weights259`, odd `N`; diagonal weight `w_ψ = α²`,
  `diag_weight259`).
* (§2) Uniform bound `‖cross_r(ψ,φ)‖ ≤ α²·|S|^r`
  (`norm_crossUniv_le259`); normalised
  `‖cross_r‖·N/|S|^{r+1} ≤ α` (`norm_crossUniv_normalized259`):
  per-level multiplier `|S| = Nα` unnormalised, **`1` normalised —
  no `α^{-1}` per level in the univ recursion itself.** Base `r=0`:
  `‖Ŝ‖ ≤ α` (`norm_S_le_alpha259`, Sub217) and the hp1 bound
  `Re(err215 S S) ≥ -α|S|²` (`base_zero259`, Sub263).
* (§3) The recursion does **not** close on the diagonal: level-`r+1`
  diagonal `(ψ,ψ)` needs `cross_r(χ,2ψ-χ)` for all `χ`; for
  `ψ ∈ M_D`, `χ ∈ M_D ↔ 2ψ-χ ∈ M_D` (`mem_mainSet259_iff`), so inside
  `M_{D219}` there is no tiny-`η219` gain (Sub219's gain is for
  `2ψ ∉ closure(D)`, the tail). Off-diagonal pairs are not controlled
  by the diagonal weighted-good hypothesis `SignedMainInput257`.
* (§4) Univ signed sum `N²Σ_{ψ∈Φ}Ŝ(2ψ)·cross_r(ψ,ψ)`
  (`univErrPart259_eq`), triangle bound (`norm_univErrPart_le259`),
  and evaluated Cauchy–Schwarz bound
  `‖U_r(Φ)‖ ≤ |S|^{r+2}·√|S|` for `Φ.card ≤ N`
  (`norm_univErrPart_cs_le259`, using `Σ_ψ‖Ŝ(2ψ)‖² ≤ α`).
* (§5) **Good/weight restriction cost.** Per fibre
  `‖errPart215 S T Φ‖ ≤ |S|·|T|` (`norm_errPart_le259`); bad
  unweighted part `≤ |S|^{r+2}` (`norm_bad_univErr259`, Sub214 exact
  `Σ_{univ^r}|E_y| = |S|^{r+1}`); bad weighted part `≤ |S|·N^r`
  (`norm_bad_weighted259`). The weight `1/|E_y|` breaks snoc
  orthogonality (`|E_{snoc y a}|` depends on `(y,a)` jointly), so §1
  applies only to the unweighted univ sum.
* (§6) Budget: `(1/4)ατ(r)#good_r ≤ α|S|^{r+1}/(4(2K)^{r-1})`
  (`budget_le_tau_decay259`: `τ(r)=τ₁/(2K)^{r-1}`, `#good_r≤|S|^r`)
  and `budget·(4(2K)^{r-1}/α) ≤ |S|^{r+2}` (`recursion_route_loss259`):
  the bad-fibre loss exceeds the budget by factor `4(2K)^{r-1}/α`.
  The `≈1/α` loss of Sub263 §4 is univ→good once at the final level
  (`Σ|E|=|S|^{r+1}` vs max budget `α|S|^{r+1}`); against the actual
  budget it is `α^{-1}(2K)^{r-1}(|S|/τ₁)(|S|^r/#good_r)`, exponential
  in `r` since `τ(r+1)=τ(r)/(2K)` decays while univ totals grow like
  `|S|^r`. Paying the conversion at every level (weighted-good
  induction) injects a fresh loss per level, propagated by `|S|` per
  remaining level: `(r+1)×` the one-shot `|S|^{r+1}`-scale loss with
  the sharp per-fibre bound, `α^{-r}`-type with the crude
  `|S|·N^r` bound. Either way: does not close.

## Verdict

Exact univ snoc recursion proved (§1–§2), but it does **not** close
`SignedMainInput257` at `D219`: (i) diagonal→off-diagonal coupling
inside `M_{D219}`, no `η219` gain there; (ii) `1/|E_y|` over
`good_r` not preserved by snoc recursion, univ→good costs
`≥ α^{-1}(2K)^{r-1}` against budget (§6). `SignedMainInput257`
remains the exact remaining input (Sub263).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub215FourierPair
open Erdos787Analytic.Sub216L2Pair
open Erdos787Analytic.Sub217TailGain
open Erdos787Analytic.Sub219ModelSq
open Erdos787Analytic.Sub263SignedMain
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub271SignedMainRec

set_option maxRecDepth 8192

/-! ## §1. Univ cross moments and the exact snoc recursion -/

/-- Unweighted univ cross moment at level `r`:
`cross_r(ψ,φ) = Σ_{y∈univ^r} conj(Ê_y ψ)·conj(Ê_y φ)`. -/
noncomputable def crossUniv259 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (ψ φ : AddChar (ZMod N) ℂ) : ℂ :=
  ∑ y : Fin r → ZMod N,
    (starRingEnd ℂ) (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ)
      * (starRingEnd ℂ) (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) φ)

/-- Unweighted univ signed partial sum over `Φ` at level `r`. -/
noncomputable def univErrPart259 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (Φ : Finset (AddChar (ZMod N) ℂ)) : ℂ :=
  ∑ y : Fin r → ZMod N,
    errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ

/-- `conj(Ê_T θ) = Ê_T(-θ)` for an indicator (`ind215` is real). -/
theorem conj_fourierCoeff_ind215_neg259 {N : ℕ} [NeZero N] (T : Finset (ZMod N))
    (θ : AddChar (ZMod N) ℂ) :
    (starRingEnd ℂ) (fourierCoeff (ind215 T) θ)
      = fourierCoeff (ind215 T) (-θ) := by
  classical
  rw [conj_fourierCoeff_ind215216, fourierCoeff_ind215_eq_sum216]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
  simp

/-- Character orthogonality for a product of conjugates:
`Σ_a conj(θ a)·conj(θ' a) = N` if `θ+θ'=0`, else `0`. -/
theorem sum_a_conj_char_mul259 {N : ℕ} [NeZero N] (θ θ' : AddChar (ZMod N) ℂ) :
    (∑ a : ZMod N, (starRingEnd ℂ) (θ a) * (starRingEnd ℂ) (θ' a))
      = if θ + θ' = 0 then (N : ℂ) else 0 := by
  classical
  have hterm : ∀ a : ZMod N, (starRingEnd ℂ) (θ a) * (starRingEnd ℂ) (θ' a)
      = (-(θ + θ')) a := by
    intro a
    have h1 : (starRingEnd ℂ) (θ a) = (-θ) a := by
      rw [AddChar.neg_apply]
      exact (AddChar.map_neg_eq_conj θ a).symm
    have h2 : (starRingEnd ℂ) (θ' a) = (-θ') a := by
      rw [AddChar.neg_apply]
      exact (AddChar.map_neg_eq_conj θ' a).symm
    rw [h1, h2, ← AddChar.add_apply]
    congr 1
  rw [Finset.sum_congr rfl (fun a _ => hterm a), sum_char_apply219]
  by_cases h : θ + θ' = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; simp)]
  · rw [ite_eq_right h, ite_eq_right (by
      intro hc
      exact h (neg_eq_zero.mp hc))]

theorem sum_a_conj_snoc259 {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (y' : Fin r → ZMod N) (ψ φ : AddChar (ZMod N) ℂ) :
    (∑ a : ZMod N,
        (starRingEnd ℂ)
            (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
              (Fin.snoc y' a))) ψ)
          * (starRingEnd ℂ)
            (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
              (Fin.snoc y' a))) φ))
      = (N : ℂ) * ∑ χ : AddChar (ZMod N) ℂ,
          (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) (ψ + φ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ)) := by
  classical
  have hexp : ∀ (θ : AddChar (ZMod N) ℂ) (a : ZMod N),
      (starRingEnd ℂ)
          (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
            (Fin.snoc y' a))) θ)
        = ∑ χ : AddChar (ZMod N) ℂ,
            (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
              * ((starRingEnd ℂ)
                  (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (θ - χ))
                * (starRingEnd ℂ) ((θ - χ) a)) := by
    intro θ a
    rw [fourierCoeff_extSet38_snoc219 y' a θ]
    simp only [map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  have hstep1 : (∑ a : ZMod N,
        (starRingEnd ℂ)
            (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
              (Fin.snoc y' a))) ψ)
          * (starRingEnd ℂ)
            (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
              (Fin.snoc y' a))) φ))
      = ∑ a : ZMod N, ∑ χ : AddChar (ZMod N) ℂ, ∑ χ' : AddChar (ZMod N) ℂ,
          (((starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
              * (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)))
            * ((starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ')
              * (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (φ - χ'))))
            * ((starRingEnd ℂ) ((ψ - χ) a) * (starRingEnd ℂ) ((φ - χ') a)) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hexp ψ a, hexp φ a, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro χ' _
    ring
  have hstep2 : (∑ a : ZMod N, ∑ χ : AddChar (ZMod N) ℂ, ∑ χ' : AddChar (ZMod N) ℂ,
          (((starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
              * (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)))
            * ((starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ')
              * (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (φ - χ'))))
            * ((starRingEnd ℂ) ((ψ - χ) a) * (starRingEnd ℂ) ((φ - χ') a)))
      = ∑ χ : AddChar (ZMod N) ℂ, ∑ χ' : AddChar (ZMod N) ℂ,
          ((((starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
              * (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)))
            * ((starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ')
              * (starRingEnd ℂ)
                (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (φ - χ'))))
            * (if (ψ - χ) + (φ - χ') = 0 then (N : ℂ) else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ' _
    rw [← Finset.mul_sum, sum_a_conj_char_mul259]
  have hiff : ∀ χ χ' : AddChar (ZMod N) ℂ,
      ((ψ - χ) + (φ - χ') = 0) ↔ χ' = ψ + φ - χ := by
    intro χ χ'
    have heq : (ψ - χ) + (φ - χ') = (ψ + φ) - (χ + χ') := by abel
    rw [heq, sub_eq_zero]
    constructor
    · intro h
      rw [eq_sub_iff_add_eq]
      rw [add_comm χ' χ]
      exact h.symm
    · intro h
      have h2 : χ' + χ = ψ + φ := eq_sub_iff_add_eq.mp h
      rw [add_comm χ' χ] at h2
      exact h2.symm
  rw [hstep1, hstep2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_eq_single (ψ + φ - χ)]
  · have hcond : (ψ - χ) + (φ - (ψ + φ - χ)) = 0 := (hiff χ _).mpr rfl
    rw [ite_eq_left hcond]
    have harg : φ - (ψ + φ - χ) = χ - ψ := by abel
    rw [harg]
    ring
  · intro χ' _ hne
    have hcond : ¬ ((ψ - χ) + (φ - χ') = 0) := by
      intro hc
      exact hne ((hiff χ χ').mp hc)
    rw [ite_eq_right hcond, mul_zero]
  · intro hcon
    exact absurd (Finset.mem_univ _) hcon

/-- **Exact cross recursion (univ, unweighted)**:
`cross_{r+1}(ψ,φ) = N Σ_χ conj(T̂(ψ-χ))·conj(T̂(χ-ψ))·cross_r(χ,ψ+φ-χ)`,
`T = 2S`. -/
theorem crossUniv259_succ259_exact259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (ψ φ : AddChar (ZMod N) ℂ) :
    crossUniv259 S (r + 1) ψ φ
      = (N : ℂ) * ∑ χ : AddChar (ZMod N) ℂ,
          ((starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ)))
            * crossUniv259 S r χ (ψ + φ - χ) := by
  classical
  have hreindex : crossUniv259 S (r + 1) ψ φ
      = ∑ y' : Fin r → ZMod N, ∑ a : ZMod N,
          (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
                (Fin.snoc y' a))) ψ)
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
                (Fin.snoc y' a))) φ) := by
    unfold crossUniv259
    have h := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r + 1) => ZMod N))
      (fun y : Fin (r + 1) → ZMod N =>
        (starRingEnd ℂ)
            (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) y)) ψ)
          * (starRingEnd ℂ)
            (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1) y)) φ))
    rw [← h, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun a _ => ?_
    simp [Fin.snocEquiv_apply]
  rw [hreindex]
  calc (∑ y' : Fin r → ZMod N, ∑ a : ZMod N,
          (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
                (Fin.snoc y' a))) ψ)
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S (r + 1)
                (Fin.snoc y' a))) φ))
      = ∑ y' : Fin r → ZMod N, (N : ℂ) * ∑ χ : AddChar (ZMod N) ℂ,
          (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) (ψ + φ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ)) :=
        Finset.sum_congr rfl (fun y' _ => sum_a_conj_snoc259 S r y' ψ φ)
    _ = (N : ℂ) * ∑ y' : Fin r → ZMod N, ∑ χ : AddChar (ZMod N) ℂ,
          (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) (ψ + φ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ)) := by
        rw [Finset.mul_sum]
    _ = (N : ℂ) * ∑ χ : AddChar (ZMod N) ℂ, ∑ y' : Fin r → ZMod N,
          (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) χ)
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y')) (ψ + φ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ)) := by
        congr 1
        exact Finset.sum_comm
    _ = (N : ℂ) * ∑ χ : AddChar (ZMod N) ℂ,
          ((starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
            * (starRingEnd ℂ)
              (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ)))
            * crossUniv259 S r χ (ψ + φ - χ) := by
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        unfold crossUniv259
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        ring

/-- Coefficient norm (odd `N`): `‖conj(T̂(ψ-χ))·conj(T̂(χ-ψ))‖
= ‖Ŝ((ψ-χ)+(ψ-χ))‖²`. -/
theorem coeff_norm259 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (ψ χ : AddChar (ZMod N) ℂ) :
    ‖(starRingEnd ℂ)
          (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ))
        * (starRingEnd ℂ)
          (fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) (χ - ψ))‖
      = ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2 := by
  classical
  have h1 : (χ - ψ) + (χ - ψ) = -((ψ - χ) + (ψ - χ)) := by abel
  have hconj : fourierCoeff (ind215 S) ((χ - ψ) + (χ - ψ))
      = (starRingEnd ℂ) (fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))) := by
    rw [h1, ← conj_fourierCoeff_ind215_neg259]
  rw [norm_mul, fourierCoeff_twoS38 hNodd S (ψ - χ),
    fourierCoeff_twoS38 hNodd S (χ - ψ), hconj]
  simp [pow_two]

/-- **Norm recursion for cross moments** (odd `N`). -/
theorem norm_crossUniv_succ_le259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (ψ φ : AddChar (ZMod N) ℂ) :
    ‖crossUniv259 S (r + 1) ψ φ‖
      ≤ (N : ℝ) * ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2
            * ‖crossUniv259 S r χ (ψ + φ - χ)‖ := by
  classical
  rw [crossUniv259_succ259_exact259 S r ψ φ]
  have hnormN : ‖(N : ℂ)‖ = (N : ℝ) := by simp
  rw [norm_mul, hnormN]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun χ _ => ?_))
  rw [norm_mul, coeff_norm259 hNodd S ψ χ]

/-- Weight total (odd `N`): `Σ_χ ‖Ŝ(2ψ-2χ)‖² = α`. -/
theorem sum_weights259 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ χ : AddChar (ZMod N) ℂ,
        ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2)
      = (S.card : ℝ) / (N : ℝ) := by
  classical
  have h1 : (∑ χ : AddChar (ZMod N) ℂ,
        ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2)
      = ∑ χ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff
            (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2 :=
    Finset.sum_congr rfl (fun χ _ => by
      rw [fourierCoeff_twoS38 hNodd S (ψ - χ)])
  have h2 : (∑ χ : AddChar (ZMod N) ℂ,
        ‖fourierCoeff
          (ind215 (Sub38ExtensionEnergy.twoS38 S)) (ψ - χ)‖ ^ 2)
      = ∑ θ : AddChar (ZMod N) ℂ,
          ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) θ‖ ^ 2 := by
    simpa using Equiv.sum_comp (Equiv.subLeft ψ)
      (fun θ : AddChar (ZMod N) ℂ =>
        ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) θ‖ ^ 2)
  have h3 : (∑ θ : AddChar (ZMod N) ℂ,
        ‖fourierCoeff (ind215 (Sub38ExtensionEnergy.twoS38 S)) θ‖ ^ 2)
      = ∑ φ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) φ‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun θ _ => by rw [fourierCoeff_twoS38 hNodd S θ])]
    have hbij : Function.Bijective (fun θ : AddChar (ZMod N) ℂ => θ + θ) :=
      (addChar_add_self_injective215 hNodd).bijective_of_finite
    let e : AddChar (ZMod N) ℂ ≃ AddChar (ZMod N) ℂ := Equiv.ofBijective _ hbij
    have h4 := Equiv.sum_comp e (fun φ : AddChar (ZMod N) ℂ =>
      ‖fourierCoeff (ind215 S) φ‖ ^ 2)
    simpa [e] using h4
  rw [h1, h2, h3, sum_norm_sq_coeff_ind215]

/-- `Σ_ψ ‖Ŝ(ψ+ψ)‖² = α` (odd `N`, doubling permutation + Parseval). -/
theorem sum_norm_sq_add_self259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) :
    (∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      = (S.card : ℝ) / (N : ℝ) := by
  classical
  have hbij : Function.Bijective (fun ψ : AddChar (ZMod N) ℂ => ψ + ψ) :=
    (addChar_add_self_injective215 hNodd).bijective_of_finite
  let e : AddChar (ZMod N) ℂ ≃ AddChar (ZMod N) ℂ := Equiv.ofBijective _ hbij
  have h4 := Equiv.sum_comp e (fun φ : AddChar (ZMod N) ℂ =>
    ‖fourierCoeff (ind215 S) φ‖ ^ 2)
  have h3 : (∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      = ∑ φ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 S) φ‖ ^ 2 := by
    simpa [e] using h4
  rw [h3, sum_norm_sq_coeff_ind215]

/-- Diagonal weight: `χ = ψ` term in `sum_weights259` is `α²`
(weight `‖Ŝ(0)‖²`), i.e. normalised weight `α`. -/
theorem diag_weight259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    ‖fourierCoeff (ind215 S) ((ψ - ψ) + (ψ - ψ))‖ ^ 2
      = (((S.card : ℝ) / (N : ℝ)) ^ 2) := by
  simp only [sub_self, add_zero]
  rw [fourierCoeff_ind215_zero]
  simp

/-- `‖Ŝ(θ)‖ ≤ α` for every character (Sub217 at `T=S`). -/
theorem norm_S_le_alpha259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (θ : AddChar (ZMod N) ℂ) :
    ‖fourierCoeff (ind215 S) θ‖ ≤ (S.card : ℝ) / (N : ℝ) :=
  norm_fourierCoeff_ind215_le217 S θ

/-! ## §2. Uniform bound: per-level factor `1` normalised -/

/-- **Uniform cross bound**: `‖cross_r(ψ,φ)‖ ≤ α²·|S|^r` (odd `N`). -/
theorem norm_crossUniv_le259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (ψ φ : AddChar (ZMod N) ℂ) :
    ‖crossUniv259 S r ψ φ‖
      ≤ (((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  induction r generalizing ψ φ with
  | zero =>
      have h0 : crossUniv259 S 0 ψ φ
          = (starRingEnd ℂ) (fourierCoeff (ind215 S) ψ)
            * (starRingEnd ℂ) (fourierCoeff (ind215 S) φ) := by
        simp [crossUniv259, Sub38ExtensionEnergy.extSet38_zero]
      rw [h0, norm_mul]
      simp only [RCLike.norm_conj]
      have hψ := norm_S_le_alpha259 S ψ
      have hφ := norm_S_le_alpha259 S φ
      have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hNpos.le
      calc ‖fourierCoeff (ind215 S) ψ‖ * ‖fourierCoeff (ind215 S) φ‖
          ≤ (((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ 0 := by
            rw [pow_zero, mul_one, pow_two]
            exact mul_le_mul hψ hφ (norm_nonneg _) hαnn
  | succ r ih =>
      refine le_trans (norm_crossUniv_succ_le259 hNodd S r ψ φ) ?_
      have hsumle : (∑ χ : AddChar (ZMod N) ℂ,
            ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2
              * ‖crossUniv259 S r χ (ψ + φ - χ)‖)
          ≤ ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r)
            * ((S.card : ℝ) / (N : ℝ)) := by
        calc (∑ χ : AddChar (ZMod N) ℂ,
              ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2
                * ‖crossUniv259 S r χ (ψ + φ - χ)‖)
            ≤ ∑ χ : AddChar (ZMod N) ℂ,
                ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2
                  * ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r) :=
              Finset.sum_le_sum (fun χ _ =>
                mul_le_mul_of_nonneg_left (ih χ (ψ + φ - χ)) (sq_nonneg _))
          _ = ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r)
              * ∑ χ : AddChar (ZMod N) ℂ,
                  ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun χ _ => by ring
          _ = ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r)
              * ((S.card : ℝ) / (N : ℝ)) := by
              rw [sum_weights259 hNodd S ψ]
      have hmul := mul_le_mul_of_nonneg_left hsumle hNpos.le
      refine le_trans hmul (le_of_eq ?_)
      rw [pow_succ]
      field_simp
      ring

/-- Normalised form: `‖cross_r‖·N/|S|^{r+1} ≤ α` (needs `S` nonempty). -/
theorem norm_crossUniv_normalized259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSpos : 0 < S.card) (r : ℕ)
    (ψ φ : AddChar (ZMod N) ℂ) :
    ‖crossUniv259 S r ψ φ‖ * (N : ℝ) / (S.card : ℝ) ^ (r + 1)
      ≤ (S.card : ℝ) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have h := norm_crossUniv_le259 hNodd S r ψ φ
  have hpow : (0 : ℝ) < (S.card : ℝ) ^ (r + 1) := pow_pos hSposR _
  rw [div_le_iff₀ hpow]
  calc ‖crossUniv259 S r ψ φ‖ * (N : ℝ)
      ≤ ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h hNpos.le
    _ = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ (r + 1) := by
        rw [pow_succ]
        field_simp
        ring

/-- **Base case `r=0` from hp1** (Sub263, re-exported):
`Re(err215 S S) ≥ -α|S|²`. -/
theorem base_zero259 {N : ℕ} [NeZero N] (hNodd : Odd N) (S : Finset (ZMod N))
    {kf : ℕ}
    (hhp1 : (S.card : ℝ) ^ 2 / (8 * Real.exp (363 * (kf : ℝ)))
      ≤ Sub44Propagation.midRepSum44 S) :
    -(((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ 2) ≤ (err215 S S).re :=
  (re_err215_self_ge_of_hp1_257 hNodd S hhp1).2

theorem univErrPart_zero259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (Φ : Finset (AddChar (ZMod N) ℂ)) :
    univErrPart259 S 0 Φ = errPart215 S S Φ := by
  simp [univErrPart259, Sub38ExtensionEnergy.extSet38_zero]

/-! ## §3. Diagonal → off-diagonal coupling inside `M_D` -/

/-- For `ψ ∈ M_D`: `χ ∈ M_D ↔ (ψ+ψ-χ) ∈ M_D`. -/
theorem mem_mainSet259_iff {N : ℕ} [NeZero N] (D : Finset (AddChar (ZMod N) ℂ))
    (ψ χ : AddChar (ZMod N) ℂ) (hψ : ψ ∈ mainSet215 D) :
    χ ∈ mainSet215 D ↔ (ψ + ψ - χ) ∈ mainSet215 D := by
  classical
  have hψ2 : ψ + ψ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) :=
    (Finset.mem_filter.mp hψ).2
  have hId1 : (ψ + ψ - χ) + (ψ + ψ - χ)
      = (ψ + ψ) + (ψ + ψ) - (χ + χ) := by abel
  have hId2 : χ + χ
      = (ψ + ψ) + (ψ + ψ) - ((ψ + ψ - χ) + (ψ + ψ - χ)) := by abel
  constructor
  · intro hχ
    have hχ2 : χ + χ ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) :=
      (Finset.mem_filter.mp hχ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hId1]
    exact AddSubgroup.sub_mem _ (add_mem hψ2 hψ2) hχ2
  · intro hχ
    have hχ2 : (ψ + ψ - χ) + (ψ + ψ - χ)
        ∈ AddSubgroup.closure (↑D : Set (AddChar (ZMod N) ℂ)) :=
      (Finset.mem_filter.mp hχ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hId2]
    exact AddSubgroup.sub_mem _ (add_mem hψ2 hψ2) hχ2

/-- Weight mass inside `M_D` at most `α`. -/
theorem sum_weights_mainSet_le259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (ψ : AddChar (ZMod N) ℂ)
    (D : Finset (AddChar (ZMod N) ℂ)) :
    (∑ χ ∈ mainSet215 D,
        ‖fourierCoeff (ind215 S) ((ψ - χ) + (ψ - χ))‖ ^ 2)
      ≤ (S.card : ℝ) / (N : ℝ) := by
  rw [← sum_weights259 hNodd S ψ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun χ _ _ => sq_nonneg _)

/-! ## §4. Univ signed sum -/

/-- Univ signed partial sum in cross form. -/
theorem univErrPart259_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ℕ)
    (Φ : Finset (AddChar (ZMod N) ℂ)) :
    univErrPart259 S r Φ
      = (N : ℂ) ^ 2 * ∑ ψ ∈ Φ,
          fourierCoeff (ind215 S) (ψ + ψ) * crossUniv259 S r ψ ψ := by
  classical
  calc univErrPart259 S r Φ
      = ∑ y : Fin r → ZMod N,
          (N : ℂ) ^ 2 * ∑ ψ ∈ Φ,
            fourierCoeff (ind215 S) (ψ + ψ)
              * ((starRingEnd ℂ)
                  (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ)) ^ 2 := rfl
    _ = ∑ y : Fin r → ZMod N, ∑ ψ ∈ Φ, (N : ℂ) ^ 2
          * (fourierCoeff (ind215 S) (ψ + ψ)
            * (((starRingEnd ℂ)
                  (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ))
                * ((starRingEnd ℂ)
                  (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ)))) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        ring
    _ = ∑ ψ ∈ Φ, ∑ y : Fin r → ZMod N, (N : ℂ) ^ 2
          * (fourierCoeff (ind215 S) (ψ + ψ)
            * (((starRingEnd ℂ)
                  (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ))
                * ((starRingEnd ℂ)
                  (fourierCoeff (ind215 (Sub38ExtensionEnergy.extSet38 S r y)) ψ)))) :=
        Finset.sum_comm
    _ = (N : ℂ) ^ 2 * ∑ ψ ∈ Φ,
          fourierCoeff (ind215 S) (ψ + ψ) * crossUniv259 S r ψ ψ := by
        unfold crossUniv259
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [Finset.mul_sum, Finset.mul_sum]

/-- Triangle bound for the univ signed sum. -/
theorem norm_univErrPart_le259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖univErrPart259 S r Φ‖
      ≤ (N : ℝ) ^ 2 * ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r)
        * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ := by
  classical
  rw [univErrPart259_eq S r Φ]
  have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by simp
  rw [norm_mul, hnormN]
  have hstep : ‖∑ ψ ∈ Φ,
        fourierCoeff (ind215 S) (ψ + ψ) * crossUniv259 S r ψ ψ‖
      ≤ ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * ((((S.card : ℝ) / (N : ℝ)) ^ 2) * (S.card : ℝ) ^ r) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_crossUniv_le259 hNodd S r ψ ψ)
      (norm_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left hstep (by positivity)) (le_of_eq ?_)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => by ring

/-- **Evaluated Cauchy–Schwarz bound for the univ signed sum**:
for `Φ.card ≤ N`, `‖U_r(Φ)‖ ≤ |S|^{r+2}·√|S|` (odd `N`).
Proof: CS over `Φ` with `Σ_Φ‖Ŝ(2ψ)‖² ≤ α`
(`sum_norm_sq_add_self259`, subset) and
`‖cross_r(ψ,ψ)‖ ≤ α²|S|^r`; then `√(α·N·(α²|S|^r)²)` evaluates to
`|S|^{r+2}√|S|/N²·N²` using `αN = |S|`. -/
theorem norm_univErrPart_cs_le259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ))
    (hΦcard : Φ.card ≤ N) :
    ‖univErrPart259 S r Φ‖
      ≤ (S.card : ℝ) ^ (r + 2) * Real.sqrt (S.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set α : ℝ := (S.card : ℝ) / (N : ℝ) with hαdef
  set C : ℝ := α ^ 2 * (S.card : ℝ) ^ r with hCdef
  have hαnn : (0 : ℝ) ≤ α := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hCnn : (0 : ℝ) ≤ C := by positivity
  have hA_nonneg : (0 : ℝ) ≤ ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2 :=
    Finset.sum_nonneg (fun ψ _ => sq_nonneg _)
  have hB_nonneg : (0 : ℝ) ≤ ∑ ψ ∈ Φ, ‖crossUniv259 S r ψ ψ‖ ^ 2 :=
    Finset.sum_nonneg (fun ψ _ => sq_nonneg _)
  have hsum_nonneg : (0 : ℝ) ≤ ∑ ψ ∈ Φ,
      ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖crossUniv259 S r ψ ψ‖ :=
    Finset.sum_nonneg (fun ψ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Φ
    (fun ψ => ‖fourierCoeff (ind215 S) (ψ + ψ)‖)
    (fun ψ => ‖crossUniv259 S r ψ ψ‖)
  have hle_sqrt : (∑ ψ ∈ Φ,
        ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖crossUniv259 S r ψ ψ‖)
      ≤ Real.sqrt (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
        * Real.sqrt (∑ ψ ∈ Φ, ‖crossUniv259 S r ψ ψ‖ ^ 2) := by
    have h1 : (∑ ψ ∈ Φ,
          ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖crossUniv259 S r ψ ψ‖)
        = Real.sqrt ((∑ ψ ∈ Φ,
            ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖crossUniv259 S r ψ ψ‖) ^ 2) :=
      (Real.sqrt_sq hsum_nonneg).symm
    rw [h1]
    refine le_trans (Real.sqrt_le_sqrt hcs) (le_of_eq ?_)
    rw [Real.sqrt_mul hA_nonneg]
  have hAle : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2) ≤ α := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Φ)
      (f := fun ψ => ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
      (fun ψ _ _ => sq_nonneg _)
    refine le_trans hle (le_of_eq ?_)
    rw [sum_norm_sq_add_self259 hNodd S]
  have hBle : (∑ ψ ∈ Φ, ‖crossUniv259 S r ψ ψ‖ ^ 2) ≤ (N : ℝ) * C ^ 2 := by
    calc (∑ ψ ∈ Φ, ‖crossUniv259 S r ψ ψ‖ ^ 2)
        ≤ ∑ _ψ ∈ Φ, C ^ 2 :=
          Finset.sum_le_sum (fun ψ _ =>
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_crossUniv_le259 hNodd S r ψ ψ) 2)
      _ = (Φ.card : ℝ) * C ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * C ^ 2 := by
          have hcast : (Φ.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hΦcard
          exact mul_le_mul_of_nonneg_right hcast (sq_nonneg _)
  have hsqrt_prod : Real.sqrt (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ ^ 2)
        * Real.sqrt (∑ ψ ∈ Φ, ‖crossUniv259 S r ψ ψ‖ ^ 2)
      ≤ Real.sqrt α * Real.sqrt ((N : ℝ) * C ^ 2) :=
    mul_le_mul (Real.sqrt_le_sqrt hAle) (Real.sqrt_le_sqrt hBle)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hstep1 : ‖univErrPart259 S r Φ‖
      ≤ (N : ℝ) ^ 2 * (Real.sqrt α * Real.sqrt ((N : ℝ) * C ^ 2)) := by
    have hnormsum : ‖∑ ψ ∈ Φ,
          fourierCoeff (ind215 S) (ψ + ψ) * crossUniv259 S r ψ ψ‖
        ≤ ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖ * ‖crossUniv259 S r ψ ψ‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun ψ _ => by rw [norm_mul]))
    rw [univErrPart259_eq S r Φ]
    have hnormN : ‖(N : ℂ) ^ 2‖ = (N : ℝ) ^ 2 := by simp
    rw [norm_mul, hnormN]
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hnormsum hle_sqrt) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
  -- evaluate: N²·√α·√(N·C²) = |S|^{r+2}·√|S|
  have hαN : α * (N : ℝ) = (S.card : ℝ) := by
    rw [hαdef]
    field_simp
  have heval : (N : ℝ) ^ 2 * (Real.sqrt α * Real.sqrt ((N : ℝ) * C ^ 2))
      = (S.card : ℝ) ^ (r + 2) * Real.sqrt (S.card : ℝ) := by
    have hsqrt1 : Real.sqrt ((N : ℝ) * C ^ 2) = Real.sqrt (N : ℝ) * C := by
      rw [Real.sqrt_mul hNpos.le, Real.sqrt_sq hCnn]
    rw [hsqrt1]
    have hsqrtα : Real.sqrt α * Real.sqrt (N : ℝ) = Real.sqrt (S.card : ℝ) := by
      rw [← Real.sqrt_mul hαnn, hαN]
    calc (N : ℝ) ^ 2 * (Real.sqrt α * (Real.sqrt (N : ℝ) * C))
        = ((N : ℝ) ^ 2 * C) * (Real.sqrt α * Real.sqrt (N : ℝ)) := by ring
      _ = ((N : ℝ) ^ 2 * (α ^ 2 * (S.card : ℝ) ^ r)) * Real.sqrt (S.card : ℝ) := by
          rw [hsqrtα]
      _ = (S.card : ℝ) ^ (r + 2) * Real.sqrt (S.card : ℝ) := by
          congr 1
          rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ, pow_succ, hαdef]
          field_simp
          ring
  exact le_trans hstep1 (le_of_eq heval)

/-! ## §5. Good/weight restriction cost -/

/-- Per-fibre triangle bound: `‖errPart215 S T Φ‖ ≤ |S|·|T|`. -/
theorem norm_errPart_le259 {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖errPart215 S T Φ‖ ≤ (S.card : ℝ) * (T.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hsum_le : (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
        * ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
      ≤ ((S.card : ℝ) / (N : ℝ)) * ((T.card : ℝ) / (N : ℝ)) := by
    calc (∑ ψ ∈ Φ, ‖fourierCoeff (ind215 S) (ψ + ψ)‖
          * ‖fourierCoeff (ind215 T) ψ‖ ^ 2)
        ≤ ∑ ψ ∈ Φ, (((S.card : ℝ) / (N : ℝ))
            * ‖fourierCoeff (ind215 T) ψ‖ ^ 2) :=
          Finset.sum_le_sum (fun ψ _ =>
            mul_le_mul_of_nonneg_right (norm_S_le_alpha259 S (ψ + ψ))
              (sq_nonneg _))
      _ = ((S.card : ℝ) / (N : ℝ))
          * ∑ ψ ∈ Φ, ‖fourierCoeff (ind215 T) ψ‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ((S.card : ℝ) / (N : ℝ))
          * ∑ ψ : AddChar (ZMod N) ℂ, ‖fourierCoeff (ind215 T) ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ψ _ _ => sq_nonneg _)) hαnn
      _ = ((S.card : ℝ) / (N : ℝ)) * ((T.card : ℝ) / (N : ℝ)) := by
          rw [sum_norm_sq_coeff_ind215]
  refine le_trans (norm_errPart215_le S T Φ) ?_
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity)
  refine le_trans hmul (le_of_eq ?_)
  field_simp

/-- Univ = good + bad split for the unweighted signed sum. -/
theorem univErrPart259_eq_good_add_bad259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) :
    univErrPart259 S r Φ
      = (∑ y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r,
          errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ)
        + ∑ y ∈ Finset.univ.filter
            (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
          errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y => y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)
    (fun y => errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ)
  have hgood : Finset.univ.filter
        (fun y => y ∈ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)
      = goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r := by
    ext y
    simp
  unfold univErrPart259
  rw [← hsplit, hgood]

/-- **Bad-fibre cost (unweighted)**: `≤ |S|^{r+2}`. -/
theorem norm_bad_univErr259 {N : ℕ} [NeZero N] (hNodd : Odd N)
    (S : Finset (ZMod N)) (τ₁ K : ℝ) (r : ℕ)
    (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ‖
      ≤ (S.card : ℝ) ^ (r + 2) := by
  classical
  have hScardnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  calc ‖∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ‖
      ≤ ∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        ‖errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        (S.card : ℝ)
          * ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        Finset.sum_le_sum (fun y _ => norm_errPart_le259 S _ Φ)
    _ = (S.card : ℝ) * ∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (S.card : ℝ) * ∑ y ∈ (Finset.univ : Finset (Fin r → ZMod N)),
          ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun y _ _ => Nat.cast_nonneg _)) hScardnn
    _ = (S.card : ℝ) ^ (r + 2) := by
        rw [Sub214OffDiag.sum_card_extSet38_univ_cast214 hNodd S r,
          show r + 2 = (r + 1) + 1 from rfl, pow_succ]
        ring

/-- Weighted univ sum (weighting of `errSumPart215` over all tuples). -/
noncomputable def univWeighted259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) : ℂ :=
  ∑ y : Fin r → ZMod N,
    (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
      * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ

/-- **Bad-fibre cost (weighted)**: `≤ |S|·N^r`. -/
theorem norm_bad_weighted259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (r : ℕ) (Φ : Finset (AddChar (ZMod N) ℂ)) :
    ‖∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ‖
      ≤ (S.card : ℝ) * (N : ℝ) ^ r := by
  classical
  have hScardnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hper : ∀ y ∈ Finset.univ.filter
        (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
      ‖(((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ‖
        ≤ (S.card : ℝ) := by
    intro y _
    have hnn := inv_nonneg.mpr (Nat.cast_nonneg
      (α := ℝ) (Sub38ExtensionEnergy.extSet38 S r y).card)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hE : ((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ) = 0
    · have hle := norm_errPart_le259 S (Sub38ExtensionEnergy.extSet38 S r y) Φ
      rw [hE, mul_zero] at hle
      have hzero : errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ = 0 :=
        norm_le_zero_iff.mp hle
      rw [hzero]
      simp [hScardnn]
    · have hle := mul_le_mul_of_nonneg_left
        (norm_errPart_le259 S (Sub38ExtensionEnergy.extSet38 S r y) Φ) hnn
      refine le_trans hle (le_of_eq ?_)
      field_simp
  calc ‖∑ y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        (((Sub38ExtensionEnergy.extSet38 S r y).card : ℝ))⁻¹
          * errPart215 S (Sub38ExtensionEnergy.extSet38 S r y) Φ‖
      ≤ ∑ _y ∈ Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r),
        (S.card : ℝ) :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum hper)
    _ = ((Finset.univ.filter
          (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)).card : ℝ)
        * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ r * (S.card : ℝ) := by
        have hcard : (Finset.univ.filter
              (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)).card
            ≤ N ^ r := by
          refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq ?_)
          simp [ZMod.card N]
        have hcast : ((Finset.univ.filter
              (fun y => y ∉ goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r)).card : ℝ)
            ≤ (N : ℝ) ^ r := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcast hScardnn
    _ = (S.card : ℝ) * (N : ℝ) ^ r := by ring

/-! ## §6. Budget comparison: the loss factor -/

/-- Budget bound with `τ` decay: for `1≤r`, `0≤τ₁`, `0<K`, `τ₁≤|S|`:
`(1/4)ατ(r)#good_r ≤ α|S|^{r+1}/(4(2K)^{r-1})`. -/
theorem budget_le_tau_decay259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (τ₁ K : ℝ) (hτ₁nn : 0 ≤ τ₁) (hKpos : 0 < K) {r : ℕ}
    (hτ₁le : τ₁ ≤ (S.card : ℝ)) :
    (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ (r + 1)
        / (4 * (2 * K) ^ (r - 1)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hαnn : (0 : ℝ) ≤ (S.card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hgood : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 τ₁ K) r
    exact_mod_cast h
  have hpowpos : (0 : ℝ) < (2 * K) ^ (r - 1) :=
    pow_pos (mul_pos (by norm_num) hKpos) _
  have htau_le : Sub44Propagation.tau44 τ₁ K r
      ≤ (S.card : ℝ) / (2 * K) ^ (r - 1) := by
    show τ₁ / (2 * K) ^ (r - 1) ≤ (S.card : ℝ) / (2 * K) ^ (r - 1)
    exact div_le_div_of_nonneg_right hτ₁le hpowpos.le
  have htau_nn : (0 : ℝ) ≤ Sub44Propagation.tau44 τ₁ K r := by
    show (0 : ℝ) ≤ τ₁ / (2 * K) ^ (r - 1)
    exact div_nonneg hτ₁nn hpowpos.le
  have hprod_le : Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ ((S.card : ℝ) / (2 * K) ^ (r - 1)) * (S.card : ℝ) ^ r :=
    mul_le_mul htau_le hgood (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hpowpos.le)
  have hc : (0 : ℝ) ≤ (1 / 4) * ((S.card : ℝ) / (N : ℝ)) :=
    mul_nonneg (by norm_num) hαnn
  have hstep := mul_le_mul_of_nonneg_left hprod_le hc
  calc (1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
          * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      = ((1 / 4) * ((S.card : ℝ) / (N : ℝ)))
          * (Sub44Propagation.tau44 τ₁ K r
            * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)) := by ring
    _ ≤ ((1 / 4) * ((S.card : ℝ) / (N : ℝ)))
          * (((S.card : ℝ) / (2 * K) ^ (r - 1)) * (S.card : ℝ) ^ r) := hstep
    _ = ((S.card : ℝ) / (N : ℝ)) * (S.card : ℝ) ^ (r + 1)
          / (4 * (2 * K) ^ (r - 1)) := by
          rw [pow_succ]
          field_simp

/-- **Exact loss factor**: `budget · (4(2K)^{r-1}/α) ≤ |S|^{r+2}`
(the unweighted bad-fibre bound of §5). I.e. the route
`univ recursion + bad-fibre subtraction` proves a lower bound weaker
than `SignedMainInput257`'s budget by the factor `4(2K)^{r-1}/α`. -/
theorem recursion_route_loss259 {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (hSpos : 0 < S.card) (τ₁ K : ℝ) (hKpos : 0 < K) {r : ℕ}
    (hτ₁le : τ₁ ≤ (S.card : ℝ)) :
    ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      * (4 * (2 * K) ^ (r - 1) / ((S.card : ℝ) / (N : ℝ)))
      ≤ (S.card : ℝ) ^ (r + 2) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hαpos : (0 : ℝ) < (S.card : ℝ) / (N : ℝ) := div_pos hSposR hNpos
  have hαne : ((S.card : ℝ) / (N : ℝ)) ≠ 0 := hαpos.ne'
  have hpowne : (2 * K) ^ (r - 1) ≠ 0 :=
    pow_ne_zero _ (mul_pos (by norm_num) hKpos).ne'
  have hgood : ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) ^ r := by
    have h := Sub214OffDiag.card_goodPrefixes_le214 S
      (Sub44Propagation.tau44 τ₁ K) r
    exact_mod_cast h
  have hτeq : Sub44Propagation.tau44 τ₁ K r * (2 * K) ^ (r - 1) = τ₁ := by
    show (τ₁ / (2 * K) ^ (r - 1)) * (2 * K) ^ (r - 1) = τ₁
    exact div_mul_cancel₀ τ₁ hpowne
  have heq : ((1 / 4) * ((S.card : ℝ) / (N : ℝ)) * Sub44Propagation.tau44 τ₁ K r
        * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ))
      * (4 * (2 * K) ^ (r - 1) / ((S.card : ℝ) / (N : ℝ)))
      = τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ) := by
    have hgen : ∀ (a t g P : ℝ), a ≠ 0 →
        ((1 / 4) * a * t * g) * (4 * P / a) = (t * P) * g := by
      intro a t g P ha
      field_simp
    rw [hgen _ _ _ _ hαne, hτeq]
  rw [heq]
  calc τ₁ * ((goodPrefixes S (Sub44Propagation.tau44 τ₁ K) r).card : ℝ)
      ≤ (S.card : ℝ) * (S.card : ℝ) ^ r :=
        mul_le_mul hτ₁le hgood (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = (S.card : ℝ) ^ (r + 1) := by
        rw [pow_succ]
        ring
    _ ≤ (S.card : ℝ) ^ (r + 2) :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr hSpos) (by omega)

end Erdos787Analytic.Sub271SignedMainRec

#print axioms Erdos787Analytic.Sub271SignedMainRec.crossUniv259_succ259_exact259
#print axioms Erdos787Analytic.Sub271SignedMainRec.norm_crossUniv_succ_le259
#print axioms Erdos787Analytic.Sub271SignedMainRec.sum_weights259
#print axioms Erdos787Analytic.Sub271SignedMainRec.norm_crossUniv_le259
#print axioms Erdos787Analytic.Sub271SignedMainRec.norm_crossUniv_normalized259
#print axioms Erdos787Analytic.Sub271SignedMainRec.mem_mainSet259_iff
#print axioms Erdos787Analytic.Sub271SignedMainRec.norm_univErrPart_cs_le259
#print axioms Erdos787Analytic.Sub271SignedMainRec.norm_bad_univErr259
#print axioms Erdos787Analytic.Sub271SignedMainRec.norm_bad_weighted259
#print axioms Erdos787Analytic.Sub271SignedMainRec.budget_le_tau_decay259
#print axioms Erdos787Analytic.Sub271SignedMainRec.recursion_route_loss259
#print axioms Erdos787Analytic.Sub271SignedMainRec.base_zero259
