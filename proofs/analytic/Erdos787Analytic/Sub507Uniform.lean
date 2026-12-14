import Erdos787Analytic.Sub499Sampler
import Erdos787Analytic.Sub252MainTerm
import Erdos787Analytic.Sub314Iiiv
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.TuranConflict

/-!
# Sub486 — Bohr/fibre equidistribution ⇒ `UniformInt` (ZMod form), and the
conditional chain to `WeightedAt`

Scratch only: `C:\Temp\opencode\sub486_uniform.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub486_uniform.lean` (retry once). No sorry.

## Verdict (details in the `.md`)

* `pairSet241c S V = #{(a,b)∈V² : a+b∈2S}` (`Sub241cPairstep:127-129`) has the
  exact Fourier identity (§1, proof adapted from TuranConflict
  `pairEnergy38_cast_eq_main_add_error`, Sub56PairEnergyDirect):
  `pairSet = N²·Σ_ψ Ê_V(ψ)²·conj(Ê_{2S}(ψ))`, `Ê = fourierCoeff (ind56 ·)`,
  `fourierCoeff f ψ = (card G)⁻¹Σ_x f x·conj(ψ x)` (FiniteFourier:24-25).
* `Equip486 γ S α θ` (§2, the ONLY remaining equidistribution hypothesis,
  stated precisely for agent C): `α = |2S|/N > 0`, `θ ≥ 0`, and
  (i) fibre equidistribution of `2S` on `ker Φ_γ`-cosets:
  `∀t, α/2 ≤ fiberDens486 γ (2S) t ≤ 2α`, where `fiberDens486` is the density
  of `2S` in the coset `t + ker Φ_γ`;
  (ii) out-of-span `L²`: `Σ_{ψ∉spanChars268 γ} ‖relCoeff264 (2S) ψ‖² ≤ θ`.
  (At odd `N`, `|2S|=|S|` so `α=|S|/N=alpha250 S`, and (i)/(ii) for `2S`
  transport to `S` by the doubling automorphism `x↦2x` of `ZMod N` and
  character doubling `ψ↦2ψ`; see `.md` §3.)
* `uniformZMod486` (§5): under `Equip486`, for every `V ⊆ S`,
  `|V|² ≤ Lam486 α θ N · pairSet241c S V` with the explicit
  `Lam486 α θ N := 4/α + 16·θ·N`.  Proof: split the Fourier identity at
  `spanChars268 γ`.  The span part equals `Σ_{a,b∈V} fiberDens486 γ (2S) (a+b)`
  (§3, averaging over `ker Φ_γ`), hence `≥ (α/2)|V|²` by (i).  The out-of-span
  part is `≤ α·|V|²/4` for `|V| ≥ 16θN` by Cauchy–Schwarz against (ii), the
  fourth-moment bound `Σ_ψ‖Ê_V‖⁴ ≤ |V|³/N³` (Sub56), and
  `Ê_{2S} = α·rel_{2S}` (§4); small `V` use the diagonal
  `|V| ≤ pairSet241c S V` (Sub241c).  NOTE: the `16θN` term is load-bearing —
  `θ ≤ α²·poly` does NOT absorb it (see `.md` §4); the loss corollary below
  therefore carries the explicit numeric hypothesis `16θN ≤ (Dd kf)^198/2`.
* Chain (§§6–7): `uniformZMod486` at `S = X''.image f` ⇒ `UniformInt252 X'' Lam`
  (reverse Freiman transfer, Sub252 `pairSet_image_eq_intPairCount252` +
  `Sub13Freiman.card_image_eq_card_of_freimanIso`) ⇒
  `YTransfer253485 X'' Y (Lam-1)` (Sub499Sampler
  `yTransfer485_of_uniform485`) ⇒ `YTransfer253 X'' Y ((Dd kf)^198)` when
  `Lam ≤ (Dd kf)^198` (loss lemma §7: `4/α ≤ 2176·(Dd kf)^4 ≤ (Dd kf)^198/2`
  from the produced density floor `α ≥ 1/(544·(Dd kf)^4)`, Sub252
  `alpha_ge252`, plus `16θN ≤ (Dd kf)^198/2`) ⇒ `WeightedAt kf` (Sub497Hno
  `weightedAt484_of_yTransfer`).  `weightedAt486_of_equip` /
  `exists_kf0_weightedAt486` (§7) are the end-to-end conditional forms with
  only `Equip486` + the displayed `θ`-smallness remaining.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub56PairEnergyDirect
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub507Uniform

set_option maxRecDepth 8192

/-! ## §0. Audit checks (exact in-tree names) -/


/-! ## §1. Fourier identity for `pairSet241c` -/

/-- `pairSet` filter card as a representation sum into `2S`
(adapted from TuranConflict `pairEnergy38_eq_sum_rep_twoS`). -/
theorem pairSet_eq_sum_rep486 {N : ℕ} [NeZero N] (S V : Finset (ZMod N)) :
    (((V ×ˢ V).filter (fun q => q.1 + q.2
      ∈ Sub38ExtensionEnergy.twoS38 S)).card)
    = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, Sub11Energy.repCount V V t := by
  classical
  have hrep : ∀ t : ZMod N, Sub11Energy.repCount V V t
      = ∑ p ∈ V ×ˢ V, (if p.1 + p.2 = t then (1 : ℕ) else 0) := by
    intro t
    unfold Sub11Energy.repCount
    rw [Finset.card_filter]
  calc (((V ×ˢ V).filter (fun q => q.1 + q.2
          ∈ Sub38ExtensionEnergy.twoS38 S)).card)
      = ∑ p ∈ V ×ˢ V, (if p.1 + p.2 ∈ Sub38ExtensionEnergy.twoS38 S
          then (1 : ℕ) else 0) := by
        rw [Finset.card_filter]
    _ = ∑ p ∈ V ×ˢ V, ∑ t ∈ Sub38ExtensionEnergy.twoS38 S,
          (if p.1 + p.2 = t then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_ite_eq]
    _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, ∑ p ∈ V ×ˢ V,
          (if p.1 + p.2 = t then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ t ∈ Sub38ExtensionEnergy.twoS38 S, Sub11Energy.repCount V V t :=
        Finset.sum_congr rfl (fun t _ => (hrep t).symm)

/-- **Fourier identity for `pairSet241c`** (arbitrary `V`; proof adapted
from TuranConflict `pairEnergy38_cast_eq_main_add_error`, Sub56):
`(pairSet S V : ℂ) = N²·Σ_ψ Ê_V(ψ)²·conj(Ê_{2S}(ψ))`. -/
theorem pairSet_fourier486 {N : ℕ} [NeZero N] (S V : Finset (ZMod N)) :
    ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
      = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
          (fourierCoeff (ind56 V) ψ) ^ 2
            * (starRingEnd ℂ) (fourierCoeff
                (ind56 (Sub38ExtensionEnergy.twoS38 S)) ψ) := by
  classical
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  have hpairsum : ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
      = ∑ z : ZMod N, ((Sub11Energy.repCount V V z : ℕ) : ℂ)
          * (starRingEnd ℂ) (ind56 T z) := by
    calc ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
        = ∑ t ∈ T, ((Sub11Energy.repCount V V t : ℕ) : ℂ) := by
          rw [Sub241cPairstep.pairSet241c, pairSet_eq_sum_rep486 S V]
          push_cast
          rfl
      _ = ∑ t ∈ T, ((Sub11Energy.repCount V V t : ℕ) : ℂ)
            * (starRingEnd ℂ) (ind56 T t) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [ind56_apply_of_mem ht]
          simp
      _ = ∑ z : ZMod N, ((Sub11Energy.repCount V V z : ℕ) : ℂ)
            * (starRingEnd ℂ) (ind56 T z) :=
          Finset.sum_subset (Finset.subset_univ T) (fun z _ hz => by
            rw [ind56_apply_of_not_mem hz]
            simp)
  have hrepconv : ∀ z : ZMod N, ((Sub11Energy.repCount V V z : ℕ) : ℂ)
      = (N : ℂ) * convExp (ind56 V) (ind56 V) z := by
    intro z
    rw [convExp_ind56]
    field_simp
  calc ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
      = ∑ z : ZMod N, ((Sub11Energy.repCount V V z : ℕ) : ℂ)
          * (starRingEnd ℂ) (ind56 T z) := hpairsum
    _ = (N : ℂ) * ∑ z : ZMod N, convExp (ind56 V) (ind56 V) z
          * (starRingEnd ℂ) (ind56 T z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [hrepconv z]
        ring
    _ = (N : ℂ) * ((N : ℂ) * ∑ ψ : AddChar (ZMod N) ℂ,
          fourierCoeff (convExp (ind56 V) (ind56 V)) ψ
          * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)) := by
        rw [sum_mul_conj_eq_card_mul_sum_fourier, ZMod.card]
    _ = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
          (fourierCoeff (ind56 V) ψ) ^ 2
            * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ) := by
        have hcoeff : ∀ ψ : AddChar (ZMod N) ℂ,
            fourierCoeff (convExp (ind56 V) (ind56 V)) ψ
              = (fourierCoeff (ind56 V) ψ) ^ 2 := by
          intro ψ
          rw [fourierCoeff_convExp, pow_two]
        simp_rw [hcoeff]
        ring

/-! ## §2. Fibre density, `Equip486`, and the explicit loss -/

/-- **Fibre density** of `A` at `t` for the coordinate map `Φ_γ`:
the proportion of the coset `t + ker Φ_γ` lying in `A`
(`coordKer γ` is the `Φ_γ`-fibre over `1`). -/
noncomputable def fiberDens486 {N : ℕ} [NeZero N] {r : ℕ}
    (γ : Fin r → AddChar (ZMod N) ℂ) (A : Finset (ZMod N)) (t : ZMod N) : ℝ :=
  (((coordKer γ).filter (fun h => t + h ∈ A)).card : ℝ)
    / ((coordKer γ).card : ℝ)

/-- Fibre density as a complex-valued function on `ZMod N`. -/
noncomputable def fiberFun486 {N : ℕ} [NeZero N] {r : ℕ}
    (γ : Fin r → AddChar (ZMod N) ℂ) (A : Finset (ZMod N)) : ZMod N → ℂ :=
  fun t => (fiberDens486 γ A t : ℂ)

/-- **Explicit loss**: `Lam486 α θ N = 4/α + 16·θ·N`. -/
noncomputable def Lam486 (α θ : ℝ) (N : ℕ) : ℝ :=
  4 / α + 16 * θ * (N : ℝ)

/-- **Equip486 (the remaining equidistribution hypothesis, for agent C).**
For `S ⊆ ZMod N`, `γ : Fin r → AddChar (ZMod N) ℂ` (so `Γ = Finset.univ.image γ`,
`d = r`), density parameters `α, θ`:
* `S` nonempty, `α = |2S|/N` (at odd `N`, `= |S|/N = alpha250 S`), `0 < α`, `0 ≤ θ`;
* (i) **fibre equidistribution of `2S` on `ker Φ_γ`-cosets**:
  `∀t, α/2 ≤ fiberDens486 γ (2S) t ≤ 2α`;
* (ii) **out-of-span `L²`**: `Σ_{ψ∉spanChars268 γ} ‖relCoeff264 (2S) ψ‖² ≤ θ`.
No condition is imposed on `spanChars268 γ` beyond (i) (which is exactly the
span-Fourier content, §3). -/
def Equip486 {N : ℕ} [NeZero N] {r : ℕ} (γ : Fin r → AddChar (ZMod N) ℂ)
    (S : Finset (ZMod N)) (α θ : ℝ) : Prop :=
  S.Nonempty ∧
  ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α ∧
  0 < α ∧ 0 ≤ θ ∧
  (∀ t : ZMod N, α / 2 ≤ fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) t
    ∧ fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) t ≤ 2 * α) ∧
  (∑ ψ ∈ Finset.univ.filter
      (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
    ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2) ≤ θ

theorem coordKer_card_pos486 {N r : ℕ} [NeZero N]
    (γ : Fin r → AddChar (ZMod N) ℂ) : 0 < (coordKer γ).card := by
  apply Finset.card_pos.mpr
  refine ⟨0, ?_⟩
  rw [mem_coordKer]
  intro i
  simp

/-- `fiberFun486` is the `ker Φ_γ`-average of `ind56 A`. -/
theorem fiberFun486_eq486 {N : ℕ} [NeZero N] {r : ℕ}
    (γ : Fin r → AddChar (ZMod N) ℂ) (A : Finset (ZMod N)) (t : ZMod N) :
    fiberFun486 γ A t = ((coordKer γ).card : ℂ)⁻¹
      * ∑ h ∈ coordKer γ, ind56 A (t + h) := by
  classical
  have hsum : (∑ h ∈ coordKer γ, ind56 A (t + h))
      = (((coordKer γ).filter (fun h => t + h ∈ A)).card : ℂ) := by
    simp only [ind56]
    rw [Finset.sum_boole]
  unfold fiberFun486 fiberDens486
  rw [hsum]
  push_cast
  rw [div_eq_mul_inv, mul_comm]

/-! ## §3. Fourier coefficients of the fibre-average: span projection -/

/-- **Span projection**: `fourierCoeff (fiberFun486 γ A) ψ` is
`fourierCoeff (ind56 A) ψ` for `ψ ∈ spanChars268 γ` and `0` otherwise. -/
theorem fourierCoeff_fiberFun486 {N : ℕ} [NeZero N] {r : ℕ}
    (γ : Fin r → AddChar (ZMod N) ℂ) (A : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    fourierCoeff (fiberFun486 γ A) ψ
      = if ψ ∈ spanChars268 γ then fourierCoeff (ind56 A) ψ else 0 := by
  classical
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  have hkerne : ((coordKer γ).card : ℂ) ≠ 0 := by
    exact_mod_cast (coordKer_card_pos486 γ).ne'
  have hconj : ∀ (h s : ZMod N),
      (starRingEnd ℂ) (ψ (s - h)) = ψ h * (starRingEnd ℂ) (ψ s) := by
    intro h s
    calc (starRingEnd ℂ) (ψ (s - h)) = (ψ (s - h))⁻¹ :=
          (AddChar.inv_apply_eq_conj ψ (s - h)).symm
      _ = ψ h * (ψ s)⁻¹ := by
          rw [AddChar.map_sub_eq_div, inv_div, div_eq_mul_inv]
      _ = ψ h * (starRingEnd ℂ) (ψ s) := by
          rw [AddChar.inv_apply_eq_conj]
  have hinner : ∀ h : ZMod N,
      (∑ t : ZMod N, ind56 A (t + h) * (starRingEnd ℂ) (ψ t))
        = ψ h * ∑ s : ZMod N, ind56 A s * (starRingEnd ℂ) (ψ s) := by
    intro h
    have hreindex := Equiv.sum_comp (Equiv.addLeft h)
      (fun s : ZMod N => ind56 A s * (starRingEnd ℂ) (ψ (s - h)))
    have hterm : ∀ t : ZMod N,
        ind56 A (t + h) * (starRingEnd ℂ) (ψ t)
          = ind56 A (h + t) * (starRingEnd ℂ) (ψ (h + t - h)) := by
      intro t
      rw [add_sub_cancel_left, add_comm t h]
    calc (∑ t : ZMod N, ind56 A (t + h) * (starRingEnd ℂ) (ψ t))
        = ∑ t : ZMod N, ind56 A (h + t) * (starRingEnd ℂ) (ψ (h + t - h)) :=
          Finset.sum_congr rfl (fun t _ => hterm t)
      _ = ∑ s : ZMod N, ind56 A s * (starRingEnd ℂ) (ψ (s - h)) := hreindex
      _ = ψ h * ∑ s : ZMod N, ind56 A s * (starRingEnd ℂ) (ψ s) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          rw [hconj h s]
          ring
  have hsum1 : (∑ t : ZMod N, fiberFun486 γ A t * (starRingEnd ℂ) (ψ t))
      = ((coordKer γ).card : ℂ)⁻¹
        * ((∑ h ∈ coordKer γ, ψ h)
          * ∑ s : ZMod N, ind56 A s * (starRingEnd ℂ) (ψ s)) := by
    calc (∑ t : ZMod N, fiberFun486 γ A t * (starRingEnd ℂ) (ψ t))
        = ∑ t : ZMod N, ((coordKer γ).card : ℂ)⁻¹
            * ∑ h ∈ coordKer γ, ind56 A (t + h)
              * (starRingEnd ℂ) (ψ t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [fiberFun486_eq486 γ A t, mul_assoc, Finset.sum_mul]
      _ = ((coordKer γ).card : ℂ)⁻¹
            * ∑ t : ZMod N, ∑ h ∈ coordKer γ, ind56 A (t + h)
                * (starRingEnd ℂ) (ψ t) := by
          rw [Finset.mul_sum]
      _ = ((coordKer γ).card : ℂ)⁻¹
            * ∑ h ∈ coordKer γ, ∑ t : ZMod N, ind56 A (t + h)
                * (starRingEnd ℂ) (ψ t) := by
          rw [Finset.sum_comm]
      _ = ((coordKer γ).card : ℂ)⁻¹
            * ((∑ h ∈ coordKer γ, ψ h)
              * ∑ s : ZMod N, ind56 A s * (starRingEnd ℂ) (ψ s)) := by
          congr 1
          rw [Finset.sum_congr rfl (fun h _ => hinner h), Finset.sum_mul]
  have hC : (∑ s : ZMod N, ind56 A s * (starRingEnd ℂ) (ψ s))
      = (N : ℂ) * fourierCoeff (ind56 A) ψ := by
    rw [fourierCoeff, ZMod.card, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
  have hcoeff : fourierCoeff (fiberFun486 γ A) ψ
      = fourierCoeff (ind56 A) ψ
        * (((coordKer γ).card : ℂ)⁻¹ * ∑ h ∈ coordKer γ, ψ h) := by
    unfold fourierCoeff
    rw [hsum1, hC, ZMod.card]
    ring
  by_cases hψ : ψ ∈ spanChars268 γ
  · rw [if_pos hψ, hcoeff]
    have hones : (∑ h ∈ coordKer γ, ψ h) = ((coordKer γ).card : ℂ) := by
      rw [Finset.sum_congr rfl (fun h hh =>
        (mem_spanChars268.mp hψ h hh))]
      simp
    rw [hones, inv_mul_cancel₀ hkerne, mul_one]
  · rw [if_neg hψ, hcoeff]
    rw [mem_spanChars268] at hψ
    push_neg at hψ
    obtain ⟨y, hy, hyne⟩ := hψ
    have hzero : (∑ h ∈ coordKer γ, ψ h) = 0 :=
      sum_char_eq_zero_of_exists_mem_ker_ne_one ⟨y, hy, hyne⟩ 1
    rw [hzero]
    simp

/-! ## §4. Span identity and the out-of-span Cauchy–Schwarz bound -/

/-- `Σ_{a∈V} ψ a = N·conj(Ê_V ψ)` for `Ê = fourierCoeff (ind56 V)`. -/
theorem sum_char_ind56_486 {N : ℕ} [NeZero N] (V : Finset (ZMod N))
    (ψ : AddChar (ZMod N) ℂ) :
    (∑ a ∈ V, ψ a)
      = (N : ℂ) * (starRingEnd ℂ) (fourierCoeff (ind56 V) ψ) := by
  classical
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  have hconjind : ∀ x : ZMod N, (starRingEnd ℂ) (ind56 V x) = ind56 V x := by
    intro x
    by_cases hx : x ∈ V <;> simp [ind56, hx]
  have hsum : (∑ x : ZMod N, ind56 V x * ψ x) = ∑ a ∈ V, ψ a := by
    calc (∑ x : ZMod N, ind56 V x * ψ x)
        = ∑ x ∈ V, ind56 V x * ψ x :=
          (Finset.sum_subset (Finset.subset_univ V) (fun x _ hx => by
            rw [ind56_apply_of_not_mem hx, zero_mul])).symm
      _ = ∑ a ∈ V, ψ a := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [ind56_apply_of_mem ha, one_mul]
  rw [conj_fourierCoeff, ZMod.card]
  simp_rw [hconjind]
  rw [hsum, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul]

/-- **Span identity (conjugate form)**: the `ker Φ_γ`-average of `1_{2S}`
tested against `V×V` equals the span Fourier sum. -/
theorem span_sum_fiber486 {N r : ℕ} [NeZero N]
    (γ : Fin r → AddChar (ZMod N) ℂ) (S V : Finset (ZMod N)) :
    (∑ a ∈ V, ∑ b ∈ V,
      fiberFun486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b))
    = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
        fourierCoeff (ind56 (Sub38ExtensionEnergy.twoS38 S)) ψ
          * ((starRingEnd ℂ) (fourierCoeff (ind56 V) ψ)) ^ 2 := by
  classical
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  have hexp : ∀ t : ZMod N, fiberFun486 γ T t
      = ∑ ψ ∈ spanChars268 γ, fourierCoeff (ind56 T) ψ * ψ t := by
    intro t
    calc fiberFun486 γ T t
        = ∑ ψ : AddChar (ZMod N) ℂ, fourierCoeff (fiberFun486 γ T) ψ * ψ t :=
          fourier_inversion _ _
      _ = ∑ ψ ∈ spanChars268 γ, fourierCoeff (fiberFun486 γ T) ψ * ψ t :=
          (Finset.sum_subset (Finset.subset_univ _) (fun ψ _ hψ => by
            rw [fourierCoeff_fiberFun486, if_neg hψ]
            simp)).symm
      _ = ∑ ψ ∈ spanChars268 γ, fourierCoeff (ind56 T) ψ * ψ t := by
          apply Finset.sum_congr rfl
          intro ψ hψ
          rw [fourierCoeff_fiberFun486, if_pos hψ]
  calc (∑ a ∈ V, ∑ b ∈ V, fiberFun486 γ T (a + b))
      = ∑ a ∈ V, ∑ b ∈ V, ∑ ψ ∈ spanChars268 γ,
          fourierCoeff (ind56 T) ψ * (ψ a * ψ b) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [hexp (a + b)]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [AddChar.map_add_eq_mul]
    _ = ∑ ψ ∈ spanChars268 γ, ∑ a ∈ V, ∑ b ∈ V,
          fourierCoeff (ind56 T) ψ * (ψ a * ψ b) := by
        have step1 : (∑ a ∈ V, ∑ b ∈ V, ∑ ψ ∈ spanChars268 γ,
              fourierCoeff (ind56 T) ψ * (ψ a * ψ b))
            = ∑ a ∈ V, ∑ ψ ∈ spanChars268 γ, ∑ b ∈ V,
                fourierCoeff (ind56 T) ψ * (ψ a * ψ b) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        rw [step1, Finset.sum_comm]
    _ = ∑ ψ ∈ spanChars268 γ, fourierCoeff (ind56 T) ψ
          * (∑ a ∈ V, ψ a) * (∑ b ∈ V, ψ b) := by
        apply Finset.sum_congr rfl
        intro ψ _
        calc (∑ a ∈ V, ∑ b ∈ V, fourierCoeff (ind56 T) ψ * (ψ a * ψ b))
            = fourierCoeff (ind56 T) ψ
                * ∑ a ∈ V, ∑ b ∈ V, (ψ a * ψ b) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
          _ = fourierCoeff (ind56 T) ψ * (∑ a ∈ V, ψ a) * (∑ b ∈ V, ψ b) := by
              rw [mul_assoc, Finset.sum_mul_sum]
    _ = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
          fourierCoeff (ind56 T) ψ
            * ((starRingEnd ℂ) (fourierCoeff (ind56 V) ψ)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [sum_char_ind56_486]
        ring

/-- **Span part of `pairSet_fourier486` as a fibre-density sum**:
`N²·Σ_{ψ∈span} Ê_V²·conj(Ê_{2S}) = Σ_{a,b∈V} fiberDens486 γ (2S) (a+b)`
(real, cast to `ℂ`). -/
theorem spanPart_eq_fiber486 {N r : ℕ} [NeZero N]
    (γ : Fin r → AddChar (ZMod N) ℂ) (S V : Finset (ZMod N)) :
    (((∑ a ∈ V, ∑ b ∈ V,
        fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b)) : ℝ) : ℂ)
    = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ)
              (fourierCoeff (ind56 (Sub38ExtensionEnergy.twoS38 S)) ψ) := by
  classical
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  have hconj_fiber : ∀ t : ZMod N,
      (starRingEnd ℂ) (fiberFun486 γ T t) = fiberFun486 γ T t := by
    intro t
    simp [fiberFun486]
  have hc2 : (∑ a ∈ V, ∑ b ∈ V, fiberFun486 γ T (a + b))
      = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
          (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)
            * (fourierCoeff (ind56 V) ψ) ^ 2 := by
    have h := congrArg (starRingEnd ℂ) (span_sum_fiber486 γ S V)
    simp only [map_sum, map_mul, map_pow, Complex.conj_natCast, hconj_fiber,
      Complex.conj_conj] at h
    exact h
  calc (((∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) : ℝ) : ℂ)
      = ∑ a ∈ V, ∑ b ∈ V, fiberFun486 γ T (a + b) := by
        push_cast
        rfl
    _ = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
          (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)
            * (fourierCoeff (ind56 V) ψ) ^ 2 := hc2
    _ = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
          (fourierCoeff (ind56 V) ψ) ^ 2
            * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro ψ _
        rw [mul_comm]

/-- `fourierCoeff (ind56 W) = (|W|/N)·relCoeff264 W` (normalisations checked:
`relCoeff264 W ψ = (fourierCoeff (densityOfSubset W)) ψ`, Sub446Cor form). -/
theorem fourierCoeff_ind56_eq_rel486 {N : ℕ} [NeZero N] {W : Finset (ZMod N)}
    (hW : W.Nonempty) (ψ : AddChar (ZMod N) ℂ) :
    fourierCoeff (ind56 W) ψ
      = ((W.card : ℂ) / (N : ℂ)) * relCoeff264 W ψ := by
  classical
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  have hWne : ((W.card) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hW).ne'
  have hsum : (∑ x : ZMod N, ind56 W x * (starRingEnd ℂ) (ψ x))
      = ∑ x ∈ W, (starRingEnd ℂ) (ψ x) := by
    calc (∑ x : ZMod N, ind56 W x * (starRingEnd ℂ) (ψ x))
        = ∑ x ∈ W, ind56 W x * (starRingEnd ℂ) (ψ x) :=
          (Finset.sum_subset (Finset.subset_univ W) (fun x _ hx => by
            rw [ind56_apply_of_not_mem hx, zero_mul])).symm
      _ = ∑ x ∈ W, (starRingEnd ℂ) (ψ x) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [ind56_apply_of_mem ha, one_mul]
  rw [relCoeff264_apply442 hW]
  unfold fourierCoeff
  rw [hsum, ZMod.card]
  field_simp [hWne, hNne]

/-- Norm-square form: `‖Ê_W ψ‖² = α²·‖rel_W ψ‖²` when `|W|/N = α`. -/
theorem norm_fourierCoeff_ind56_sq_eq486 {N : ℕ} [NeZero N]
    {W : Finset (ZMod N)} (hW : W.Nonempty) {α : ℝ}
    (hα : (W.card : ℝ) / (N : ℝ) = α) (ψ : AddChar (ZMod N) ℂ) :
    ‖fourierCoeff (ind56 W) ψ‖ ^ 2 = α ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 := by
  have hαnn : 0 ≤ α := by
    rw [← hα]
    positivity
  calc ‖fourierCoeff (ind56 W) ψ‖ ^ 2
      = ((W.card : ℝ) / (N : ℝ)) ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 := by
        rw [fourierCoeff_ind56_eq_rel486 hW, norm_mul, norm_div,
          Complex.norm_natCast, Complex.norm_natCast, mul_pow]
    _ = α ^ 2 * ‖relCoeff264 W ψ‖ ^ 2 := by
        rw [← hα]

/-- **Out-of-span squared bound**: under `Equip486`,
`‖N²·Σ_{ψ∉span} Ê_V²·conj(Ê_{2S})‖² ≤ α²·θ·|V|³·N`. -/
theorem norm_out_sq_le486 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ : ℝ}
    (hE : Equip486 γ S α θ) (V : Finset (ZMod N)) :
    ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ)
              (fourierCoeff (ind56 (Sub38ExtensionEnergy.twoS38 S)) ψ)‖ ^ 2
      ≤ α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ) := by
  classical
  obtain ⟨hSne, hαeq, _hαpos, _hθnn, _hfiber, houtL2⟩ := hE
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  set Out : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ)
    with hOutdef
  have hTne : T.Nonempty := hSne.image _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hnorm_le : ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Out,
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖
      ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Out,
          ‖fourierCoeff (ind56 V) ψ‖ ^ 2 * ‖fourierCoeff (ind56 T) ψ‖ := by
    calc ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Out,
          (fourierCoeff (ind56 V) ψ) ^ 2
            * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖
        = (N : ℝ) ^ 2 * ‖∑ ψ ∈ Out,
            (fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖ := by
          simp [norm_mul, norm_pow]
      _ ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Out,
            ‖(fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (N : ℝ) ^ 2 * ∑ ψ ∈ Out,
            ‖fourierCoeff (ind56 V) ψ‖ ^ 2
              * ‖fourierCoeff (ind56 T) ψ‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro ψ _
          simp [norm_mul, norm_pow, Complex.norm_conj]
  have hCS : (∑ ψ ∈ Out,
        ‖fourierCoeff (ind56 V) ψ‖ ^ 2 * ‖fourierCoeff (ind56 T) ψ‖) ^ 2
      ≤ (∑ ψ ∈ Out, ‖fourierCoeff (ind56 V) ψ‖ ^ 4)
        * (∑ ψ ∈ Out, ‖fourierCoeff (ind56 T) ψ‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Out
      (fun ψ => ‖fourierCoeff (ind56 V) ψ‖ ^ 2)
      (fun ψ => ‖fourierCoeff (ind56 T) ψ‖)
    have heq : (∑ ψ ∈ Out, (‖fourierCoeff (ind56 V) ψ‖ ^ 2) ^ 2)
        = ∑ ψ ∈ Out, ‖fourierCoeff (ind56 V) ψ‖ ^ 4 := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [← pow_mul]
    rwa [heq] at h
  have hV4 : (∑ ψ ∈ Out, ‖fourierCoeff (ind56 V) ψ‖ ^ 4)
      ≤ (V.card : ℝ) ^ 3 / (N : ℝ) ^ 3 := by
    refine le_trans ?_ (sum_norm_fourierCoeff_ind56_pow_four_le V)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ψ _ _ => pow_nonneg (norm_nonneg _) _)
  have hT2 : (∑ ψ ∈ Out, ‖fourierCoeff (ind56 T) ψ‖ ^ 2) ≤ α ^ 2 * θ := by
    calc (∑ ψ ∈ Out, ‖fourierCoeff (ind56 T) ψ‖ ^ 2)
        = α ^ 2 * ∑ ψ ∈ Out, ‖relCoeff264 T ψ‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ψ _
          rw [norm_fourierCoeff_ind56_sq_eq486 hTne hαeq ψ]
      _ ≤ α ^ 2 * θ :=
          mul_le_mul_of_nonneg_left houtL2 (sq_nonneg α)
  have hSnn : (0 : ℝ) ≤ ∑ ψ ∈ Out,
      ‖fourierCoeff (ind56 V) ψ‖ ^ 2 * ‖fourierCoeff (ind56 T) ψ‖ :=
    Finset.sum_nonneg fun ψ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _)
  calc ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Out,
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖ ^ 2
      ≤ ((N : ℝ) ^ 2 * ∑ ψ ∈ Out,
          ‖fourierCoeff (ind56 V) ψ‖ ^ 2
            * ‖fourierCoeff (ind56 T) ψ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (N : ℝ) ^ 4 * (∑ ψ ∈ Out,
          ‖fourierCoeff (ind56 V) ψ‖ ^ 2
            * ‖fourierCoeff (ind56 T) ψ‖) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 4 * (((V.card : ℝ) ^ 3 / (N : ℝ) ^ 3) * (α ^ 2 * θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans hCS ?_
        exact mul_le_mul hV4 hT2
          (Finset.sum_nonneg fun ψ _ => pow_nonneg (norm_nonneg _) 2)
          (by positivity)
    _ = α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ) := by
        field_simp [hNpos.ne']

/-! ## §5. The uniform ZMod bound -/

/-- **Large-`V` bound**: under `Equip486`, if `|V| ≥ 16θN` then
`α|V|²/4 ≤ pairSet241c S V` (span part `≥α|V|²/2` by fibre equidistribution,
out-of-span part `≥ -α|V|²/4` by §4). -/
theorem pairSet_ge_of_large486 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ : ℝ}
    (hE : Equip486 γ S α θ) (V : Finset (ZMod N))
    (hVlarge : 16 * θ * (N : ℝ) ≤ (V.card : ℝ)) :
    α * (V.card : ℝ) ^ 2 / 4 ≤ Sub241cPairstep.pairSet241c S V := by
  classical
  have hE0 := hE
  obtain ⟨_hSne, _hαeq, hαpos, _hθnn, hfiber, _houtL2⟩ := hE0
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  set Out : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ)
    with hOutdef
  set outTerm : ℂ := (N : ℂ) ^ 2 * ∑ ψ ∈ Out,
    (fourierCoeff (ind56 V) ψ) ^ 2
      * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ) with houtdef
  have hsplit : ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
      = (((∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) : ℝ) : ℂ)
        + outTerm := by
    calc ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
        = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
            (fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ) :=
          pairSet_fourier486 S V
      _ = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
              (fourierCoeff (ind56 V) ψ) ^ 2
                * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)
            + outTerm := by
          rw [houtdef, ← mul_add]
          congr 1
          have hfilter : Finset.univ.filter
              (fun ψ : AddChar (ZMod N) ℂ => ψ ∈ spanChars268 γ)
              = spanChars268 γ := by
            ext ψ
            simp
          have h := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun ψ : AddChar (ZMod N) ℂ => ψ ∈ spanChars268 γ)
            (fun ψ => (fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ))
          rw [hfilter] at h
          exact h.symm
      _ = (((∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) : ℝ) : ℂ)
            + outTerm := by
          rw [← spanPart_eq_fiber486 γ S V]
  have hspan_ge : α / 2 * (V.card : ℝ) ^ 2
      ≤ ∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b) := by
    have hconst : (∑ a ∈ V, ∑ b ∈ V, (α / 2 : ℝ))
        = α / 2 * (V.card : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, pow_two]
      ring
    rw [← hconst]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact (hfiber (a + b)).1
  have hout_norm : ‖outTerm‖ ≤ α * (V.card : ℝ) ^ 2 / 4 := by
    have hsq := norm_out_sq_le486 hE V
    have hle2 : α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ)
        ≤ (α * (V.card : ℝ) ^ 2 / 4) ^ 2 := by
      have hθN : θ * (N : ℝ) ≤ (V.card : ℝ) / 16 := by linarith [hVlarge]
      calc α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ)
          = (α ^ 2 * (V.card : ℝ) ^ 3) * (θ * (N : ℝ)) := by ring
        _ ≤ (α ^ 2 * (V.card : ℝ) ^ 3) * ((V.card : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hθN (by positivity)
        _ = (α * (V.card : ℝ) ^ 2 / 4) ^ 2 := by ring
    have habs := abs_le_of_sq_le_sq (le_trans hsq hle2)
      (div_nonneg (mul_nonneg hαpos.le (pow_nonneg (Nat.cast_nonneg _) _))
        (by norm_num))
    rwa [abs_of_nonneg (norm_nonneg _)] at habs
  have hreal : Sub241cPairstep.pairSet241c S V
      = (∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) + outTerm.re := by
    have h := congrArg Complex.re hsplit
    simp only [Complex.add_re, Complex.ofReal_re] at h
    exact h
  have hre_out : -(α * (V.card : ℝ) ^ 2 / 4) ≤ outTerm.re := by
    have h1 : |outTerm.re| ≤ ‖outTerm‖ := Complex.abs_re_le_norm _
    have h2 : -|outTerm.re| ≤ outTerm.re := neg_abs_le _
    linarith [h1, hout_norm, h2]
  rw [hreal]
  linarith [hspan_ge, hre_out]

/-- **Uniform ZMod bound (`uniformZMod486`)**: under `Equip486 γ S α θ`, every
`V ⊆ S` satisfies `|V|² ≤ Lam486 α θ N · pairSet241c S V` with
`Lam486 α θ N = 4/α + 16θN`. Large `V` by `pairSet_ge_of_large486`; small `V`
by the diagonal `|V| ≤ pairSet241c S V`. -/
theorem uniformZMod486 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ : ℝ}
    (hE : Equip486 γ S α θ) :
    ∀ V ⊆ S, (V.card : ℝ) ^ 2
      ≤ Lam486 α θ N * Sub241cPairstep.pairSet241c S V := by
  classical
  have hE0 := hE
  obtain ⟨_hSne, _hαeq, hαpos, hθnn, _hfiber, _houtL2⟩ := hE0
  intro V hVS
  have hpairnn : (0 : ℝ) ≤ Sub241cPairstep.pairSet241c S V := by
    unfold Sub241cPairstep.pairSet241c
    positivity
  have hMnn : (0 : ℝ) ≤ 16 * θ * (N : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hθnn) (Nat.cast_nonneg _)
  have h4nn : (0 : ℝ) ≤ 4 / α := div_nonneg (by norm_num) hαpos.le
  have hLamnn : (0 : ℝ) ≤ Lam486 α θ N := by
    unfold Lam486
    exact add_nonneg h4nn hMnn
  by_cases hlarge : 16 * θ * (N : ℝ) ≤ (V.card : ℝ)
  · have hge := pairSet_ge_of_large486 hE V hlarge
    have h1 : (V.card : ℝ) ^ 2
        ≤ (4 / α) * Sub241cPairstep.pairSet241c S V := by
      have heq : (4 / α) * (α * (V.card : ℝ) ^ 2 / 4) = (V.card : ℝ) ^ 2 := by
        field_simp [hαpos.ne']
      calc (V.card : ℝ) ^ 2
          = (4 / α) * (α * (V.card : ℝ) ^ 2 / 4) := heq.symm
        _ ≤ (4 / α) * Sub241cPairstep.pairSet241c S V :=
            mul_le_mul_of_nonneg_left hge h4nn
    refine le_trans h1 ?_
    apply mul_le_mul_of_nonneg_right _ hpairnn
    unfold Lam486
    linarith [hMnn]
  · push_neg at hlarge
    have hdiag := Sub241cPairstep.card_le_pairSet241c hVS
    calc (V.card : ℝ) ^ 2
        = (V.card : ℝ) * (V.card : ℝ) := pow_two _
      _ ≤ (16 * θ * (N : ℝ)) * (V.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlarge.le (Nat.cast_nonneg _)
      _ ≤ (16 * θ * (N : ℝ)) * Sub241cPairstep.pairSet241c S V :=
          mul_le_mul_of_nonneg_left hdiag hMnn
      _ ≤ Lam486 α θ N * Sub241cPairstep.pairSet241c S V := by
          apply mul_le_mul_of_nonneg_right _ hpairnn
          unfold Lam486
          linarith [h4nn]

/-! ## §6. Transfer to `ℤ`, `YTransfer`, and `WeightedAt` -/

/-- **Reverse Freiman transfer**: `uniformZMod486` at `S = X''.image f`
gives `UniformInt252 X'' (Lam486 α θ N)` (Sub252
`pairSet_image_eq_intPairCount252` + `Sub13Freiman.card_image_eq_card_of_freimanIso`). -/
theorem uniformInt486_of_equip {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {r : ℕ} {γ : Fin r → AddChar (ZMod N) ℂ} {α θ : ℝ}
    (hE : Equip486 γ (X''.image f) α θ) :
    Sub252MainTerm.UniformInt252 X'' (Lam486 α θ N) := by
  classical
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    _hXpne, _hthrXp, _hXsub, _hhalf, hf, _hNgt, _hNle, _hNbound, _hNodd⟩ :=
    hprod
  intro A hA
  have hVsub : A.image f ⊆ X''.image f := Finset.image_subset_image hA
  have hunif := uniformZMod486 hE (A.image f) hVsub
  rw [Sub252MainTerm.pairSet_image_eq_intPairCount252 hA hf] at hunif
  have hcard : (A.image f).card = A.card :=
    Sub13Freiman.card_image_eq_card_of_freimanIso hf (Finset.coe_subset.mpr hA)
  rwa [hcard] at hunif

/-! ## §7. Loss bound at produced tuples -/

/-- Density floor in `α`-form at a produced tuple: `α = |2S|/N = |S|/N`
(odd `N`, Sub56 `card_twoS38`) `≥ 1/(544·(Dd kf)^4)` (Sub252 `alpha_ge252`). -/
theorem alpha_floor_of_equip486 {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {r : ℕ} {γ : Fin r → AddChar (ZMod N) ℂ} {α θ : ℝ}
    (hE : Equip486 γ (X''.image f) α θ) :
    1 / (544 * (Sub69MdblBound.Dd kf) ^ 4) ≤ α := by
  obtain ⟨hα250, _hSpos⟩ := Sub252MainTerm.alpha_ge252 hprod
  obtain ⟨_hdata, _hthrX, _hY0Y, _hY0diag, _hXpsub, _hdouble, _hXpdiag,
    _hXpne, _hthrXp, _hXsub, _hhalf, _hf, _hNgt, _hNle, _hNbound, hNodd⟩ :=
    hprod
  have hαeq : ((Sub38ExtensionEnergy.twoS38 (X''.image f)).card : ℝ)
      / (N : ℝ) = α := hE.2.1
  calc 1 / (544 * (Sub69MdblBound.Dd kf) ^ 4)
      ≤ Sub250GapFibre.alpha250 (X''.image f) := hα250
    _ = ((Sub38ExtensionEnergy.twoS38 (X''.image f)).card : ℝ)
          / (N : ℝ) := by
        show ((X''.image f).card : ℝ) / (N : ℝ)
          = ((Sub38ExtensionEnergy.twoS38 (X''.image f)).card : ℝ)
            / (N : ℝ)
        rw [card_twoS38 hNodd]
    _ = α := hαeq

/-- `4/α ≤ 2176·Dd^4` from the density floor `α ≥ 1/(544·Dd^4)`. -/
theorem four_div_alpha_le486 {α Dd : ℝ} (hDd : 0 < Dd) (hαpos : 0 < α)
    (hα : 1 / (544 * Dd ^ 4) ≤ α) : 4 / α ≤ 2176 * Dd ^ 4 := by
  have hposden : (0 : ℝ) < 544 * Dd ^ 4 :=
    mul_pos (by norm_num) (pow_pos hDd 4)
  have hinv : α⁻¹ ≤ 544 * Dd ^ 4 := by
    have h := (inv_le_inv₀ hαpos (one_div_pos.mpr hposden)).mpr hα
    rwa [one_div, inv_inv] at h
  calc 4 / α = 4 * α⁻¹ := div_eq_mul_inv 4 α
    _ ≤ 4 * (544 * Dd ^ 4) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 2176 * Dd ^ 4 := by ring

/-- `2176·Dd^4 ≤ Dd^198/2` for `Dd ≥ 4` (`4352 ≤ 4^7 ≤ Dd^7 ≤ Dd^194`). -/
theorem pow198_ge486 {Dd : ℝ} (hDd : 4 ≤ Dd) :
    2176 * Dd ^ 4 ≤ Dd ^ 198 / 2 := by
  have hDd1 : (1 : ℝ) ≤ Dd := le_trans (by norm_num) hDd
  have h4352 : (4352 : ℝ) ≤ Dd ^ 194 := by
    calc (4352 : ℝ) ≤ 4 ^ 7 := by norm_num
      _ ≤ Dd ^ 7 := pow_le_pow_left₀ (by norm_num) hDd 7
      _ ≤ Dd ^ 194 := pow_le_pow_right₀ hDd1 (by norm_num)
  have hmul : 4352 * Dd ^ 4 ≤ Dd ^ 198 := by
    calc 4352 * Dd ^ 4 ≤ Dd ^ 194 * Dd ^ 4 :=
          mul_le_mul_of_nonneg_right h4352
            (pow_nonneg (by linarith [hDd1]) 4)
      _ = Dd ^ 198 := by rw [← pow_add]
  linarith [hmul]

/-- **Loss corollary**: `Lam486 α θ N ≤ Dd^198` under the density floor and
the explicit `θ`-smallness `16θN ≤ Dd^198/2` (the `α`-part alone gives
`4/α ≤ 2176·Dd^4 ≪ Dd^198`; the `θN`-part is the load-bearing extra term). -/
theorem lam486_le_pow198486 {α θ Dd : ℝ} {N : ℕ} (hDd : 4 ≤ Dd)
    (hαpos : 0 < α) (hα : 1 / (544 * Dd ^ 4) ≤ α)
    (hθsmall : 16 * θ * (N : ℝ) ≤ Dd ^ 198 / 2) :
    Lam486 α θ N ≤ Dd ^ 198 := by
  have h1 := four_div_alpha_le486 (lt_of_lt_of_le (by norm_num) hDd) hαpos hα
  have h2 := pow198_ge486 hDd
  unfold Lam486
  linarith [h1, h2, hθsmall]

/-- **YTransfer at produced tuples modulo `Equip486` + `θ`-smallness**:
`UniformInt252 (Lam486)` (§6) ⇒ `YTransfer253485 (Lam486-1)` (Sub499
`yTransfer485_of_uniform485`) ⇒ `YTransfer253 ((Dd kf)^198)` (loss §7, mono). -/
theorem yTransfer486_of_equip {kf N : ℕ} [NeZero N]
    {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ} {f : ℤ → ZMod N}
    (hprod : Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
      X Y Y0 Xp X'' d f)
    {r : ℕ} {γ : Fin r → AddChar (ZMod N) ℂ} {α θ : ℝ}
    (hE : Equip486 γ (X''.image f) α θ)
    (hθsmall : 16 * θ * (N : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 / 2) :
    Sub253UniformHno.YTransfer253 X'' Y ((Sub69MdblBound.Dd kf) ^ 198) := by
  have hk1 : 1 ≤ kf := hprod.1.1
  have hDd4 : (4 : ℝ) ≤ Sub69MdblBound.Dd kf :=
    Sub253UniformHno.four_le_Dd253 hk1
  have hαfloor := alpha_floor_of_equip486 hprod hE
  have hLam := lam486_le_pow198486 hDd4 hE.2.2.1 hαfloor hθsmall
  have hU := uniformInt486_of_equip hprod hE
  have hTcopy := Sub499Sampler.yTransfer485_of_uniform485 hprod hU
  have hmono := @Sub499Sampler.yTransfer485_mono X'' Y
    (Lam486 α θ N - 1) ((Sub69MdblBound.Dd kf) ^ 198)
    (by linarith [hLam]) hTcopy
  exact Sub499Sampler.yTransfer253485_iff.mp hmono

/-- **End-to-end conditional `WeightedAt`** (Sub497 route): `Equip486` +
`16θN ≤ (Dd kf)^198/2` at every produced tuple (with per-tuple `r, γ, α, θ`)
implies `WeightedAt kf` for `kf` satisfying the `C = 1` budget. -/
theorem weightedAt486_of_equip {kf : ℕ}
    (hkfBig : (1 : ℝ) * (Sub237HFNum.B237 kf
        + 1 * (Sub237HFNum.B237 kf) ^ 12 + 2) ^ 12 ≤ (kf : ℝ))
    (hAll : ∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
      {f : ℤ → ZMod N},
      Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
        X Y Y0 Xp X'' d f →
      ∃ r : ℕ, ∃ γ : Fin r → AddChar (ZMod N) ℂ, ∃ α θ : ℝ,
        Equip486 γ (X''.image f) α θ
          ∧ 16 * θ * (N : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 / 2) :
    Sub366Bridge.WeightedAt kf := by
  refine Sub497Hno.weightedAt484_of_yTransfer (C1 := 198) (by norm_num)
    hkfBig ?_
  intro N instN X Y Y0 Xp X'' d f hprod
  haveI := instN
  obtain ⟨r, γ, α, θ, hE, hθs⟩ := hAll hprod
  exact yTransfer486_of_equip hprod hE hθs

/-- **Eventual end-to-end form**: for all large `kf`, `Equip486` +
`16θN ≤ (Dd kf)^198/2` at every produced tuple implies `WeightedAt kf`. -/
theorem exists_kf0_weightedAt486 :
    ∃ kf0 : ℕ, ∀ kf : ℕ, kf0 ≤ kf →
      (∀ {N : ℕ} [NeZero N] {X Y Y0 Xp X'' : Finset ℤ} {d : ℕ}
        {f : ℤ → ZMod N},
        Sub209Hp1Prod.ProducedTuple209 (kf := kf) (N := N)
          X Y Y0 Xp X'' d f →
        ∃ r : ℕ, ∃ γ : Fin r → AddChar (ZMod N) ℂ, ∃ α θ : ℝ,
          Equip486 γ (X''.image f) α θ
            ∧ 16 * θ * (N : ℝ) ≤ (Sub69MdblBound.Dd kf) ^ 198 / 2) →
      Sub366Bridge.WeightedAt kf := by
  obtain ⟨kf0, hk0⟩ := Sub237HFNum.exists_kf0_scale237
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨kf0, fun kf hkf hAll => ?_⟩
  exact weightedAt486_of_equip (hk0 kf hkf).1 hAll

end Erdos787Analytic.Sub507Uniform

#print axioms Erdos787Analytic.Sub507Uniform.pairSet_fourier486
#print axioms Erdos787Analytic.Sub507Uniform.fourierCoeff_fiberFun486
#print axioms Erdos787Analytic.Sub507Uniform.spanPart_eq_fiber486
#print axioms Erdos787Analytic.Sub507Uniform.norm_out_sq_le486
#print axioms Erdos787Analytic.Sub507Uniform.pairSet_ge_of_large486
#print axioms Erdos787Analytic.Sub507Uniform.uniformZMod486
#print axioms Erdos787Analytic.Sub507Uniform.uniformInt486_of_equip
#print axioms Erdos787Analytic.Sub507Uniform.yTransfer486_of_equip
#print axioms Erdos787Analytic.Sub507Uniform.weightedAt486_of_equip
#print axioms Erdos787Analytic.Sub507Uniform.exists_kf0_weightedAt486
#print axioms Erdos787Analytic.Sub507Uniform.lam486_le_pow198486
